#!/usr/bin/env python3
"""
amazonrepo.py - standalone, content-addressed Amazon Games backup utility.

Dependencies:
    python -m pip install requests protobuf pycryptodome

Examples:
    python amazonrepo.py login
    python amazonrepo.py list
    python amazonrepo.py backup --repo ./amazon-backups
    python amazonrepo.py backup --repo ./amazon-backups --game-id PRODUCT_ID
    python amazonrepo.py snapshots --repo ./amazon-backups
    python amazonrepo.py verify --repo ./amazon-backups
    python amazonrepo.py restore --repo ./amazon-backups --snapshot SNAPSHOT_ID --to ./restored-game

The script intentionally downloads complete files. Nile's inspected delta path is
incomplete/inactive, so this implementation does not attempt to apply FUEL_PATCH
patches. Game files are stored by manifest hash, allowing deduplication between
games and snapshots.

Copyright (c) 2026 MarS301

amazonrepo is based on code from nile
(https://github.com/imLinguin/nile), which is licensed under the GNU
General Public License version 3.

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or
(at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
GNU General Public License for more details.

"""

from __future__ import annotations

import argparse
import base64
import getpass
import hashlib
import json
import lzma
import os
import re
import shutil
import struct
import sys
import tempfile
import threading
import time
import uuid
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path, PurePosixPath
from urllib.parse import parse_qs, urlencode, urlparse

import requests
from google.protobuf import descriptor_pb2, descriptor_pool, message_factory
from Crypto.Cipher import AES
from Crypto.Hash import SHA256
from Crypto.Protocol.KDF import scrypt
from Crypto.Random import get_random_bytes
from Crypto.PublicKey import RSA
from Crypto.Signature import PKCS1_v1_5


VERSION = "1.0.0"
AMAZON_API = "https://api.amazon.com"
AMAZON_SDS = "https://sds.amazon.com"
DISTRIBUTION = "https://gaming.amazon.com/api/distribution/v2/public"
DISTRIBUTION_ENTITLEMENTS = "https://gaming.amazon.com/api/distribution/entitlements"
MARKETPLACE_ID = "ATVPDKIKX0DER"
CLIENT_SUFFIX = "#A2UMVHOX7UP4V7"
APP_NAME = "AGSLauncher"
APP_VERSION = "1.0.0"
SDS_USER_AGENT = "com.amazon.agslauncher.win/3.0.9202.1"
RSA_PUBLIC_KEY = b"""-----BEGIN PUBLIC KEY-----
MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEA6fSRMUi3VpTtv9P4+KvM
AcAIP4SYbTQfB1ns7vyUjsj8nrF2lGNtQTtGLnrNmM2ElZ2R7VmQtNiRtPMxToIW
Rajin0H0OyzGrHA8P6w96Mj4q1JeORCzJeVFgLOBClCCMmB+5bJBWnJcq/sEMwu9
gGynCeiYNLt7ZMVpL1GOsNjl+yLk7OMMGpMj1JWCVFfgYE9Lud1QZJllFAWhRBoT
wTctAUZTikObFUoBm+KEiCsKIcay4WOybvJwxTNBUl2GL8c+ihrT2ntLPpb9aIJE
/gXU3Ihl5oXe/0P/QN0CRu/ybXWLiGzIYqKIok4nepkdo8V3gWR55K801pOuck0B
awIDAQAB
-----END PUBLIC KEY-----"""


def build_proto_classes():
    """Build the exact proto2 schema embedded in sds_proto2_pb2.py."""
    fd = descriptor_pb2.FileDescriptorProto()
    fd.name = "sds-proto2.proto"
    fd.package = "tv.twitch.fuel.sds"
    fd.syntax = "proto2"

    def enum(name, values):
        e = fd.enum_type.add()
        e.name = name
        for n, number in values:
            v = e.value.add()
            v.name, v.number = n, number

    enum("CompressionAlgorithm", [("none", 0), ("lzma", 1)])
    enum("HashAlgorithm", [("sha256", 0), ("shake128", 1)])
    enum("SignatureAlgorithm", [("sha256_with_rsa", 0)])

    T = descriptor_pb2.FieldDescriptorProto
    def msg(name, fields):
        m = fd.message_type.add()
        m.name = name
        for fname, number, typ, label, type_name in fields:
            f = m.field.add()
            f.name, f.number, f.type, f.label = fname, number, typ, label
            if type_name:
                f.type_name = ".tv.twitch.fuel.sds." + type_name

    OPT, REP = T.LABEL_OPTIONAL, T.LABEL_REPEATED
    STR, UINT32, INT64, BOOL, ENUM, BYTES, MESSAGE = (
        T.TYPE_STRING, T.TYPE_UINT32, T.TYPE_INT64, T.TYPE_BOOL,
        T.TYPE_ENUM, T.TYPE_BYTES, T.TYPE_MESSAGE
    )
    msg("CompressionSettings", [("algorithm", 1, ENUM, OPT, "CompressionAlgorithm")])
    msg("Dir", [("path", 1, STR, OPT, None), ("mode", 2, UINT32, OPT, None)])
    msg("File", [
        ("path", 1, STR, OPT, None), ("mode", 2, UINT32, OPT, None),
        ("size", 3, INT64, OPT, None), ("created", 4, STR, OPT, None),
        ("hash", 5, MESSAGE, OPT, "Hash"), ("hidden", 6, BOOL, OPT, None),
        ("system", 7, BOOL, OPT, None)
    ])
    msg("Hash", [("algorithm", 1, ENUM, OPT, "HashAlgorithm"), ("value", 2, BYTES, OPT, None)])
    msg("Manifest", [("packages", 1, MESSAGE, REP, "Package")])
    msg("ManifestHeader", [
        ("compression", 1, MESSAGE, OPT, "CompressionSettings"),
        ("hash", 2, MESSAGE, OPT, "Hash"), ("signature", 3, MESSAGE, OPT, "Signature")
    ])
    msg("Package", [
        ("name", 1, STR, OPT, None), ("files", 2, MESSAGE, REP, "File"),
        ("dirs", 3, MESSAGE, REP, "Dir")
    ])
    msg("Signature", [("algorithm", 1, ENUM, OPT, "SignatureAlgorithm"), ("value", 2, BYTES, OPT, None)])

    pool = descriptor_pool.DescriptorPool()
    descriptor = pool.Add(fd)
    def cls(name):
        desc = pool.FindMessageTypeByName("tv.twitch.fuel.sds." + name)
        return message_factory.GetMessageClass(desc)
    return {n: cls(n) for n in (
        "CompressionSettings", "Dir", "File", "Hash", "Manifest",
        "ManifestHeader", "Package", "Signature"
    )}


PROTO = build_proto_classes()
PUBLIC_RSA = RSA.import_key(RSA_PUBLIC_KEY)


def join_url(base: str, *segments: str) -> str:
    """Append path segments while preserving any query string (as Nile does)."""
    parsed = urlparse(base)
    path = parsed.path.rstrip("/") + "/" + "/".join(seg.strip("/") for seg in segments)
    return parsed._replace(path=path).geturl()


TOKEN_MAGIC = "amazonrepo-encrypted-v1"


def _b64e(raw: bytes) -> str:
    return base64.b64encode(raw).decode("ascii")


def _b64d(text: str) -> bytes:
    return base64.b64decode(text.encode("ascii"))


def encrypt_blob(data: dict, password: str) -> dict:
    """Encrypt a JSON-serialisable dict with scrypt-derived key + AES-256-GCM."""
    n, r, p = 2 ** 15, 8, 1
    salt = get_random_bytes(16)
    key = scrypt(password.encode("utf-8"), salt, 32, N=n, r=r, p=p)
    cipher = AES.new(key, AES.MODE_GCM)
    ciphertext, tag = cipher.encrypt_and_digest(json.dumps(data).encode("utf-8"))
    return {
        "format": TOKEN_MAGIC, "kdf": "scrypt", "n": n, "r": r, "p": p,
        "salt": _b64e(salt), "nonce": _b64e(cipher.nonce),
        "tag": _b64e(tag), "ciphertext": _b64e(ciphertext),
    }


def decrypt_blob(blob: dict, password: str) -> dict:
    key = scrypt(password.encode("utf-8"), _b64d(blob["salt"]), 32,
                 N=int(blob["n"]), r=int(blob["r"]), p=int(blob["p"]))
    cipher = AES.new(key, AES.MODE_GCM, nonce=_b64d(blob["nonce"]))
    try:
        plain = cipher.decrypt_and_verify(_b64d(blob["ciphertext"]), _b64d(blob["tag"]))
    except ValueError:
        raise RuntimeError("Wrong password or corrupted token file.")
    return json.loads(plain.decode("utf-8"))


def json_write(path: Path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


def safe_relpath(raw: str) -> str:
    """Reject absolute paths and traversal in paths supplied by a remote manifest."""
    value = str(raw).replace("\\", "/")
    if not value or value.startswith("/") or re.match(r"^[A-Za-z]:", value):
        raise ValueError(f"Unsafe manifest path: {raw!r}")
    parts = PurePosixPath(value).parts
    if any(part in ("", ".", "..") for part in parts):
        raise ValueError(f"Unsafe manifest path: {raw!r}")
    return "/".join(parts)


def digest_file(path: Path, algorithm: str, expected_len: int | None = None) -> str:
    if algorithm == "sha256":
        h = hashlib.sha256()
    elif algorithm == "shake128":
        h = hashlib.shake_128()
    else:
        raise ValueError(f"Unsupported manifest hash algorithm: {algorithm}")
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    if algorithm == "shake128":
        if not expected_len:
            raise ValueError("SHAKE128 hash length is not available")
        return h.hexdigest(expected_len)
    return h.hexdigest()


class Manifest:
    def __init__(self, content: bytes):
        if len(content) < 4:
            raise ValueError("Manifest is shorter than its length prefix")
        header_size = struct.unpack(">I", content[:4])[0]
        if header_size <= 0 or 4 + header_size > len(content):
            raise ValueError("Invalid manifest header length")
        self.header = PROTO["ManifestHeader"]()
        self.header.ParseFromString(content[4:4 + header_size])
        payload = content[4 + header_size:]
        if self.header.compression.algorithm == 1:
            payload = lzma.decompress(payload)
        elif self.header.compression.algorithm != 0:
            raise ValueError("Unknown manifest compression algorithm")
        if self.header.signature.algorithm != 0:
            raise ValueError("Unknown manifest signature algorithm")
        digest = SHA256.new(payload)
        if not PKCS1_v1_5.new(PUBLIC_RSA).verify(digest, self.header.signature.value):
            raise ValueError("Manifest RSA signature verification failed")
        self.raw_payload = payload
        self.proto = PROTO["Manifest"]()
        self.proto.ParseFromString(payload)
        self.packages = self.proto.packages
        if not self.packages:
            raise ValueError("Manifest contains no packages")


class AmazonClient:
    def __init__(self, config_path: Path, encrypt: bool = False, load: bool = True):
        self.config_path = config_path
        self.config_path.parent.mkdir(parents=True, exist_ok=True)
        self.session = requests.Session()
        self.session.headers.update({"User-Agent": f"{APP_NAME}/{APP_VERSION}"})
        self.encrypted = encrypt
        self.password = None
        if self._file_is_encrypted():
            self.encrypted = True  # never silently downgrade an encrypted token file
        self.auth = self._load_auth() if load else {}

    def _read_token_file(self):
        if not self.config_path.exists():
            return None
        try:
            return json.loads(self.config_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return None

    def _file_is_encrypted(self):
        data = self._read_token_file()
        return isinstance(data, dict) and data.get("format") == TOKEN_MAGIC

    def _get_password(self, confirm=False):
        if self.password:
            return self.password
        password = os.environ.get("AMAZONREPO_PASSWORD")
        if not password:
            password = getpass.getpass("Token file password: ")
            if confirm and getpass.getpass("Repeat password: ") != password:
                raise RuntimeError("Passwords do not match.")
        if not password:
            raise RuntimeError("An empty password is not allowed.")
        self.password = password
        return password

    def _load_auth(self):
        data = self._read_token_file()
        if not isinstance(data, dict):
            return {}
        if data.get("format") == TOKEN_MAGIC:
            data = decrypt_blob(data, self._get_password())
        return data.get("auth", {})

    def save_auth(self):
        payload = {"auth": self.auth}
        if self.encrypted:
            payload = encrypt_blob(payload, self._get_password(confirm=True))
        json_write(self.config_path, payload)
        try:
            os.chmod(self.config_path, 0o600)
        except OSError:
            pass

    def _token_block(self):
        tokens = self.auth.get("tokens", {})
        return tokens.get("bearer", {}) if isinstance(tokens, dict) else {}

    def access_token(self):
        return self._token_block().get("access_token")

    def refresh_if_needed(self):
        bearer = self._token_block()
        obtained = self.auth.get("NILE", {}).get("token_obtain_time", 0)
        expires = bearer.get("expires_in", 0)
        if not bearer.get("access_token"):
            raise RuntimeError("Not logged in. Run: amazonrepo.py login")
        if not obtained or not expires or time.time() < float(obtained) + int(expires) - 60:
            return
        refresh = bearer.get("refresh_token")
        if not refresh:
            raise RuntimeError("Access token expired and no refresh token is stored; log in again.")
        response = self.session.post(
            AMAZON_API + "/auth/token",
            json={
                "source_token": refresh,
                "source_token_type": "refresh_token",
                "requested_token_type": "access_token",
                "app_name": "AGSLauncher for Windows",
                "app_version": "1.0.0",
            },
            timeout=30,
        )
        response.raise_for_status()
        result = response.json()
        # Nile reads a flat response: {"access_token": ..., "expires_in": ...}
        bearer_store = self.auth.setdefault("tokens", {}).setdefault("bearer", {})
        bearer_store["access_token"] = result["access_token"]
        bearer_store["expires_in"] = result["expires_in"]
        self.auth.setdefault("NILE", {})["token_obtain_time"] = time.time()
        self.save_auth()

    def auth_headers(self):
        self.refresh_if_needed()
        return {"x-amzn-token": self.access_token()}

    @staticmethod
    def make_device_identity():
        verifier = base64.urlsafe_b64encode(os.urandom(32)).decode().rstrip("=")
        challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
        serial = uuid.uuid1().hex.upper()
        client_id = (serial + CLIENT_SUFFIX).encode("ascii").hex()
        return verifier, challenge, serial, client_id

    def login(self):
        verifier, challenge, serial, client_id = self.make_device_identity()
        params = {
            "openid.ns": "http://specs.openid.net/auth/2.0",
            "openid.claimed_id": "http://specs.openid.net/auth/2.0/identifier_select",
            "openid.identity": "http://specs.openid.net/auth/2.0/identifier_select",
            "openid.mode": "checkid_setup",
            "openid.oa2.scope": "device_auth_access",
            "openid.ns.oa2": "http://www.amazon.com/ap/ext/oauth/2",
            "openid.oa2.response_type": "code",
            "openid.oa2.code_challenge_method": "S256",
            "openid.oa2.client_id": "device:" + client_id,
            "language": "en_US",
            "marketPlaceId": MARKETPLACE_ID,
            "openid.return_to": "https://www.amazon.com",
            "openid.pape.max_auth_age": 0,
            "openid.assoc_handle": "amzn_sonic_games_launcher",
            "pageId": "amzn_sonic_games_launcher",
            "openid.oa2.code_challenge": challenge,
        }
        auth_url = "https://amazon.com/ap/signin?" + urlencode(params)
        print("Opening Amazon sign-in. After approval, copy the complete redirect URL.")
        print("If the browser does not open, visit:\n" + auth_url)
        try:
            webbrowser.open(auth_url)
        except Exception:
            pass
        redirect = input("Redirect URL (or authorization code): ").strip()
        if "://" in redirect:
            q = parse_qs(urlparse(redirect).query)
            code = (q.get("openid.oa2.authorization_code") or q.get("code") or [None])[0]
        else:
            code = redirect
        if not code:
            raise RuntimeError("Could not find an authorization code in the input.")
        self.register_device(code, client_id, verifier, serial)

    def register_device(self, code, client_id, verifier, serial):
        payload = {
            "auth_data": {
                "authorization_code": code,
                "client_domain": "DeviceLegacy",
                "client_id": client_id,
                "code_algorithm": "SHA-256",
                "code_verifier": verifier,
                "use_global_authentication": False,
            },
            "registration_data": {
                "app_name": "AGSLauncher for Windows",
                "app_version": "1.0.0",
                "device_model": "Windows",
                "device_name": None,
                "device_serial": serial,
                "device_type": "A2UMVHOX7UP4V7",
                "domain": "Device",
                "os_version": "10.0.19044.0",
            },
            "requested_extensions": ["customer_info", "device_info"],
            "requested_token_type": ["bearer", "mac_dms"],
            "user_context_map": {},
        }
        response = self.session.post(
            AMAZON_API + "/auth/register",
            json=payload,
            timeout=30
        )

        if not response.ok:
            raise RuntimeError(
                f"Amazon registration failed ({response.status_code}): "
                f"{response.text[:2000]}"
            )

        result = response.json()
        self.auth = result["response"]["success"]
        print("Registration success keys:", list(self.auth.keys()))
        print("Token keys:", list(self.auth.get("tokens", {}).keys()))
        print("Bearer keys:", list(
            self.auth.get("tokens", {}).get("bearer", {}).keys()
        ))
        self.auth["NILE"] = {"token_obtain_time": time.time()}
        self.auth["device_serial"] = serial
        self.auth["client_id"] = client_id
        self.auth["verifier"] = verifier

        customer = self.auth["extensions"]["customer_info"]
        self.auth["current_user"] = {
            "name": customer["given_name"],
            "user_id": customer["user_id"],
        }
        if not self.auth["current_user"]["user_id"]:
            raise RuntimeError("Device registered, but response did not contain customer_info.user_id.")
        self.save_auth()
        print("Login successful.")

    def request_api(self, url, target, body):
        headers = self.auth_headers()
        headers.update({
            "X-Amz-Target": target,
            "UserAgent": SDS_USER_AGENT,
            "Content-Type": "application/json",
            "Content-Encoding": "amz-1.0",
        })
        response = self.session.post(url, headers=headers, json=body, timeout=60)
        if not response.ok:
            raise RuntimeError(
                f"API call failed ({response.status_code}) for {target.rsplit('.', 1)[-1]}: "
                f"{response.text[:1000]}"
            )
        return response.json()

    def sync_library(self):
        self.refresh_if_needed()
        uid = self.auth.get("current_user", {}).get("user_id")
        # Nile hashes the serial reported by Amazon in device_info, not the locally generated one.
        serial = (
            self.auth.get("extensions", {}).get("device_info", {}).get("device_serial_number")
            or self.auth.get("device_serial")
        )
        if not uid or not serial:
            raise RuntimeError("Login configuration is missing user ID or device serial.")
        # Always request a full entitlement sync. This standalone tool does not
        # persist/merge Nile's incremental entitlement cache, so reusing a
        # syncPoint here could silently omit unchanged games.
        sync_point = None
        all_items, next_token = [], None
        while True:
            body = {
                "Operation": "GetEntitlements", "clientId": "Sonic",
                "syncPoint": sync_point, "nextToken": next_token,
                "maxResults": 50, "productIdFilter": None,
                "keyId": "d5dc8b8b-86c8-4fc4-ae93-18c0def5314d",
                "hardwareHash": hashlib.sha256(serial.encode()).hexdigest().upper(),
            }
            result = self.request_api(
                DISTRIBUTION_ENTITLEMENTS,
                "com.amazon.animusdistributionservice.entitlement.AnimusEntitlementsService.GetEntitlements",
                body,
            )
            all_items.extend(result.get("entitlements", []))
            next_token = result.get("nextToken")
            if not next_token:
                break
        # The source client merges incremental results. This utility requests a
        # fresh library if no persisted sync result exists; product IDs are deduped.
        deduped = {}
        for item in all_items:
            product = item.get("product", {}) if isinstance(item, dict) else {}
            pid = product.get("id") or item.get("productId") or item.get("id")
            if pid:
                deduped[pid] = item
        return list(deduped.values())

    def get_game_manifest(self, entitlement_id):
        return self.request_api(
            DISTRIBUTION,
            "com.amazon.animusdistributionservice.external.AnimusDistributionService.GetGameDownload",
            {"entitlementId": entitlement_id, "Operation": "GetGameDownload"},
        )

    def download_url(self, url, destination: Path, expected_hash: str, algorithm: str):
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            try:
                if digest_file(destination, algorithm, len(expected_hash) // 2) == expected_hash:
                    return destination.stat().st_size
            except Exception:
                pass
            destination.unlink()
        fd, temp_name = tempfile.mkstemp(prefix=".download-", dir=str(destination.parent))
        os.close(fd)
        temp = Path(temp_name)
        try:
            headers = {}
            response = self.session.get(url, headers=headers, stream=True, allow_redirects=True, timeout=(30, 120))
            if response.status_code in (401, 403):
                response.close()
                response = self.session.get(
                    url, headers=self.auth_headers(), stream=True,
                    allow_redirects=True, timeout=(30, 120)
                )
            response.raise_for_status()
            h = hashlib.sha256() if algorithm == "sha256" else hashlib.shake_128()
            with response, temp.open("wb") as out:
                for chunk in response.iter_content(chunk_size=1024 * 1024):
                    if chunk:
                        out.write(chunk)
                        h.update(chunk)
                out.flush()
                os.fsync(out.fileno())
            actual = h.hexdigest() if algorithm == "sha256" else h.hexdigest(len(expected_hash) // 2)
            if actual.lower() != expected_hash.lower():
                raise ValueError(f"Hash mismatch for {url}: expected {expected_hash}, got {actual}")
            os.replace(temp, destination)
            return destination.stat().st_size
        finally:
            try:
                temp.unlink()
            except FileNotFoundError:
                pass


class Repository:
    def __init__(self, root: Path):
        self.root = root.expanduser().resolve()
        self.objects = self.root / "objects"
        self.snapshots = self.root / "snapshots"
        self.metadata = self.root / "repository.json"
        self.objects.mkdir(parents=True, exist_ok=True)
        self.snapshots.mkdir(parents=True, exist_ok=True)
        if not self.metadata.exists():
            json_write(self.metadata, {"format": 1, "created": time.time(), "snapshots": []})

    def object_path(self, algorithm, digest):
        return self.objects / algorithm / digest[:2] / digest

    def add_snapshot(self, snapshot):
        data = json.loads(self.metadata.read_text(encoding="utf-8"))
        data.setdefault("snapshots", []).append(snapshot)
        json_write(self.metadata, data)
        json_write(self.snapshots / (snapshot["id"] + ".json"), snapshot)

    def read_snapshot(self, snapshot_id=None):
        if snapshot_id:
            path = self.snapshots / (snapshot_id + ".json")
            if not path.exists():
                raise RuntimeError(f"Snapshot not found: {snapshot_id}")
            return json.loads(path.read_text(encoding="utf-8"))
        files = sorted(self.snapshots.glob("*.json"), key=lambda p: p.stat().st_mtime, reverse=True)
        if not files:
            raise RuntimeError("Repository contains no snapshots.")
        return json.loads(files[0].read_text(encoding="utf-8"))


def product_details(entitlement):
    product = entitlement.get("product", {}) if isinstance(entitlement, dict) else {}
    pid = product.get("id") or entitlement.get("productId") or entitlement.get("id")
    title = (
        product.get("title") or product.get("name") or product.get("productTitle")
        or entitlement.get("title") or pid or "Untitled game"
    )
    return str(pid or ""), str(title)


def do_backup(client, repo, game_filter=None, workers=6, restore_root=None):
    entitlements = client.sync_library()
    if not entitlements:
        print("No entitlements were returned. If this is unexpected, try logging out and in again.")
        return
    selected = []
    for ent in entitlements:
        pid, title = product_details(ent)
        if pid and (not game_filter or pid == game_filter):
            selected.append((pid, title, ent))
    if game_filter and not selected:
        raise RuntimeError(f"No library entitlement found for product ID {game_filter}")
    print(f"Backing up {len(selected)} game(s).")
    for game_no, (pid, title, entitlement) in enumerate(selected, 1):
        print(f"\n[{game_no}/{len(selected)}] {title} ({pid})")
        # GetGameDownload needs the ENTITLEMENT id (top-level "id"), not the product id.
        entitlement_id = entitlement.get("id")
        if not entitlement_id:
            print("  Skipping: library entry has no entitlement id.")
            continue
        manifest_info = client.get_game_manifest(entitlement_id)
        version = str(manifest_info.get("versionId", "unknown"))
        download_base = manifest_info.get("downloadUrl")
        if not download_base:
            print("  Skipping: GetGameDownload response has no downloadUrl.")
            continue
        manifest_url = join_url(download_base, "manifest.proto")
        r = client.session.get(manifest_url, timeout=(30, 120))
        if r.status_code in (401, 403):
            r.close()
            r = client.session.get(manifest_url, headers=client.auth_headers(), timeout=(30, 120))
        r.raise_for_status()
        raw_manifest = r.content
        manifest = Manifest(raw_manifest)
        package = manifest.packages[0]
        files = []
        for f in package.files:
            rel = safe_relpath(f.path)
            algorithm = ("sha256" if f.hash.algorithm == 0 else "shake128")
            digest = f.hash.value.hex()
            if not digest:
                raise ValueError(f"Manifest contains an empty hash for {rel}")
            files.append({
                "path": rel, "hash": digest, "algorithm": algorithm,
                "size": int(f.size), "mode": int(f.mode), "created": f.created,
                "hidden": bool(f.hidden), "system": bool(f.system),
            })
        total = sum(x["size"] for x in files)
        print(f"  Version {version}: {len(files)} files, {total:,} bytes")
        lock = threading.Lock()
        completed = 0
        def fetch(item):
            nonlocal completed
            obj = repo.object_path(item["algorithm"], item["hash"])
            url = join_url(download_base, "files", item["hash"])
            size = client.download_url(url, obj, item["hash"], item["algorithm"])
            with lock:
                completed += 1
                print(f"  [{completed}/{len(files)}] {item['path']}")
            return size
        with ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
            futures = [pool.submit(fetch, item) for item in files]
            for future in as_completed(futures):
                future.result()
        snap_id = time.strftime("%Y%m%d-%H%M%S") + "-" + re.sub(r"[^A-Za-z0-9._-]+", "-", pid)[:48]
        snapshot = {
            "id": snap_id, "product_id": pid, "title": title, "version_id": version,
            "created": time.time(), "manifest_sha256": hashlib.sha256(raw_manifest).hexdigest(),
            "manifest_file": "manifests/" + snap_id + ".proto",
            "package": package.name, "files": files,
            "directories": [safe_relpath(d.path) for d in package.dirs if d.path],
        }
        manifest_store = repo.root / snapshot["manifest_file"]
        manifest_store.parent.mkdir(parents=True, exist_ok=True)
        tmp = manifest_store.with_suffix(".tmp")
        tmp.write_bytes(raw_manifest)
        os.replace(tmp, manifest_store)
        repo.add_snapshot(snapshot)
        print(f"  Snapshot saved: {snap_id}")
        if restore_root:
            folder = re.sub(r'[<>:"/\\|?*\u2122\u00ae]', "", title).strip().rstrip(".") or pid
            do_restore(repo, snap_id, Path(restore_root) / folder)


def do_list(client):
    entitlements = client.sync_library()
    rows = [product_details(e) for e in entitlements]
    rows = sorted(set((pid, title) for pid, title in rows if pid))
    if not rows:
        print("No games found.")
        return
    for pid, title in rows:
        print(f"{title}\t{pid}")


def do_verify(repo):
    snapshots = sorted(repo.snapshots.glob("*.json"))
    if not snapshots:
        print("No snapshots found.")
        return
    errors = 0
    checked = 0
    for sf in snapshots:
        snapshot = json.loads(sf.read_text(encoding="utf-8"))
        print(f"{snapshot.get('title')} [{snapshot['id']}]")
        for item in snapshot.get("files", []):
            checked += 1
            path = repo.object_path(item["algorithm"], item["hash"])
            if not path.is_file():
                print(f"  MISSING {item['path']}")
                errors += 1
                continue
            try:
                actual = digest_file(path, item["algorithm"], len(item["hash"]) // 2)
                if actual.lower() != item["hash"].lower():
                    print(f"  BAD HASH {item['path']}")
                    errors += 1
            except Exception as exc:
                print(f"  ERROR {item['path']}: {exc}")
                errors += 1
    print(f"Checked {checked} file references; {errors} problem(s).")
    if errors:
        raise SystemExit(2)


def do_restore(repo, snapshot_id, destination):
    snapshot = repo.read_snapshot(snapshot_id)
    destination = destination.expanduser().resolve()
    destination.mkdir(parents=True, exist_ok=True)
    for d in snapshot.get("directories", []):
        rel = safe_relpath(d)
        (destination / Path(*rel.split("/"))).mkdir(parents=True, exist_ok=True)
    for index, item in enumerate(snapshot["files"], 1):
        rel = safe_relpath(item["path"])
        source = repo.object_path(item["algorithm"], item["hash"])
        if not source.is_file():
            raise RuntimeError(f"Missing backup object: {item['hash']} ({rel})")
        actual = digest_file(source, item["algorithm"], len(item["hash"]) // 2)
        if actual.lower() != item["hash"].lower():
            raise RuntimeError(f"Corrupt backup object: {item['hash']} ({rel})")
        target = destination / Path(*rel.split("/"))
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        try:
            os.chmod(target, item.get("mode", 0o644))
        except OSError:
            pass
        print(f"[{index}/{len(snapshot['files'])}] {rel}")
    print(f"Restored {snapshot.get('title')} to {destination}")


def default_config_path():
    if os.environ.get("AMAZONREPO_CONFIG"):
        return Path(os.environ["AMAZONREPO_CONFIG"]).expanduser()
    return Path.cwd() / "token.json"


def main(argv=None):
    parser = argparse.ArgumentParser(description="Amazon Games content-addressed backup tool")
    parser.add_argument("--config", "--token-file", dest="config", type=Path, default=default_config_path(),
                        help="token file path (default: ./token.json)")
    sub = parser.add_subparsers(dest="command", required=True)
    login = sub.add_parser("login", help="sign in to Amazon Games")
    login.add_argument("--encrypt", action="store_true", help="store the token file encrypted with a password")
    sub.add_parser("encrypt-token", help="encrypt an existing plaintext token file")
    sub.add_parser("decrypt-token", help="turn an encrypted token file back into plaintext")
    sub.add_parser("list", help="list owned games")
    backup = sub.add_parser("backup", help="back up all games or one product ID")
    backup.add_argument("--repo", type=Path, default=Path("./amazon-games-backup"))
    backup.add_argument("--game-id", help="back up only this product ID")
    backup.add_argument("--workers", type=int, default=6)
    backup.add_argument("--restore-to", type=Path, help="after downloading, also restore each game into DIR/<game title>")
    snapshots = sub.add_parser("snapshots", help="list backup snapshots")
    snapshots.add_argument("--repo", type=Path, default=Path("./amazon-games-backup"))
    verify = sub.add_parser("verify", help="verify every stored object")
    verify.add_argument("--repo", type=Path, default=Path("./amazon-games-backup"))
    restore = sub.add_parser("restore", help="restore a snapshot")
    restore.add_argument("--repo", type=Path, default=Path("./amazon-games-backup"))
    restore.add_argument("--snapshot", help="snapshot ID (defaults to latest)")
    restore.add_argument("--to", type=Path, required=True, help="restore destination")
    args = parser.parse_args(argv)

    if args.command == "snapshots":
        repo = Repository(args.repo)
        for sf in sorted(repo.snapshots.glob("*.json"), key=lambda p: p.stat().st_mtime):
            s = json.loads(sf.read_text(encoding="utf-8"))
            print(f"{s['id']}\t{s.get('title')}\t{s.get('version_id')}\t{len(s.get('files', []))} files")
        return 0
    if args.command == "verify":
        do_verify(Repository(args.repo))
        return 0
    if args.command == "restore":
        do_restore(Repository(args.repo), args.snapshot, args.to)
        return 0

    if args.command == "login":
        client = AmazonClient(args.config, encrypt=args.encrypt, load=False)
        client.login()
        return 0
    client = AmazonClient(args.config)
    if args.command == "encrypt-token":
        if not client.auth:
            raise RuntimeError("No token file found. Run login first.")
        if client._file_is_encrypted():
            print("Token file is already encrypted.")
        else:
            client.encrypted = True
            client.save_auth()
            print(f"Token file encrypted: {client.config_path}")
    elif args.command == "decrypt-token":
        if not client._file_is_encrypted():
            print("Token file is not encrypted.")
        else:
            client.encrypted = False
            client.save_auth()
            print(f"Token file decrypted: {client.config_path}")
    elif args.command == "list":
        do_list(client)
    elif args.command == "backup":
        repo = Repository(args.repo)
        do_backup(client, repo, args.game_id, args.workers, args.restore_to)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        print("\nInterrupted.", file=sys.stderr)
        raise SystemExit(130)
    except requests.RequestException as exc:
        print(f"Network/API error: {exc}", file=sys.stderr)
        raise SystemExit(1)
    except Exception as exc:
        print(f"Error: {exc}", file=sys.stderr)
        raise SystemExit(1)
