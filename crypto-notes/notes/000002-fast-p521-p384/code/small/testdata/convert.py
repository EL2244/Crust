#!/usr/bin/env python3
"""Converts published test vectors to the line formats of tests/vectors.c.

    convert.py CRYPTOGRAPHY_VECTORS WYCHEPROOF_DATA

CRYPTOGRAPHY_VECTORS: the directory cryptography_vectors of the PyPI package of that name (50.0.2),
WYCHEPROOF_DATA: a directory with Wycheproof's JSON files (src/data of the crate wycheproof 0.7.0).
Expected results are the published ones; model.py computes them anew.
"""
import base64
import hashlib
import hmac
import json
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
from model import P384, P521, b2i

cv, wp = sys.argv[1:3]
NIST = {"P-384": P384, "P-521": P521}


def write(name, head, lines):
    lines = list(dict.fromkeys(lines))
    with open(os.path.join(here, name), "w") as f:
        f.write("".join("# " + h + "\n" for h in head) + "".join(l + "\n" for l in lines))
    print(name, len(lines))


def num(c, text):
    """A published number as a field of c.size bytes, or None if it does not fit."""
    v = int(text, 16)
    return c.i2b(v).hex() if v < 256**c.size else None


def digest(name, msg):
    name = name.lower().replace("-", "").replace("sha3", "sha3_").replace("sha3_84", "sha384")
    return hashlib.shake_256(msg).digest(64) if name == "shake256" else hashlib.new(name, msg).digest()


def cavp(path):
    """(section, record) of a CAVP response file."""
    section, rec = None, {}
    for line in list(open(os.path.join(cv, "asymmetric", path))) + [""]:
        line = line.strip()
        if line.startswith("[") and not line.startswith("[B.4"):
            section = line[1:-1]
        elif " = " in line:
            k, v = line.split(" = ", 1)
            rec[k] = v
        elif rec and not line:
            yield section, rec
            rec = {}


def nist():
    out = []
    for s, r in cavp("ECDSA/FIPS_186-3/KeyPair.rsp"):
        if s in NIST and "d" in r:
            c = NIST[s]
            out.append(f"base {c.name} {num(c, r['d'])} {num(c, r['Qx'])}{num(c, r['Qy'])}")
    for s, r in cavp("ECDSA/FIPS_186-3/PKV.rsp"):
        if s in NIST:
            c = NIST[s]
            x, y = num(c, r["Qx"]), num(c, r["Qy"])
            if x and y:  # wider numbers cannot be passed to a function of fixed sizes
                out.append(f"check {c.name} {x}{y} {'ok' if r['Result'][0] == 'P' else 'reject'}")
    for s, r in cavp("ECDSA/FIPS_186-3/SigGen.txt"):
        curve, sha = s.split(",")
        if curve in NIST:
            c = NIST[curve]
            h = digest(sha, bytes.fromhex(r["Msg"])).hex()
            out.append(f"sign {c.name} {num(c, r['d'])} {num(c, r['k'])} {h} {num(c, r['R'])}{num(c, r['S'])}")
    for s, r in cavp("ECDSA/FIPS_186-3/SigVer.rsp"):
        curve, sha = s.split(",")
        if curve in NIST:
            c = NIST[curve]
            h = digest(sha, bytes.fromhex(r["Msg"])).hex()
            q, sig = num(c, r["Qx"]) + num(c, r["Qy"]), num(c, r["R"]) + num(c, r["S"])
            out.append(f"verify {c.name} {q} {h} {sig} {'ok' if r['Result'][0] == 'P' else 'reject'}")
    for role in ("init", "resp"):
        for s, r in cavp(f"ECDH/KASValidityTest_ECCStaticUnified_NOKC_ZZOnly_{role}.fax"):
            c = {"ED - SHA384": P384, "EE - SHA512": P521}.get(s)
            if not c:
                continue
            pub = lambda who: "04" + num(c, r[f"Qs{who}x"]) + num(c, r[f"Qs{who}y"])
            if r["Result"][0] == "P":
                out.append(f"ecdh {c.name} {num(c, r['dsIUT'])} {pub('CAVS')} {num(c, r['Z'])}")
                out.append(f"ecdh {c.name} {num(c, r['dsCAVS'])} {pub('IUT')} {num(c, r['Z'])}")
            elif "fails PKV" in r["Result"]:
                bad, good = ("CAVS", "IUT") if "CAVS's" in r["Result"] else ("IUT", "CAVS")
                out.append(f"ecdh {c.name} {num(c, r['ds' + good])} {pub(bad)} reject")
    write("nist.txt", ["NIST CAVP: FIPS 186-3 ECDSA KeyPair, PKV, SigGen, SigVer; SP 800-56A KAS ECC validity (ZZ only)"], out)


def der_sig(data):
    """(r, s) of a strict DER signature with non-negative integers, else None."""

    def item(b, tag):
        if len(b) < 2 or b[0] != tag:
            raise ValueError
        if b[1] < 0x80:
            n, b = b[1], b[2:]
        elif b[1] == 0x81 and len(b) > 2 and b[2] >= 0x80:
            n, b = b[2], b[3:]
        else:
            raise ValueError
        if len(b) < n:
            raise ValueError
        return b[:n], b[n:]

    def integer(b):
        v, rest = item(b, 2)
        if not v or v[0] >= 0x80 or (len(v) > 1 and v[0] == 0 and v[1] < 0x80):
            raise ValueError
        return b2i(v), rest

    try:
        body, rest = item(data, 0x30)
        r, body = integer(body)
        s, body = integer(body)
        return None if rest or body else (r, s)
    except ValueError:
        return None


def rfc6979(c, d, h, sha):
    """The first candidate of RFC 6979, section 3.2."""
    mac = lambda k, m: hmac.digest(k, m, sha)
    cut = lambda b: b2i(b) >> max(8 * len(b) - c.n.bit_length(), 0)
    v, k = b"\1" * len(h), bytes(len(h))
    for sep in b"\0", b"\1":
        k = mac(k, v + sep + d + c.i2b(cut(h) % c.n))
        v = mac(k, v)
    t = b""
    while len(t) < c.size:
        v = mac(k, v)
        t += v
    return cut(t)


def rfc():
    out = []
    text = open(os.path.join(cv, "asymmetric/ECDSA/RFC6979/evppkey_ecdsa_rfc6979.txt")).read()
    for name, c in NIST.items():
        pem = re.search(f"PrivateKey ?= ?{name}_PRIV\n-+BEGIN PRIVATE KEY-+\n(.*?)-+END", text, re.S).group(1)
        d = base64.b64decode(pem)[-c.size :]
        for sha, msg, sig in re.findall(f'DigestSign = (\\S+)\nKey = {name}_PRIV\nNonceType = deterministic\nInput = "(\\w+)"\nOutput = (\\w+)', text):
            h, (r, s) = digest(sha, msg.encode()), der_sig(bytes.fromhex(sig))
            k = rfc6979(c, d, h, sha.lower())  # the nonce is recomputed; r and s are the published ones
            out.append(f"sign {c.name} {d.hex()} {c.i2b(k).hex()} {h.hex()} {c.i2b(r).hex()}{c.i2b(s).hex()}")
    for v in json.load(open(os.path.join(cv, "HPKE/test-vectors.json"))):
        if v["kem_id"] == 18:  # DHKEM(P-521, HKDF-SHA512)
            for who in "RES":
                if f"sk{who}m" in v:
                    out.append(f"base p521 {num(P521, v[f'sk{who}m'])} {v[f'pk{who}m'][2:]}")
    for c, i, gi, r, gr, z in RFC5903:
        out += [f"base {c} {i} {gi}", f"base {c} {r} {gr}", f"ecdh {c} {i} 04{gr} {z}", f"ecdh {c} {r} 04{gi} {z}"]
    write("rfc.txt", ["RFC 6979 A.2.6 and A.2.7; RFC 9180 key pairs of DHKEM(P-521); RFC 5903 sections 8.2 and 8.3"], out)


RFC5903 = [  # curve, i, g^i, r, g^r, the x of g^ir
    (
        "p384",
        "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655e35b538041e649ee3faef896783ab194",
        "667842d7d180ac2cde6f74f37551f55755c7645c20ef73e31634fe72b4c55ee6de3ac808acb4bdb4c88732aee95f41aa9482ed1fc0eeb9cafc4984625ccfc23f65032149e0e144ada024181535a0f38eeb9fcff3c2c947dae69b4c634573a81c",
        "41cb0779b4bdb85d47846725fbec3c9430fab46cc8dc5060855cc9bda0aa2942e0308312916b8ed2960e4bd55a7448fc",
        "e558dbef53eecde3d3fccfc1aea08a89a987475d12fd950d83cfa41732bc509d0d1ac43a0336def96fda41d0774a3571dcfbec7aacf3196472169e838430367f66eebe3c6e70c416dd5f0c68759dd1fff83fa40142209dff5eaad96db9e6386c",
        "11187331c279962d93d604243fd592cb9d0a926f422e47187521287e7156c5c4d603135569b9e9d09cf5d4a270f59746",
    ),
    (
        "p521",
        "0037ade9319a89f4dabdb3ef411aaccca5123c61acab57b5393dce47608172a095aa85a30fe1c2952c6771d937ba9777f5957b2639bab072462f68c27a57382d4a52",
        "0015417e84dbf28c0ad3c278713349dc7df153c897a1891bd98bab4357c9ecbee1e3bf42e00b8e380aeae57c2d107564941885942af5a7f4601723c4195d176ced3e017cae20b6641d2eeb695786d8c946146239d099e18e1d5a514c739d7cb4a10ad8a788015ac405d7799dc75e7b7d5b6cf2261a6a7f1507438bf01beb6ca3926f9582",
        "0145ba99a847af43793fdd0e872e7cdfa16be30fdc780f97bccc3f078380201e9c677d600b343757a3bdbf2a3163e4c2f869cca7458aa4a4effc311f5cb151685eb9",
        "00d0b3975ac4b799f5bea16d5e13e9af971d5e9b984c9f39728b5e5739735a219b97c356436adc6e95bb0352f6be64a6c2912d4ef2d0433ced2b6171640012d9460f015c68226383956e3bd066e797b623c27ce0eac2f551a10c2c724d9852077b87220b6536c5c408a1d2aebb8e86d678ae49cb57091f4732296579ab44fcd17f0fc56a",
        "01144c7d79ae6956bc8edb8e7c787c4521cb086fa64407f97894e5e6b2d79b04d1427e73ca4baa240a34786859810c06b3c715a3a8cc3151f2bee417996d19f3ddea",
    ),
]


def wycheproof():
    ecdh, ecdsa = [], []
    for c, name in ((P384, "secp384r1"), (P521, "secp521r1")):
        for g in json.load(open(os.path.join(wp, f"ecdh_{name}_ecpoint_test.json")))["testGroups"]:
            for t in g["tests"]:
                z = "reject" if t["result"] == "invalid" else t["shared"]
                ecdh.append(f"ecdh {c.name} {num(c, t['private'])} {t['public'] or '-'} {z}")
    for f in ("secp384r1_sha384_p1363", "secp384r1_sha512_p1363", "secp384r1_shake256_p1363", "secp384r1_sha256",
              "secp521r1_sha512_p1363", "secp521r1_shake256_p1363", "secp521r1_sha3_512", "secp384r1_sha384", "secp384r1_sha512",
              "secp384r1_shake256", "secp384r1_sha3_384", "secp384r1_sha3_512", "secp521r1_sha512", "secp521r1_shake256"):
        c = P384 if "384r1" in f else P521
        for g in json.load(open(os.path.join(wp, f"ecdsa_{f}_test.json")))["testGroups"]:
            for t in g["tests"]:
                sig = bytes.fromhex(t["sig"])
                if "p1363" not in f:
                    rs = der_sig(sig)
                    if rs is None or max(rs) >= 256**c.size:
                        continue  # a matter of encoding, not of arithmetic
                    sig = c.i2b(rs[0]) + c.i2b(rs[1])
                if len(sig) == 2 * c.size:
                    assert t["result"] in ("valid", "invalid")
                    h = digest(g["sha"], bytes.fromhex(t["msg"])).hex()
                    ok = "ok" if t["result"] == "valid" else "reject"
                    ecdsa.append(f"verify {c.name} {g['publicKey']['uncompressed'][2:]} {h} {sig.hex()} {ok}")
    head = [
        "Derived from Project Wycheproof (C2SP), Apache License 2.0: see LICENSE.wycheproof.",
        "Changed by convert.py: JSON to lines; messages replaced by digests; DER signatures to fixed length; comments, flags,",
        "repeated cases and cases about the length or DER form of a signature left out; 'acceptable' counted as valid.",
    ]
    write("wycheproof_ecdh.txt", head, ecdh)
    write("wycheproof_ecdsa.txt", head, ecdsa)


nist()
rfc()
wycheproof()
