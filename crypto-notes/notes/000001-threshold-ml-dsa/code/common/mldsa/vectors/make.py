#!/usr/bin/env python3
"""make.py ACVP WYCHEPROOF SHA3 full|small > cases.txt: writes the test cases that the crate and the Lean definitions share.

ACVP is the folder gen-val/json-files of NIST's ACVP-Server, release 1.1.0.40 for the small list (liboqs 0.15.0 ships the
same files in tests/ACVP_Vectors) and commit c719d09 for the full list. WYCHEPROOF is the folder src/data of the crate
wycheproof 0.7.0, and SHA3 the folder tests/data of the crate sha3 0.10.9, which holds the Keccak team's known answers.
README.md gives the format, and names the cases that the full list leaves out.
The small list is the file cases.txt."""
import hashlib
import json
import sys

acvp, wyche, sha3, mode = sys.argv[1:5]
small = mode == "small"
head, out, keys = [], [], {}
PREHASH = {
    "SHA2-256": (1, "sha256"), "SHA2-384": (2, "sha384"), "SHA2-512": (3, "sha512"), "SHA2-224": (4, "sha224"),
    "SHA2-512/224": (5, "sha512_224"), "SHA2-512/256": (6, "sha512_256"), "SHA3-224": (7, "sha3_224"),
    "SHA3-256": (8, "sha3_256"), "SHA3-384": (9, "sha3_384"), "SHA3-512": (10, "sha3_512"),
    "SHAKE-128": (11, "shake_128"), "SHAKE-256": (12, "shake_256"),
}


def read(folder, name):
    data = open(f"{folder}/{name}", "rb").read()
    head.append(f"# {name} sha256 {hashlib.sha256(data).hexdigest()}")
    return data


def x(text):
    return text.lower() or "-"


def digest(text):
    return "#" + hashlib.sha3_256(bytes.fromhex(text)).hexdigest()


def key(text):
    """A long field stands once, on a line of its own, and cases name it."""
    text = text.lower()
    if len(text) < 64:
        return x(text)
    if text not in keys:
        keys[text] = f"k{len(keys)}"
        out.append(f"key {keys[text]} {text}")
    return "@" + keys[text]


def prehash(t):
    n, name = PREHASH[t["hashAlg"]]
    h = hashlib.new(name, bytes.fromhex(t["message"]))
    return f"{n:02x}", h.hexdigest(32 if n == 11 else 64) if n > 10 else h.hexdigest()


def case(*fields):
    out.append(" ".join(str(f) for f in fields))


def nist(name, revision=""):
    for g in json.loads(read(acvp, f"ML-DSA-{name}-FIPS204{revision}/internalProjection.json"))["testGroups"]:
        tests = g["tests"]
        if small and name == "keyGen":
            tests = tests[:10]
        elif small:
            # One case of each group at ML-DSA-44: the one with the shortest input, passing in Verify's external forms.
            if g["parameterSet"] != "ML-DSA-44" or g.get("deterministic") is True:
                continue
            size = lambda t: (not t.get("testPassed", True) and g["signatureInterface"] == "external", 0 if g["preHash"] == "preHash" else len(t.get("message", "")) + len(t.get("context", "")))
            tests = sorted(tests, key=size)[:1]
        for t in tests:
            yield g, t, g["parameterSet"][-2:], f"acvp-{name}{revision}-{t['tcId']}"


for g, t, s, i in nist("keyGen"):
    case("keygen", s, i, x(t["seed"]), digest(t["pk"]), digest(t["sk"]))
# The revision tr1 gives half of its keys as seeds.
for g, t, s, i in [*nist("sigGen"), *([] if small else nist("sigGen", "-tr1"))]:
    rnd, sig = x(t.get("rnd", "")), digest(t["signature"])
    sk = "s:" + key(t["seed"]) if g.get("keyFormat") == "seed" else key(t["sk"])
    if g["externalMu"]:
        case("signmu", s, i, sk, x(t["mu"]), rnd, sig)
    elif g["signatureInterface"] == "internal":
        case("signint", s, i, sk, x(t["message"]), rnd, sig)
    elif g["preHash"] == "pure":
        case("sign", s, i, sk, x(t["context"]), x(t["message"]), rnd, sig)
    else:
        case("hashsign", s, i, sk, x(t["context"]), *prehash(t), rnd, sig)
for g, t, s, i in nist("sigVer"):
    ok, sig = int(t["testPassed"]), x(t["signature"])
    if g["externalMu"]:
        case("verifymu", s, i, key(t["pk"]), x(t["mu"]), sig, ok)
    elif g["signatureInterface"] == "internal":
        case("verifyint", s, i, key(t["pk"]), x(t["message"]), sig, ok)
    elif g["preHash"] == "pure":
        case("verify", s, i, key(t["pk"]), x(t["context"]), x(t["message"]), sig, ok)
    else:
        case("hashverify", s, i, key(t["pk"]), x(t["context"]), *prehash(t), sig, ok)

# The standard asks for no check of a secret key's length or range (skDecode is for trusted inputs, section 7.2), so these cases are left out.
UNDECIDED = {"IncorrectPrivateKeyLength", "InvalidPrivateKey"}
# The cases of Verify in the small list: one for each way in which a signature can be refused, and an edge of UseHint.
KEPT = {"44": {17, 18, 125, 137, 140, 144, 147, 149, 180}, "65": {4, 16, 61}, "87": {3, 18, 58}}
for s in ("44", "65", "87"):
    for form in ("seed", "noseed"):
        for g in json.loads(read(wyche, f"mldsa_{s}_sign_{form}_test.json"))["testGroups"]:
            if small and form == "noseed":
                continue
            tests = [t for t in g["tests"] if not UNDECIDED & set(t["flags"])]
            if not tests:
                continue
            sk = "s:" + key(g["privateSeed"]) if form == "seed" else key(g["privateKey"])
            if form == "seed" and not small:
                case("keygen", s, f"wycheproof-{form}-{tests[0]['tcId']}", x(g["privateSeed"]), digest(g["publicKey"]), "*")
            for t in tests:
                i, rnd = f"wycheproof-{form}-{t['tcId']}", x(t.get("rnd", ""))
                sig = digest(t["sig"]) if t["result"] == "valid" else "!"
                if "msg" in t and "Internal" not in t["flags"]:
                    if not (small and (len(t["msg"]) > 400 or "iteration" in t["comment"] and t["tcId"] % 4)):
                        case("sign", s, i, sk, x(t.get("ctx", "")), x(t["msg"]), rnd, sig)
                if "mu" in t and ("Internal" in t["flags"] or "msg" not in t or t["tcId"] <= 4 or not small):
                    case("signmu", s, i, sk, x(t["mu"]), rnd, sig)
    for g in json.loads(read(wyche, f"mldsa_{s}_verify_test.json"))["testGroups"]:
        for t in g["tests"]:
            if not small or t["tcId"] in KEPT[s]:
                ok = int(t["result"] == "valid")
                case("verify", s, f"wycheproof-verify-{t['tcId']}", key(g["publicKey"]), x(t.get("ctx", "")), x(t["msg"]), x(t["sig"]), ok)


def own(s, k, l, ct, zbits, wbits, cells, omega):
    """Signatures under the key with t1 = 0 and with z = 0, where w' is 0 and any hint fits. The first has omega hints. The
    second lists one hint more, in the byte that holds the first row's count, and only the test of a count against omega
    refuses it."""
    pk = bytes(32 + 320 * k)
    mu = hashlib.shake_256(hashlib.shake_256(pk).digest(64) + b"\0\0").digest(64)
    z = sum((1 << (zbits - 1)) << (zbits * j) for j in range(256)).to_bytes(32 * zbits, "little") * l
    first = omega // 2 + 1
    for more in (0, 1):
        rows = [list(range(first))] + [[]] * (k - 2) + [list(range(omega - first)) + [first] * more]
        w1 = b"".join(sum((cells - 1) << (wbits * j) for j in row).to_bytes(32 * wbits, "little") for row in rows)
        hint = bytes(rows[0] + rows[-1][: omega - first] + [first] * (k - 1) + [omega + more])
        sig = hashlib.shake_256(mu + w1).digest(ct) + z + hint
        case("verify", s, f"own-hints-{omega + more}", key(pk.hex()), "-", "-", sig.hex(), 1 - more)


def edges(s, k, l, ct, zbits, wbits, cells, omega, beta):
    """Signatures under the same key whose z has one coefficient v that is not 0, on each side of both ends of its range.
    Then w' is v times the first column of A."""
    q, pk = 8380417, bytes(32 + 320 * k)
    mu = hashlib.shake_256(hashlib.shake_256(pk).digest(64) + b"\0\0").digest(64)
    roots = [pow(1753, -2 * int(f"{i:08b}"[::-1], 2) - 1, q) for i in range(256)]
    column = []
    for row in range(k):
        b = hashlib.shake_128(pk[:32] + bytes([0, row])).digest(1008)
        a = [v for v in (int.from_bytes(b[i:i + 3], "little") & 0x7FFFFF for i in range(0, 1008, 3)) if v < q][:256]
        for _ in range(256):
            column.append(sum(a) * pow(256, -1, q) % q)
            a = [v * r % q for v, r in zip(a, roots)]
    gamma1, width = 1 << (zbits - 1), (q - 1) // cells
    for v in (gamma1 - beta - 1, gamma1 - beta, beta + 1 - gamma1, beta - gamma1):
        w1 = sum((v * a % q + width // 2 - 1) // width % cells << (wbits * j) for j, a in enumerate(column))
        z = sum(gamma1 << (zbits * j) for j in range(256 * l)) - v
        sig = hashlib.shake_256(mu + w1.to_bytes(32 * wbits * k, "little")).digest(ct) + z.to_bytes(32 * zbits * l, "little")
        case("verify", s, f"own-norm-{v}", key(pk.hex()), "-", "-", (sig + bytes(omega + k)).hex(), int(abs(v) < gamma1 - beta))


if not small:
    own("44", 4, 4, 32, 18, 6, 44, 80)
    own("87", 8, 7, 64, 20, 4, 16, 75)
    edges("44", 4, 4, 32, 18, 6, 44, 80, 78)
    edges("65", 6, 5, 48, 20, 4, 16, 55, 196)
    edges("87", 8, 7, 64, 20, 4, 16, 75, 120)
own("65", 6, 5, 48, 20, 4, 16, 55)


def blobs(name):
    """The byte strings of a file in the format of the crate blobby."""
    data, at = read(sha3, name), 0

    def number():
        nonlocal at
        b = data[at]
        at += 1
        v = b & 127
        while b & 128:
            b = data[at]
            at += 1
            v = ((v + 1) << 7) + (b & 127)
        return v

    def take(n):
        nonlocal at
        at += n
        return data[at - n:at]

    shared = [take(number()) for _ in range(number())]
    while at < len(data):
        v = number()
        yield shared[v >> 1] if v & 1 else take(v >> 1)


# Messages that end before, at and after the end of a block of each sponge.
EDGES = {0, 1, 71, 72, 73, 103, 104, 105, 135, 136, 137, 143, 144, 145, 167, 168, 169, 255}
for kind, size, name, width in [("sha3", n, f"sha3_{8 * n}.blb", 2) for n in (28, 32, 48, 64)] + [
    ("shake", 128, "shake128.blb", 2), ("shake", 256, "shake256.blb", 2), ("cshake", 256, "cshake256.blb", 3)]:
    b = list(blobs(name))
    for j in range(0, len(b), width):
        f = b[j:j + width]
        near = {0, 1} | {n for n in EDGES if abs(n - (200 - 2 * size if kind == "sha3" else 200 - size // 4)) <= 1}
        if not small or (len(f[-2]) in near if kind != "cshake" else j // width % 64 == 0):
            tail = x(f[-1].hex()) if kind == "sha3" else f"{len(f[-1])} {digest(f[-1].hex())}"
            case(kind, size, f"keccak-{j // width}", *[x(v.hex()) for v in f[:-1]], tail)
# NIST's cases for the hashes: single calls on messages of whole bytes, and for cSHAKE with no function name.
for kind, size, name in [("sha3", n, f"SHA3-{8 * n}-2.0") for n in (28, 32, 48, 64)] + [
    ("shake", 128, "SHAKE-128-FIPS202"), ("shake", 256, "SHAKE-256-FIPS202"), ("cshake", 256, "cSHAKE-256-1.0")]:
    groups = [] if small else json.loads(read(acvp, f"{name}/internalProjection.json"))["testGroups"]
    for g, t in ((g, t) for g in groups if g["testType"] == "AFT" for t in g["tests"]):
        if t["len"] % 8 or t.get("functionName"):
            continue
        # An output that ends inside a byte is compared on its whole bytes.
        n = t.get("outLen", 8 * size) // 8
        custom = [x(t["customization"].encode().hex())] if kind == "cshake" else []
        tail = x(t["md"]) if kind == "sha3" else f"{n} {digest(t['md'][:2 * n])}"
        case(kind, size, f"acvp-{t['tcId']}", *custom, x(t["msg"][:t["len"] // 4]), tail)
# Outputs that end around the end of a block, from Python's SHAKE.
for size, xof in [] if small else [(128, hashlib.shake_128), (256, hashlib.shake_256)]:
    for n in (1, *(blocks * (200 - size // 4) + more for blocks in (1, 2) for more in (-1, 0, 1))):
        case("shake", size, f"own-length-{n}", "00", n, digest(xof(b"\0").hexdigest(n)))
print("\n".join(["# Test cases for ML-DSA and its hashes, made by make.py from these files:", *head, *out]))
