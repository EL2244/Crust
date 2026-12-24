#!/usr/bin/env python3
"""convert.py SOURCES LINES OUT [N]: writes published vectors as lines of fields (README.md); with N, the first N of each kind.

LINES holds the files of note 000003, from which the cases for ML-KEM-768, SHA-3 and SHAKE are copied.
SOURCES holds the files that sources.sha256 lists, in the folders
  cavp/         cryptography_vectors of the Python package cryptography_vectors 50.0.2
  wycheproof/   src/data of the Rust crate wycheproof 0.7.0
The files here are for N = 1 and LINES = ../../../../000003-fast-mlkem-mldsa/vectors."""
import collections, hashlib, json, pathlib, re, sys

if len(sys.argv) not in (4, 5):
    sys.exit(__doc__)
source, lines, out = map(pathlib.Path, sys.argv[1:4])
few = int(sys.argv[4]) if len(sys.argv) > 4 else None
for digest, name in map(str.split, open(pathlib.Path(__file__).with_name("sources.sha256"))):
    if not (source / name).is_file() or hashlib.sha256((source / name).read_bytes()).hexdigest() != digest:
        sys.exit(f"{source / name} is missing or differs from sources.sha256")
files, seen = collections.defaultdict(dict), collections.Counter()


def put(name, kind, *fields):
    """Keeps the case unless it is a repeat or its kind has N cases. Cases of kind None are all kept."""
    seen[name, kind] += 1
    if few is None or kind is None or seen[name, kind] <= few:
        files[name][" ".join(str(field).lower() or "-" for field in fields)] = None


def cavp(path, last):
    """The cases of a response file, each ending with a field named in last, with the headers in force."""
    case = {}
    for key, value in re.findall(r"^\[?([\w ()]+?)(?: = (\w*))?\]?\r?$", (source / path).read_text(), re.M):
        case[key] = value
        if key in last:
            yield key, case


def usable(operation, ok, *fields):
    """Whether the case applies: the types fix all lengths, and decapsulation keys are well formed by construction."""
    lengths = {"kem-keygen": (64, 1184, 2400), "kem-encaps": (1184, 32), "kem-check-ek": (1184,),
               "kem-decaps": (2400, 1088), "kem-decaps-seed": (64, 1184, 1088)}.get(operation)
    if operation == "kem-keygen":
        fields = ok, *fields
    if lengths is None or any(len(field) != 2 * length for field, length in zip(fields, lengths)):
        return False
    if operation == "kem-decaps":
        vectors = int.from_bytes(bytes.fromhex(fields[0])[:2304], "little")
        return ok == "1" and all(vectors >> 12 * i & 4095 < 3329 for i in range(1536))
    return True


for name in ("acvp_kem", "wycheproof_kem", "edge_kem"):
    for operation, level, *fields in map(str.split, open(lines / f"{name}.txt")):
        if level == "768" and usable(operation, *fields):
            put(name, None, operation, level, *fields)

for origin in ("cavp", "edge"):
    for function, bits, message, output in map(str.split, open(lines / f"{origin}_sha3.txt")):
        # ML-KEM hashes whole 64-bit words with SHA3-256 and SHA3-512.
        if function == "shake" or bits in ("256", "512") and len(message.strip("-")) % 16 == 0:
            put(f"{origin}_{function}", None, function, bits, message, output)

for bits in (128, 256):
    cases = [dict(case) for _, case in cavp(f"cavp/hashes/SHAKE/SHAKE{bits}Monte.rsp", ["Output"])]
    bounds = (int(cases[0][f"{end} Output Length (bits)"]) // 8 for end in ("Minimum", "Maximum"))
    put("cavp_monte", None, "shake-monte", bits, *bounds, cases[0]["Msg"], *(case["Output"][:32] for case in cases))

for test in ("GFSbox", "KeySbox", "VarKey", "VarTxt", "MMT"):
    text = (source / f"cavp/ciphers/AES/ECB/ECB{test}128.rsp").read_text()
    for case in re.split(r"COUNT", text)[1:]:
        case = dict(re.findall(r"(\w+) = (\w+)", case))
        put("cavp_aes", None, "aes", case["KEY"], case["PLAINTEXT"], case["CIPHERTEXT"])

for direction, last in (("EncryptExtIV", ["Tag"]), ("Decrypt", ["PT", "FAIL"])):
    for end, case in cavp(f"cavp/ciphers/AES/GCM/gcm{direction}128.rsp", last):
        ok = int(end != "FAIL")
        if case["IVlen"] == "96" and (ok or case["Taglen"] == "128"):
            short = case["Taglen"] != "128"
            kind = direction, ok, case["Taglen"] if short else (case["PTlen"], case["AADlen"])
            put("cavp_gcm", kind, "gcm", ok, case["Key"], case["IV"], case["AAD"], case["PT"] * ok, case["CT"], case["Tag"])

for mode in ("gcm", "gmac"):
    for group in json.loads((source / f"wycheproof/aes_{mode}_test.json").read_text())["testGroups"]:
        for t in group["tests"] if (group["keySize"], group["ivSize"]) == (128, 96) else []:
            ok = int(t["result"] == "valid")
            texts = (t["aad"], t["msg"] * ok, t["ct"]) if mode == "gcm" else (t["msg"], "", "")
            put("wycheproof_gcm", None, "gcm", ok, t["key"], t["iv"], *texts, t["tag"])

out.mkdir(exist_ok=True)
for name, cases in files.items():
    (out / f"{name}.txt").write_text("".join(case + "\n" for case in cases))
