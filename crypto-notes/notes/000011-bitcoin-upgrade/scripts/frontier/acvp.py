#!/usr/bin/env python3
"""Runs NIST's ACVP vectors for SLH-DSA-SHA2-128s on our two implementations (Appendix J).

../shrincs/shrincs.py is loaded with the standard's parameters, and does everything itself.
hashsig.cpp takes only 32-byte messages and has a randomizer of its own, so it is given the
randomizer and the first hash of the message. It holds whole 32-bit words, so a signature that is a
byte too long or short becomes a word too long or short. A signature that it makes unaided then goes to shrincs.py.

    python3 acvp.py    (about three minutes; needs g++)
"""

import json
import multiprocessing
import os
import platform
import subprocess
import sys
import tempfile
from collections import Counter
from hashlib import sha256

sys.dont_write_bytecode = True
sys.path.insert(0, "../shrincs")
os.environ.pop("SHRINCS_BIP", None)
from reference import load

S = load(SPHX_LAYER_COUNT=7, SPHX_XMSS_HEIGHT=9, SPHX_FORS_HEIGHT=12, SPHX_FORS_COUNT=14)
external = S.encode_message
S.encode_message = lambda ctx, message: message if ctx is None else external(ctx, message)  # None: internal
TESTS = [json.loads(line) for line in open("acvp/slh-dsa-sha2-128s.jsonl")]
for t in TESTS:
    t.update({k: bytes.fromhex(v) for k, v in t.items() if isinstance(v, str) and k not in ("mode", "reason")})


def python(t):
    """Whether shrincs.py gives the expected result."""
    if t["mode"] == "sigVer":
        return S.slh_dsa_verify(t["message"], t["signature"], t["context"], t["pk"][:16], t["pk"][16:]) == t["testPassed"]
    sk_seed, sk_prf, pk_seed, root = (S.word(t["sk"], i) for i in range(4))
    if t["mode"] == "keyGen":
        return S.xmss_node(sk_seed, 0, 9, pk_seed, 6, 0) == root
    signature = S.slh_dsa_sign(t["message"], t["context"], sk_seed, sk_prf, pk_seed, root, t["rnd"])
    return sha256(signature).digest() == t["signatureSha256"]


def request(t):
    """The fields of a line for acvp.cpp, and a function that checks the reply."""
    if t["mode"] == "keyGen":
        return ["k", t["sk"][:16], t["sk"][32:48]], lambda out: out == t["sk"][48:].hex()
    message = S.encode_message(t["context"], t["message"])
    if t["mode"] == "sigVer":
        pk, signature = t["pk"], t["signature"]
        words = signature + bytes(3) if len(signature) % 4 == 1 else signature[: len(signature) // 4 * 4]
        fields = ["v", pk[:16], pk[16:], sha256(signature[:16] + pk + message).digest(), words]
        return fields, lambda out: out == str(int(t["testPassed"]))
    sk_seed, sk_prf, pk_seed, root = (S.word(t["sk"], i) for i in range(4))
    R = S.PRF_msg_sl(sk_prf, t["rnd"] or pk_seed, message)
    fields = ["s", sk_seed, pk_seed, root, sha256(R + pk_seed + root + message).digest(), R]
    return fields, lambda out: sha256(bytes.fromhex(out)).digest() == t["signatureSha256"]


def report(name, results):
    assert len(results) == len(TESTS) and all(results), [t["tcId"] for t, r in zip(TESTS, results) if not r]
    counts = Counter(t["mode"] if t.get("testPassed", True) else "invalid" for t in TESTS)
    print(
        f"{name}: {counts['keyGen']} keys, {counts['sigGen']} signatures made,"
        f" {counts['sigVer']} accepted and {counts['invalid']} rejected, as expected"
    )


with multiprocessing.get_context("fork").Pool(4) as pool:
    report("shrincs.py", pool.map(python, TESTS, 1))

requests = [request(t) for t in TESTS]
lines = "".join(" ".join([f[0]] + [x.hex() for x in f[1:]]) + "\n" for f, _ in requests)
with tempfile.TemporaryDirectory() as d:
    passed = []
    for flags in ["-fno-tree-vectorize"] + ["-mavx2 -mbmi2"] * (platform.machine() == "x86_64"):
        run = lambda *command, **more: subprocess.check_output(command, text=True, **more)
        for name in "acvp", "hashsig":
            run("g++", "-O2", "-w", *flags.split(), name + ".cpp", "-o", f"{d}/{name}")
        replies = run(d + "/acvp", input=lines).splitlines()
        passed.append([check(out) for (_, check), out in zip(requests, replies, strict=True)])
        v = bytes.fromhex(run(d + "/hashsig", *"vector 63 7 16 35 0 14 57344 0".split()))
        assert S.slh_dsa_verify(bytes(32), v[32:], None, v[:16], v[16:32])
    report("hashsig.cpp", [all(r) for r in zip(*passed)])
print("shrincs.py accepts the signature that hashsig.cpp makes unaided.")
