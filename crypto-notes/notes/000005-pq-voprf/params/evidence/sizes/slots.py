#!/usr/bin/env python3
"""Suites like V192 with 80 slots, built by ../../gen.py and verified by check.py. Not implemented, and without a Lean instance.
usage: slots.py > slots.out"""
import json, os, subprocess, sys, tempfile
P = os.path.dirname(os.path.abspath(__file__)) + "/../.."; sys.path.insert(0, P)
import gen
from choice import CHOICE
c = CHOICE["V192"]; N, n, d, _, tau, _ = c["sh"]
print("form | m, G, du, dv, J1, J2 | -log2 p_max | mean request, bytes | mean key, bytes")
for form, x in (("two ciphertexts", (5, 2, 26, 20, 392, 280)), ("ten columns", (10, 1, 26, 20, 360, 296))):
    J = gen.head(CHOICE | {"V192": dict(c, sh=(N, n, d, x[0], tau, x[1]), **dict(zip(("du", "dv", "J1", "J2"), x[2:])))}); s = J["suites"][list(CHOICE).index("V192")]
    with tempfile.NamedTemporaryFile("w") as f:
        json.dump(J, f); f.flush()
        out = subprocess.run([sys.executable, "check.py", "--emit"], cwd=P, env=dict(os.environ, SUITES=f.name), capture_output=True, text=True, check=True).stdout
    z = json.loads(out.splitlines()[-1])["V192"]["sizes"]
    print(form, "|", *x, "|", s["slots"]-s["n_main"], "|", z["request_mean"], "|", 2 + z["pk"] + z["pi_pk_mean"])
