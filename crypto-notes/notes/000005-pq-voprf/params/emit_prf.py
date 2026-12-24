#!/usr/bin/env python3
"""Writes code/core/src/params_prf.rs from the cat3 entry of params/primes.json."""
import json, pathlib
c = json.load(open(pathlib.Path(__file__).parent / "primes.json"))["cat3"]
p = int(c["p"])
def words(name, doc, x, top=None):
    n = -(-(top or x).bit_length() // 64)
    assert 0 <= x < 1 << (64 * n)
    w = [f"0x{(x >> (64 * i)) & (2**64 - 1):016x}" for i in range(n)]
    rows = "".join("    " + ", ".join(w[i:i + 4]) + ",\n" for i in range(0, n, 4))
    return f"/// {doc}\npub const {name}: [u64; {n}] = [\n{rows}];\n"
out = ["//! The PRF field (SPEC.md 2.1), in little-endian words. Written by params/emit_prf.py.\n"]
out.append(words("PRF_P", "The prime p.", p))
out.append(words("PRF_G", "g = (p - 1) / l.", int(c["g"])))
out.append(words("PRF_L", "The order l of the image of chi.", int(c["l"])))
for d in ("256", "64"):
    r = c["rings"][d]
    tp = r["t_prime"]
    out.append(words(f"Y0_{d}", f"y0 for d = {d}.", int(r["y0"]), p))
    out.append(words(f"TP0_{d}", f"The constant coefficient of t' mod p, for d = {d}.", int(tp[0]) % p))
pathlib.Path(__file__).parent.parent.joinpath("code/core/src/params_prf.rs").write_text("\n".join(out))
