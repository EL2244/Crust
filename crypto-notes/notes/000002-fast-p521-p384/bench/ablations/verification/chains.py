#!/usr/bin/env python3
"""chains.py [RESULTS]: the ranges that the text quotes, from results/MACHINE/chains.csv, by kind of backend and without
routines. Intel's cores count in time and the others in cycles, as in ranges.py."""
import csv, glob, os, sys
top = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)) + "/../results"
T = {}
for path in sorted(glob.glob(top + "/*/chains.csv")):
    for r in csv.DictReader(open(path)):
        machine = path.split("/")[-2]
        T.setdefault((machine, r["backend"], r["curve"]), {})[r["form"]] = float(r["ns" if machine.endswith(("lake", "rapids")) else "cycles"])
KINDS = (("portable",), ("mulx", "words"), ("neon", "sve"), ("avx2", "ifma128", "ifma"))
ONE, COMB, HALF, CALL = "chain", "chain; comb of G", "half size; comb of G", "fastp_verify"
span = lambda v: f"{min(v):.3f} to {max(v):.3f}" if max(v) < .1 else f"{min(v):.2f} to {max(v):.2f}"

print("Machines:", *sorted({k[0] for k in T}))
print("| time of | over | " + " | ".join(", ".join(k) for k in KINDS) + " | all |")
for a, b in ((COMB, ONE), ("chain in constant time", COMB), (CALL, COMB),
             (ONE, "half chain"), (COMB, "half chain; comb of G"), (CALL, "fastp_verify_multiples"),
             (ONE, "half size"), (COMB, HALF), (CALL, "fastp_check_claim"), ("fixed places", HALF), ("third size", HALF),
             (ONE, "even by half size"), (COMB, "even by half size; comb of G"), (COMB, "even at fixed places"), (CALL, "fastp_verify_even"),
             (HALF, "fastp_check_claim"), ("fixed places", "fastp_check_claim"), ("third size", "fastp_check_claim"),
             ("even by half size; comb of G", CALL), ("recode and check", "half size")):
    cells = [[t[a] / t[b] for k, t in T.items() if k[1] in kind] for kind in KINDS]
    print("|", a, "|", b, "|", " | ".join(span(v) for v in cells + [sum(cells, [])]), "|")
print("\nchain in constant time over chain; comb of G, by core")
for m in sorted({k[0] for k in T}):
    print(m, span([t["chain in constant time"] / t[COMB] for k, t in T.items() if k[0] == m and k[1] != "detected"]))
print("\nthe quickest form on a chain over the call of fastp.h under the detected CPU feature word, P-384 / P-521: claim; third size; even over fastp_verify")
for m in sorted({k[0] for k in T}):
    d = [T[m, "detected", c] for c in ("P-384", "P-521")]
    print(m, *(" / ".join(f"{min(t[x] for x in a) / t[b]:.2f}" for t in d) for a, b in (
        ((HALF, "fixed places"), "fastp_check_claim"), (("third size",), "fastp_check_claim"),
        (("even by half size; comb of G", "even at fixed places"), CALL))), sep="; ")
