#!/usr/bin/env python3
"""ranges.py [RESULTS]: the tables and ranges of README.md, from bench/ablations/results/MACHINE/schnorr.csv.
Quotients are of times on Intel's cores, whose clock follows the code, and of cycles on the others."""
import csv, glob, os, sys
top = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)) + "/../../bench/ablations/results"
CORES = {"cascade-lake": "ns", "ice-lake": "ns", "granite-rapids": "ns", "zen-3": "cycles", "zen-4": "cycles", "neoverse-v2": "cycles"}
T, C = {}, {}
for core, unit in CORES.items():
    for r in csv.DictReader(open(f"{top}/{core}/schnorr.csv")):
        T.setdefault((core, r["backend"], r["curve"]), {})[r["form"]] = float(r[unit])
        C[core, r["backend"], r["curve"], r["form"]] = float(r["cycles"])
E, V, G, B = "ECDSA verification", "verification", "[k]G", "one of 64"


def show(name, a, b):
    print(name)
    for label, keep in (("detected", lambda k: k == "detected"), ("no routines", lambda k: k != "detected")):
        v = sorted((t[a] / t[b], *k) for k, t in T.items() if keep(k[1]) and a in t)
        if v: print(f"  {label}: {v[0][0]:.3g} {v[0][1:]} to {v[-1][0]:.3g} {v[-1][1:]}, {len(v)} values".replace("'", ""))


def table(*columns):
    print("| core | " + " | ".join(c[0] for c in columns) + " |")
    for core in CORES:
        cell = lambda a, b: f"{T[core, 'detected', 'P-521'][a] / T[core, 'detected', 'P-521'][b]:.2f}" if a in T[core, "detected", "P-521"] else "–"
        print(f"| {core} | " + " | ".join(cell(a, b) for _, a, b in columns) + " |")
    print()


table(("ECDSA over scheme", E, V), ("compressed key", "ECDSA with a compressed key", V), ("roots", "two roots", V), ("single over 64", V, B),
      ("ECDSA over 64", E, B))
table(("signing", "signing", G), ("ECDSA signing", "ECDSA signing", G), ("plain over best", "signing by plain", "signing"))
for core in CORES:
    print(core, "cycles of a permutation:", *(f"{u} {C[core, 'detected', 'P-521', 'permutation by ' + u]:.0f}" for u in ("plain", "avx2", "lines", "pairs")
                                              if (core, "detected", "P-521", "permutation by " + u) in C),
          "| r + ca, reduction:", *(f"{C[core, 'detected', 'P-521', f]:.0f}" for f in ("r + ca", "hash value modulo n")),
          "| signing, [k]G:", *(f"{C[core, 'detected', 'P-521', f]:.0f}" for f in ("signing", G)))
show("ECDSA verification over a verification", E, V)
show("the same with a compressed key", "ECDSA with a compressed key", V)
for part in ("challenge", "two roots", "claim", "R = A"): show(part + " over a verification", part, V)
for m in (2, 3, 4, 6, 8, 16, 32, 64, 128): show(f"one of {m} over a verification", f"one of {m}", V)
show("a verification over one of 64", V, B)
show("ECDSA verification over one of 64", E, B)
for part in ("challenges of 64", "roots of 64", "claims of 64", "64 under one key", "64 with one twice", "64 with one twice and R = A"):
    show(part + " over one of 64", part, B)
for part in ("signing", "key generation", "ECDSA signing", "r + ca", "hash value modulo n"): show(part + " over [k]G", part, G)
for u in ("avx2", "lines", "pairs"): show(f"signing by {u} over plain", "signing by " + u, "signing by plain")
