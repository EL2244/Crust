#!/usr/bin/env python3
"""ranges.py [RESULTS]: the ranges that the text quotes, from results/MACHINE/further.csv and chosen.csv. For each quotient:
over the cores under the detected CPU feature word, then over all backends without routines, each with its ends.
Intel's cores, whose clock follows the code, count in time, the others in cycles, since the cores of a host can differ in clock."""
import csv, glob, os, sys
top = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)) + "/../results"


def read(name):
    T = {}
    for path in sorted(glob.glob(f"{top}/*/{name}.csv")):
        machine = path.split("/")[-2]
        for r in csv.DictReader(open(path)):
            t = T.setdefault((machine, r["backend"], r["curve"]), {})
            t[r["form"]], t["ns of " + r["form"]] = float(r["ns" if machine.endswith(("lake", "rapids")) else "cycles"]), float(r["ns"])
            t["cycles of " + r["form"]] = float(r["cycles"])
    return T


T, CHOSEN = read("further"), read("chosen")
V, TABLES, C, B = "verification", "with per-key tables", "claim", "batch of 64"
slowest = lambda t, head: max(x for k, x in t.items() if k.startswith(head + ": "))


def show(name, f, T=T):
    print(name)
    for label, keep in (("detected", lambda b: b == "detected"), ("no routines", lambda b: b != "detected")):
        v = sorted((f(t), *k) for k, t in T.items() if keep(k[1]))
        ends = [" ".join(w for w in e[1:] if w != "detected") for e in (v[0], v[-1])]
        print(f"  {label}: {v[0][0]:.4g} ({ends[0]}) to {v[-1][0]:.4g} ({ends[1]}), {len(v)} values")


print("Machines:", *sorted({k[0] for k in T}))
print("\nSpeed over ECDSA verification")
for form in (TABLES, "with per-key tables of 256 keys", "with 2 multiples", "with 3 multiples", "with 6 multiples", "even parity", C,
             "batch of 4", "batch of 16", B, "batch of 83", "batch of 64 under one key"):
    show(form, lambda t: t[V] / t[form])
show("claim and a pair of roots", lambda t: t[V] / (t[C] + 2 * t["root among 2"]))
show("batch of 64 and two roots a claim, among 64", lambda t: t[V] / (t[B] + 2 * t["root among 64"]))
print("\nVerifications until stored data has paid for its making")
show("per-key tables", lambda t: t["making per-key tables"] / (t[V] - t[TABLES]))
print("\nTime over ECDSA verification")
for form in ("making per-key tables", "making 6 multiples", "root among 1", "point on the curve", "comb to the verdict"): show(form, lambda t: t[form] / t[V])
show("public key and ECDH", lambda t: (t["public key"] + t["ECDH"]) / t[V])
print("\nRoots")
show("a pair over one", lambda t: 2 * t["root among 2"] / t["root among 1"])
for b in ("ifma", "ifma128", "avx2"):
    v = [2 * t["root among 2"] / t["root among 1"] for k, t in T.items() if k[1] == b]
    print(f"  {b}: {min(v):.4g} to {max(v):.4g}")
for n in (4, 8, 16): show(f"one alone over one among {n}", lambda t: t["root among 1"] / t[f"root among {n}"])
show("share of a pair in a claim with its roots", lambda t: 2 * t["root among 2"] / (t[C] + 2 * t["root among 2"]))
print("\nBatches: a single claim over one in a batch")
for n in (2, 3, 4, 6, 7, 8, 16, 32, 64, 83, 128, 166): show(f"batch of {n}", lambda t: t[C] / t[f"batch of {n}"])
print("\nCalls on secrets: a single call over one among eight; ECDH over the product with both coordinates")
for a, b in (("public key", "public key among 8"), ("signature", "signature among 8"), ("ECDH", "both coordinates")): show(a, lambda t: t[a] / t[b])
print("\nSlowest chosen input over an ordinary one")
BASES = {V: V, "tables": TABLES, "2 multiples": "with 2 multiples", "6 multiples": "with 6 multiples", "even parity": "even parity", C: C, "batch": B}
for head, base in BASES.items(): show(head, lambda t: slowest(t, head) / t[base], CHOSEN)
print("\nEach chosen input over an ordinary one")
for form in [k for k in next(iter(CHOSEN.values())) if ": " in k and " of " not in k.split(": ")[0]]:
    show(form, lambda t: t[form] / t[BASES[form.split(": ")[0]]], CHOSEN)
print("\nSlowest chosen input over an ordinary ECDSA verification")
for head in list(BASES)[1:]: show(head, lambda t: slowest(t, head) / t[V], CHOSEN)
print("\nThe same ordinary calls in both files: the largest difference of a quotient over verification, and of cycles, by core")
for m in sorted({k[0] for k in CHOSEN}):
    both = [(T[k], t) for k, t in CHOSEN.items() if k[0] == m]
    print(f"  {m}: {max(abs(a[f] / a[V] * b[V] / b[f] - 1) for a, b in both for f in BASES.values()):.3f},",
          f"{max(abs(a['cycles of ' + f] / b['cycles of ' + f] - 1) for a, b in both for f in BASES.values()):.3f}")
print("\nShares of a claim")
stages = [0, "claim to the teeth", "claim to the table", "claim to the short pair", C]
for i, name in enumerate(("doublings for the teeth", "table", "lattice reduction and its check", "sum and comparison")):
    show(name, lambda t: (t[stages[i + 1]] - t.get(stages[i], 0)) / t[C])
print("\nShares of a verification by the comb")
stages = [0, "comb to the table", "comb to the scalars", "comb to the verdict"]
for i, name in enumerate(("doublings and table", "scalars with the inversion of s", "sum and comparison")):
    show(name, lambda t: (t[stages[i + 1]] - t.get(stages[i], 0)) / t[stages[3]])
print("\nBy core, detected, P-384 / P-521: microseconds of a verification; speed over it with per-key tables, 6 and 2 multiples, of a claim,")
print("with even parity and in a batch of 64; slowest chosen input over an ordinary one in verification and with per-key tables")
columns = [lambda t: f"{t['ns of ' + V] / 1e3:.0f}"] + [lambda t, f=f: f"{t[V] / t[f]:.2f}" for f in (TABLES, "with 6 multiples", "with 2 multiples", C, "even parity", B)]
slow = [lambda t: f"{slowest(t, V) / t[V]:.1f}", lambda t: f"{slowest(t, 'tables') / t[TABLES]:.1f}"]
for m in sorted(k[0] for k in CHOSEN if k[1:] == ("detected", "P-384")):
    print("|", m, "|", " | ".join(" / ".join(f(X[m, "detected", c]) for c in ("P-384", "P-521")) for X, fs in ((T, columns), (CHOSEN, slow)) for f in fs), "|")
