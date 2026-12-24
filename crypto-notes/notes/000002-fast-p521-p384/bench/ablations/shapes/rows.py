#!/usr/bin/env python3
"""rows.py CALLS.csv PHASES.csv [CALLS.csv PHASES.csv]: the rows of shapes.csv. The second pair is in orders searched on the
core; its comparisons end in -searched. The steps of the routines on P-384 are differences of phases: four merged digits
have 276 fewer doublings in the plane than four bases, and in the loop of the chain 22 additions and 352 doublings for 88."""
import csv, sys
out = None
for paths, suffix in zip((sys.argv[1:3], sys.argv[3:]), ("", "-searched")):
    rows = [r for path in paths for r in csv.DictReader(open(path))]
    if not rows: break
    phase = lambda name, form, what: next(float(r[what]) for r in rows if (r["comparison"], r["backend"], r["curve"], r["form"], r["base"]) == ("phases", "ifma", "P-384", name, form))
    steps = {}
    for what in "cycles", "ns":
        short, long = phase("loop of the chain", "four bases", what), phase("loop of the chain", "four merged digits", what)
        d = (long - short) / 264
        steps[what] = (phase("run", "four bases", what) - phase("run", "four merged digits", what)) / 276, d, short / 22 - 4 * d
    for name, cycles, ns in zip(("doubling in the plane", "doubling on the chain", "addition on the chain"), *steps.values()):
        rows.append(dict(comparison="steps", curve="P-384", backend="ifma", op="step", form=name, base="doubling in the plane", scenario="warm",
                         cycles=f"{cycles:.1f}", ns=f"{ns:.1f}", ratio=f"{ns / steps['ns'][0]:.3f}", runs=rows[0]["runs"], how="difference of phases"))
    if not out:
        out = csv.DictWriter(sys.stdout, rows[0].keys(), lineterminator="\n")
        out.writeheader()
    out.writerows(dict(r, comparison=r["comparison"] + suffix) for r in rows)
