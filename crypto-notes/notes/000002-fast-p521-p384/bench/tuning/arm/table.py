#!/usr/bin/env python3
"""table.py [--write]: the table of README.md, from arm.csv.  Fails if README.md has another."""
import collections, csv, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
best = collections.defaultdict(dict)
for r in csv.DictReader(open(here + "/../../results/tuning/arm.csv")):
    k = re.sub(r":? (lead|lag|shifts) .*", "", r["form"])
    best[k][r["core"]] = min(best[k].get(r["core"], 1e9), float(r["cycles"]))
rows = {"doubling: 36 fold": "six words, 36 word products, folds", "doubling: 27 fold": "six words, 27 word products, folds", "doubling: 18 fold": "six words, 18 word products, folds", "doubling: 36 montgomery": "six words, 36 word products, Montgomery",
        "doubling: 27 montgomery": "six words, 27 word products, Montgomery", "doubling: 18 montgomery": "six words, 18 word products, Montgomery", "doubling in eight: 48-bit limbs": "eight limbs, eight multiplications",
        "doubling: 48-bit limbs": "eight limbs, seven multiplications", "alone": "fourteen limbs, NEON alone", "shared": "fourteen limbs, shared"}
cores = list(best["alone"])
table = ["| | " + " | ".join(cores) + " |", "|---|" + "--:|" * len(cores)] + [f"| {name} | " + " | ".join(f"{best[k][c]:,.0f}" for c in cores) + " |" for k, name in rows.items()]
text = open(here + "/README.md").read()
new = re.sub(r"(<!-- table -->\n)(\|.*\n)*", lambda m: m[1] + "\n".join(table) + "\n", text)
if "--write" in sys.argv:
    open(here + "/README.md", "w").write(new)
elif new != text:
    sys.exit("README.md differs from arm.csv")
