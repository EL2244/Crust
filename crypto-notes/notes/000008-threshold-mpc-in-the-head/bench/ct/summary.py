#!/usr/bin/env python3
"""summary.py: the table of README.md from results/cells.csv."""
import csv, os, statistics

GROUPS = {"field": "embed mul dot add_products scale batch psi", "trees": "tree leaves select signature_id lines",
          "equations": "one_vector vectors values coefficients",
          "rounds": "share_from_bytes share_to_bytes quorum round1 round1_allotted round2 round1_damaged round2_forged split finish",
          "long calls": "keygen presign sign forest forest_masked local_keygen"}
rows = [r for r in csv.DictReader(open(os.path.dirname(os.path.abspath(__file__)) + "/results/cells.csv")) if r["lib"] != "control" and r["switch"] == "none"]
short = lambda v: f"{v:.2g}" if v < 10 else f"{v:,.0f}"
print("| processor | passed | differs | open or noisy | " + " | ".join(GROUPS) + " |\n|---|--:|--:|--:" + "|--:" * len(GROUPS) + "|")
for processor in dict.fromkeys(r["processor"] for r in rows):
    own = [r for r in rows if r["processor"] == processor]
    limits = [[float(r["limit_shift"]) for r in own if r["op"] in ops.split() and not r["verdict"].startswith("noisy")] for ops in GROUPS.values()]
    cells = [f"{short(statistics.median(x))}, {short(max(x))}" if x else "–" for x in limits]
    count = lambda verdict: sum(r["verdict"].startswith(verdict) for r in own)
    print(f"| {processor} | {count('pass')} of {len(own)} | {count('differs')} | {count(('open', 'noisy'))} | " + " | ".join(cells) + " |")
