#!/usr/bin/env python3
"""summary.py [RESULTS]: results/summary.csv, one line a comparison of two forms, with cycles and ratio on each machine."""
import csv, glob, os, sys
top = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)) + "/results"
machines, rows = sorted(os.path.basename(d.rstrip("/")) for d in glob.glob(top + "/*/")), {}
KEY = "comparison curve backend op form base scenario".split()
for m in machines:
    for path in sorted(glob.glob(f"{top}/{m}/*.csv")):
        for r in csv.DictReader(open(path)):
            if r.get("comparison") == "steps": r["form"] += ", " + r["how"].split(", ")[-1]      # one row for each instruction order
            if "ratio" in r: 
                cell = rows.setdefault((os.path.basename(path)[:-4], *(r[k] for k in KEY)), {}); assert m not in cell, r
                cell[m] = r["cycles"], r["ratio"]
out = csv.writer(open(top + "/summary.csv", "w"), lineterminator="\n")
out.writerow(["file"] + KEY + [f"{m} {k}" for m in machines for k in ("cycles", "ratio")])
for key, v in rows.items(): out.writerow([*key, *(x for m in machines for x in v.get(m, ("", "")))])
