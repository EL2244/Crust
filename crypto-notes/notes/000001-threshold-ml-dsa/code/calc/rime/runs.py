"""Runs honest attempts end to end and hands each signature to a stock verifier.

Run: python3 runs.py   (two small rows, about two minutes)
     python3 runs.py --all _rows.json OUT.json ACCEPTED [PROCESSES]   (as _runs.json was made, with ACCEPTED 300)
The verifier is the ML-DSA of the cryptography package. The control verifies each signature on a changed message.
"""
import json
import sys
from multiprocessing import Pool

from _simulate import run

if __name__ == "__main__":
    if sys.argv[1:2] == ["--all"]:
        rows, accepted, parts = json.load(open(sys.argv[2])), int(sys.argv[4]), 4
        jobs = [(r["set"], r["line"], r["ratio"], r["form"], max(400, int(accepted * r["m"] ** r["t"])) // parts, 77 + i)
                for r in rows for i in range(parts)]
        with Pool(int(sys.argv[5]) if len(sys.argv) > 5 else None) as pool:
            out = pool.map(run, jobs, 1)
        for j, r in enumerate(rows):
            r["run"] = {k: sum(x[k] for x in out[parts * j:parts * (j + 1)]) for k in out[0]}
        json.dump(rows, open(sys.argv[3], "w"), indent=0)
        sys.exit(0)
    for r in json.load(open("_rows.json")):
        if (r["t"], r["n"]) == (2, 3) and r["set"] in (65, 87):
            u = run((r["set"], r["line"], r["ratio"], "masked", 120, 5))
            print(f"ML-DSA-{r['set']} 2 of 3: {u['attempts']} attempts, {u['accepted']} accepted by both, "
                  f"{u['signed']} combined, {u['verified']} verified, {u['forged']} on a changed message")
