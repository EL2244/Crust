"""Further codes of proofs/large-lines.md, on all sets: fewer dealers where groups need not divide a stage, and the code on 64 dealers beside 23 cheaters.

Run:  python3 large_codes_fewer.py              (under a minute on two cores)
"""
import subprocess
import sys
import tempfile
from pathlib import Path

from _large_codes import CODES, Q

HERE, P, bad = Path(__file__).resolve().parent, 1021, []
MORE = ((11, 27, (14,), (16, 25, 17, 11), (1, 27)), (16, 44, (32,), (13, 39, 3, 43, 5), (7, 40)), (21, 52, (2, 26), (23, 25, 42, 22), (25, 44)), (23, *CODES[64, 21], (27, 44)))      # f, dealers, R, E, (unit, kept columns)
with tempfile.TemporaryDirectory() as d:
    subprocess.run(["cc", "-O3", "-march=native", "-ffp-contract=off", "-fno-math-errno", "-fno-trapping-math", "-o", d + "/ld", str(HERE / "_lines_distance.c"), "-lm"], check=True)
    def run(f, M, R, E, u, ms=(Q, P)):
        jobs = [subprocess.Popen([d + "/ld"] + [str(x) for x in (M, f, m, *u, len(R), *R, len(E), *E)], stdout=subprocess.PIPE, text=True) for m in ms]
        return [j.communicate()[0].strip().split("\n")[-1] for j in jobs]
    for c in MORE:
        out = run(*c); good = all(x.startswith("none") for x in out); bad += [] if good else [c]
        print("ok  " if good else "FAIL", f"{c[0]} corrupt on {c[1]} dealers: {out[0]}; {out[1]}", flush=True)
    out = run(24, *MORE[3][1:], ms=(Q,)); good = not out[0].startswith("none"); bad += [] if good else ["control"]
    print("ok  " if good else "FAIL", "control: the code on 64 dealers has a word on 24, modulo q")
sys.exit(1 if bad else 0)
