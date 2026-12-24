"""The search behind Table 2 of proofs/lower-bounds/joint-engines.md: the bound on the mass at the ends for every end point X up to 0.4 over the least one.

Run:  python3 joint_engines_search.py           computes the bounds from the stored scores, in all 28 cells
      python3 joint_engines_search.py --write   builds _joint_engines_solver.cpp (g++, libquadmath) and writes _joint_engines_search.txt; about five core-hours
                                                (--write RATIO writes the cells of one ratio again)

For each ratio and level J, --write finds the least X at which the solver reaches J, by secants, and runs the solver near it. Each run gives a score,
and each score bounds the mass for all X near its own. The file keeps the fewest scores that, beside the score of the cell in _joint_engines_laws.txt,
hold the bound within 0.3 bit of the bound that fixes the cell. Near the least X only scores at the level itself bound well, so these runs end within
0.02 bit of it, on finer grids at the ratios 2 to 12.6. Under the least X some runs take a slightly larger J. The cells are read from joint_engines.out.
X counts deviations of the distribution, so it is the X of the text over sqrt(alpha). All bounds are sums on grids, at steps of 0.001 in X. The largest
bound and its place come from the few scores that are kept, and more scores lower it. The least X and the largest mass are the solver's own figures.
"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from math import log, log2, sqrt
from pathlib import Path

import numpy as np

from _joint_engines import LD, bounds

HERE = Path(__file__).resolve().parent
DATA, GRID = HERE / "_joint_engines_search.txt", {"0.5": "0.1", "1": "0.1", "2": "0.1", "4.7": "0.21", "12.6": "0.25", "50": "0.4", "165": "0.4"}
RUNS = ((-50, 0), (-20, 0), (-12, 0), (-20, 0.45), (-12, 0.3), (-5, 0.2), (4, 0), (12, 0), (25, 0), (60, 0), (150, 0), (400, 0))      # thousandths over the least X, bits over the level
runs = lambda ratio: RUNS + ((100, 0), (200, 0), (250, 0), (300, 0), (350, 0)) * (ratio == "165")      # under narrow noise a score serves fewer X
numbers = lambda v: np.array([LD(t) for t in v], dtype=LD)
laws = {}
for line in (HERE / "_joint_engines_laws.txt").read_text().splitlines()[1:]:
    v = line.split()
    laws.setdefault((v[0], v[1]), []).append((round(1000 * float(v[2])), numbers(v[5 + int(v[4]):])))


def own(cell, first):
    """The end point and the score of the stored distribution that fixes the cell: the first one over the least X."""
    return min((x for x in laws[cell] if x[0] > first), key=lambda x: x[0])


def solver(program, ratio, level, x, *more):
    return subprocess.run([program, ratio, f"{level:g}", f"{x / 1000:.3f}", GRID[ratio], *more], capture_output=True, text=True, check=True, env=os.environ | {"TOL": "0.02"}).stdout


def least(program, ratio, level):
    """The X, in thousandths, at which the least information meets the level. The solver runs to a finer level, so that it resolves values on both sides."""
    t, al = int(level), float(ratio) / (1 + float(ratio))
    x, seen = round(1000 * (1.05 * sqrt(-2 * t * log(2) * al / (2 - al)) + 0.5)), []
    for _ in range(12):
        seen.append((x, float(solver(program, ratio, t - 4, x, "least").split()[1])))
        (x1, j1), (x2, j2) = seen[-2 if len(seen) > 1 else -1], seen[-1]
        slope = (j2 - j1) / (x2 - x1) if x1 != x2 and (j2 - j1) / (x2 - x1) < -0.004 else -0.015
        x = x2 + round(max(-500, min(500, (t - j2) / slope)))
        if abs(j2 - t) < 0.04:
            return x
    raise SystemExit("no convergence")


def keep(job):
    """The lines of one cell: the least X with the largest mass that a run at the level found, and the fewest scores that cover all X."""
    cell, first, outs = job
    x, psi = own(cell, first)
    found = [out.split("\n")[0].split() for out in outs]
    scores = [" ".join(["score", v[3]] + v[6 + int(v[5]):]) for v in found]
    each = [bounds(*cell, float(s.split()[1]), numbers(s.split()[2:]), (first + 400) / 1000) for s in scores]
    best = bounds(*cell, x / 1000, psi, (first + 400) / 1000)
    aim, kept = max(best[x] * 2 ** 0.29, np.min(each + [best], axis=0).max() * 1.01), []
    while best.max() > aim:
        at = np.argmax(best > aim)
        kept.append(max(range(len(each)), key=lambda i: np.argmax(np.append(np.minimum(best, each[i])[at:] > aim, True))))
        best = np.minimum(best, each[kept[-1]])
    mass = max(float(re.search(r"log2eta (\S+)", out).group(1)) for out, (d, more) in zip(outs, runs(cell[0])) if d > 0)
    return "\n".join([f"cell {cell[0]} {cell[1]} {first / 1000:.3f} {mass:.2f}"] + [scores[i] for i in sorted(kept, key=lambda i: runs(cell[0])[i])]) + "\n"


def cover(job):
    cell, first, scores, spoil = job
    x, psi = own(cell, first)
    mine = bounds(*cell, x / 1000, psi, (first + 400) / 1000, spoil)
    best = np.min([mine] + [bounds(*cell, z, s, (first + 400) / 1000, spoil) for z, s in scores], axis=0)
    return np.argmax(best > 0) - first, x - first, log2(mine[x]), log2(best.max()), best.argmax() - first, log2(best[-1])


def check(name, holds, shown=""):
    print(("ok   " if holds else "FAIL ") + name + (": " + shown if shown else ""))
    return holds


if __name__ == "__main__":
    if "--write" in sys.argv:
        cells = [c for c in laws if sys.argv[-1] in ("--write", c[0])]
        with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
            subprocess.run(["g++", "-O2", "-o", folder + "/solver", str(HERE / "_joint_engines_solver.cpp"), "-lquadmath"], check=True)
            firsts = list(pool.map(lambda c: least(folder + "/solver", *c), cells))
            outs = [[pool.submit(solver, folder + "/solver", r, int(t) + more, x + d) for d, more in runs(r)] for (r, t), x in zip(cells, firsts)]
            outs = [[x.result() for x in row] for row in outs]
        parts = {tuple(x.split()[:2]): "cell " + x for x in DATA.read_text().split("cell ")[1:]} if DATA.exists() else {}
        with ProcessPoolExecutor() as pool:
            parts.update(zip(cells, pool.map(keep, zip(cells, firsts, outs))))
        DATA.write_text("# python3 joint_engines_search.py --write; cell: ratio, log2 J, least X, log2 of the largest mass found; score: end point, values on the grid of outputs\n"
                        + "".join(parts[c] for c in sorted(laws, key=lambda c: -float(c[0]))))
    table = {(float(a), int(b)): int(c) for a, b, c in re.findall(r"ratio (\S+), J = 2\^(-\d+): (\d+): bound", (HERE / "joint_engines.out").read_text())}
    jobs, mass = [], []
    for v in map(str.split, DATA.read_text().splitlines()[1:]):
        if v[0] == "cell":
            jobs.append(((v[1], v[2]), round(1000 * float(v[3])), [], False))
            mass.append(float(v[4]))
        else:
            jobs[-1][2].append((float(v[1]), numbers(v[2:])))
    with ProcessPoolExecutor() as pool:
        rows, spoilt = list(pool.map(cover, jobs)), list(pool.map(cover, [j[:3] + (True,) for j in jobs[-8:]]))
        fewer = list(pool.map(cover, [j[:2] + (j[2][1:], False) for j in jobs[-8:]]))
    cell = [table[float(j[0][0]), int(j[0][1])] for j in jobs]
    print("ratio, log2 J | the solver's least X | over it: first X with a bound, X of the cell, X of the largest bound | log2: bound of the cell, largest bound, largest mass found, bound at 0.4 | cell")
    for j, r, m, c in sorted(zip(jobs, rows, mass, cell), key=lambda z: (float(z[0][0][0]), -int(z[0][0][1]))):
        print(f"  {j[0][0]}, {j[0][1]} | {j[1] / 1000:.3f} | {r[0] / 1000:.3f}, {r[1] / 1000:.3f}, {r[4] / 1000:.3f} | {r[2]:.2f}, {r[3]:.2f}, {m:.2f}, {r[5]:.1f} | {c}")
    sys.exit(0 if all([
        check("all 28 cells are searched, and the X of each lies within 0.05 over the least X", len(rows) == 28 and all(r[1] < 50 for r in rows), f"{min(r[1] for r in rows) / 1000} to {max(r[1] for r in rows) / 1000}"),
        check("the largest bound lies within 0.3 bit of the bound that fixes the cell", all(r[3] - r[2] < 0.3 for r in rows), f"at most {max(r[3] - r[2] for r in rows):.2f}"),
        check("each cell holds for all X up to 0.4 over the least X", all(-r[3] >= c for r, c in zip(rows, cell)), f"least room {min(-r[3] - c for r, c in zip(rows, cell)):.2f} bit"),
        check("the largest mass found lies within 0.5 bit under the largest bound", all(0 < r[3] - m < 0.5 for r, m in zip(rows, mass)), f"at most {max(r[3] - m for r, m in zip(rows, mass)):.2f}"),
        check("control: with changed scores none of eight cells holds", not any(-r[3] >= c for r, c in zip(spoilt, cell[-8:]))),
        check("control: nor with the lowest score left out", not any(-r[3] >= c for r, c in zip(fewer, cell[-8:])))]) else 1)
