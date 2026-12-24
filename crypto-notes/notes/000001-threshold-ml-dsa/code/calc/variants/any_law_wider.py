"""How the counts of Theorem 4 of proofs/lower-bounds/any-law.md fall with wider nonces (the header of
lean/LowerBounds/Reject/AnyLaw/Covariance/Statement.lean).

Run:  python3 any_law_wider.py   (about two minutes on four cores)

The method, the hard pairs, the error of 2^-64 and the reference widths are those of any_law.py, whose functions run here from its
source. One factor scales both widths, and each count is the best over five cuts k. The counts are computed in floating point and
are not proved. The model has no verifier, so the refusals that wider nonces meet are not counted.
"""
import re
import sys
from math import exp, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
LAW = {}
exec((HERE / "any_law.py").read_text().split('print("Control: the bound of the Gaussian file")')[0], LAW)
SIZES, CUTS, FACTORS = (9, 13, 17), (7.8, 7.85, 7.9, 7.95, 8.0), (1.0, 1.1)


def count(job):
    """Attempts for a pass with plain tests and on free inputs."""
    t, factor, k = job
    LAW["C1"], LAW["C2"] = (LAW[n] * LAW["TAU"] / (factor * LAW[s]) ** 2 for n, s in (("N1", "S1"), ("N2", "S2")))
    LAW["B0"] = sqrt(float(LAW["least"](np.array(LAW["C1"]), np.array(LAW["C2"]))))
    g, x = LAW["g_zero"](t, k), LAW["xerr"](k)
    return exp(t * g) * (1 - x) ** t * (1 - t * x), exp(t * g) * (1 - x) ** (2 * t)


if __name__ == "__main__":
    jobs = [(t, f, k) for t in SIZES for f in FACTORS for k in CUTS]
    with Pool(4) as pool:
        got = dict(zip(jobs, pool.map(count, jobs, 1)))
    print("T | factor on the widths | plain tests (best k) | free inputs (best k)")
    for t in SIZES:
        for f in FACTORS:
            best = [max((got[t, f, k][i], k) for k in CUTS) for i in (0, 1)]
            print(f"{t} | {f} | " + " | ".join(f"{x:,.1f} ({k})" if x < 100 else f"{x:,.0f} ({k})" for x, k in best))
    stored = {int(t): float(x) for t, x in re.findall(r"T = (\d+), plain tests: (\S+)", (HERE / "any_law.out").read_text())}
    met = lambda f: [any(abs(got[t, f, k][0] / stored[t] - 1) < 1e-3 for k in CUTS) for t in SIZES]
    good = all(met(1.0)) and not any(met(1.1))
    print("ok  " if good else "FAIL", "at the reference widths one cut gives each count of any_law.out for plain tests; control: at wider ones no cut does")
    sys.exit(0 if good else 1)
