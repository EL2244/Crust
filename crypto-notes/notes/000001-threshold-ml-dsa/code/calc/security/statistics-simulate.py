"""Rates and correlations of Moulin attempts in the clear (security/moulin-distributions.md, Table 1).

Run: python3 statistics-simulate.py [KEYS BLOCKS]

It needs a C compiler. The default of 8 keys and 500 blocks takes about a minute. Table 1 is from 400 keys and 2,500 blocks on other seeds,
whose sums stand in _statistics-simulate-large.txt.
"""
import subprocess
import sys
import tempfile
import numpy as np

keys, blocks = (sys.argv[1:3] + ["8", "500"])[:2] if len(sys.argv) > 2 else ("8", "500")


def summary(lines):
    rows = [line.split() for line in lines.splitlines()]
    get = lambda name, k=1: np.array([float(r[r.index(name) + k]) for r in rows])
    live, accepted, whole = get("live").sum(), get("acc"), get("whole")
    count, total, squares = (get("hints", k).sum() for k in (1, 2, 3))
    late = 1 - get("sign") / accepted
    spread = max(0, late.var(ddof=1) - (late * (1 - late) / accepted).mean())**0.5
    ones, pairs = get("sums"), sum(get("pairs", 1 + 4 * k) for k in range(6)) / 6
    mean = ones / (4 * whole)
    var = mean * (1 - mean)
    tie = (pairs - whole * mean**2 + whole * var / (4 * whole - 1)).sum() / (whole * var).sum()
    return (f"{live:.0f} attempts: accepted {accepted.sum() / live:.3f}, signed {get('sign').sum() / live:.3f}, first offset {get('idx').sum() / live:.3f},"
            f" hints {total / count:.1f} (deviation {(squares / count - (total / count)**2)**0.5:.1f}), accepted and unfit {1 - get('sign').sum() / accepted.sum():.4f}"
            f" (spread among keys {spread:.4f}); correlation of accept bits {tie:+.4f}, error {(6 * whole.sum())**-0.5:.4f}")


with tempfile.TemporaryDirectory() as folder:
    for row, name, plant in ((1, "FIPS 204 key", "0"), (0, "lopsided key", "0"), (0, "control, a shared digit of E", "1")):
        subprocess.run(["cc", "-O3", "-march=native", "-ffp-contract=off", f"-DROW={row}", "-o", folder + "/attempt", "_statistics-attempt.c", "-lm"], check=True)
        print(name + ",", summary(subprocess.run([folder + "/attempt", "3", keys, blocks, "1", plant], capture_output=True, text=True, check=True).stdout))
