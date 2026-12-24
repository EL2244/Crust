"""Bytes of Ogive's three signers on the rows that Theorem 1 and the specification print, at all numbers of rounds, in the model of ogive_costs.py.

Run: python3 ogive_on_rows.py      (under a minute)
ogive_costs.py takes the best widths for each cell. Here each line keeps the row that sends least at 3.2 rounds, and on a grid half an image takes the 864 bytes of 512 points.
"""
from pathlib import Path

exec((Path(__file__).absolute().parent / "ogive_costs.py").read_text().split('print("1. Checks")')[0])
image = lambda v, grid: 0.864 if grid else 0.960
KITS = {g: pool_bytes(1024, *kit_counts(*g, 2)) / 1024 for g in GRIDS}
print("pieces, N | V/10^5, B, level | kB sent at", THREE, "rounds on this row | at the best widths")
for grid in (False, True):
    for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
        for n in (3, 4, 5) if grid else (3, 4, 5, 10):
            _, lg, nb, hidden, v, B, level, lo, hi, low, c, pts, every = fit(bound(dist, n - 3, 3 * comb(n, 3), 20000)[0], grid)
            print(f"{name}{' on a grid' * grid}, {n} | {v / 1e5:.0f}, {B:.4f}, {level:.3f} | {line(pts)} | {line(every)}")
