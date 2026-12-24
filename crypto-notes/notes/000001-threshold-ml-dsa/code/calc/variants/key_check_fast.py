"""One rest for a new signer set from stored tables (proofs/pingo-key-moves.md, section 5).

Run: python3 key_check_fast.py              (seconds)
     python3 key_check_fast.py --controls   drops the tables of level 1; each check must then fail
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, lcm

import numpy as np

DROP, failed, rng = "--controls" in sys.argv, [], np.random.default_rng(1)


def run(n, t, top, sample):
    """L times the share for an absent set D, in integers: directly, and from the tables G_K up to level 'top' with the far pieces."""
    g, d = n - t + 1, n - t
    scale = lcm(*range(1, g + 1))
    a = [Fraction(1, g * comb(g - 1, k)) for k in range(g)]
    assert all((scale * x).denominator == 1 for x in a) and all(sum(a[k] * comb(m, k) for k in range(m + 1)) == Fraction(1, g - m) for m in range(g))
    held = np.array([sum(1 << u for u in h) for h in combinations(range(n - 1), g - 1)])
    pieces, ok = rng.integers(-400, 400, (len(held), 8)), True
    for _ in range(sample):
        away = sorted(map(int, rng.choice(n - 1, d, replace=False)))
        meet = sum((held >> u) & 1 for u in away)
        direct = (scale // (g - meet)) @ pieces
        table = lambda k: pieces[(held & sum(1 << u for u in k)) == sum(1 << u for u in k)].sum(axis=0)
        near = sum(int(scale * a[k]) * table(s) for k in range(top + 1) if not (DROP and k == 1) for s in combinations(away, k))
        left = np.array([int(scale * (Fraction(1, g - m) - sum(a[k] * comb(m, k) for k in range(top + 1)))) for m in range(d + 1)])
        assert not left[:top + 1].any()
        far = meet > top
        ok &= bool((near + left[meet[far]] @ pieces[far] == direct).all())
    print("ok  " if ok else "FAIL", f"{t} of {n}: tables up to level {top} and the far pieces give the share exactly")
    failed.extend([] if ok else [n])


for n, t, top, sample in ((7, 5, 1, 15), (10, 7, 2, 40), (13, 9, 2, 40), (19, 13, 3, 20)):
    run(n, t, top, sample)
if DROP:
    print(len(failed), "of 4 checks fail")
    sys.exit(len(failed) != 4)
print("\nOne rest at 17 of 25: highest level kept | MB of tables at 4 bytes | pieces to expand | seconds at 200 microseconds per piece")
for top in (-1, 2, 3, 4, 5):
    far = sum(comb(8, m) * comb(16, 8 - m) for m in range(top + 1, 9))
    print(f"{top} | {sum(comb(24, k) for k in range(top + 1)) * 2816 * 4 / 1e6:.0f} | {far} | {far * 2e-4:.1f}")
sys.exit(bool(failed))
