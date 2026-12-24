"""The squares of the changed relation in proofs/pingo-robust.md: shells with both ends, and the bounds of the dispute on responses.

Run: python3 blame_squares.py              (about two minutes)
     python3 blame_squares.py --controls   gives Scan 34 tries in place of 98 for (R4) and 8 for (R3), and Four no first root for R1; each check must then fail
"""
import sys
from math import isqrt, log2

import numpy as np
from scipy.stats import chi

from _blame import HIGH4, LOW3, LOW4, HIGH3
from _shared_fixed import M, four, three

CONTROL, failed = "--controls" in sys.argv, []
TRIES = 34 if CONTROL else 98


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found, flush=True)
    failed.extend([] if ok else [name])


def two(m):
    """Whether m is a sum of two squares."""
    while m and m % 2 == 0:
        m //= 2
    p = 3
    while p * p <= m and m % 4 != 3:
        e = 0
        while m % p == 0:
            m, e = m // p, e + 1
        if p % 4 == 3 and e % 2:
            return False
        p += 2
    return m % 4 != 3


print("lower ends of (R4):", LOW4)
print("upper ends of (R4):", HIGH4)
need, mass, top = [], 0.0, 0
for l in range(16):
    for r in range(LOW4[l], HIGH4[l] + 1):
        n = 4 * (r - LOW4[l]) * (HIGH4[l] - r) + 1
        s, j = isqrt(n), 0
        while not two(n - (s - j)**2):
            j += 1
        need.append(j + 1)
        top = max(top, n)
        if j + 1 > 34:
            mass += chi.pdf(r / 4096, 257) / 4096
            hard = n
print(f"{len(need)} values under 2^{top.bit_length()}, at most {max(need)} tries; over 34 tries: {sum(j > 34 for j in need)} values, of chance 2^{log2(mass):.1f} per latent")
check("Scan finds three squares for each value of (R4)", max(need) <= TRIES and sum(x * x for x in three(hard, 34, TRIES)) == hard)

rng, adds = np.random.default_rng(1), lambda values, found: all(sum(x * x for x in roots) == n for n, roots in zip(values, found))
values = [4 * int(x) + 1 for x in rng.integers(0, 1020000**2, 300)] + [4 * 1020000**2 + 1, 1]
found = [[0] + three(n % 2**34 | 1, 34) if CONTROL else four(n) for n in values]
worst = max(max(roots[1:]) for roots in found)
check("Four serves the bounds of R1, whose first root is under 2^21 and other roots under 2^12", adds(values, found) and worst < 2**12 and 2 * 1020000 < 2**21, worst)

widest = max(b - a for a, b in zip(LOW3, HIGH3))
print(f"ranks lie in [M p_(l+1), M p_l - 1], widths from {min(b - a for a, b in zip(LOW3, HIGH3))} to {widest}, M = 2^{log2(M):.0f}")
values = sorted({4 * (r - a) * (b - r) + 1 for a, b in zip(LOW3, HIGH3) for r in [a, (a + b) // 2, b, *map(int, rng.integers(a, b + 1, 20))]})
even = lambda n: isqrt(n) & ~1
found = [[even(n)] + three(n - even(n)**2, 34, 8) if CONTROL else four(n) for n in values]
print(f"{len(values)} values of (R3) at true ranks; after the first root they leave up to 2^{log2(max(n - even(n)**2 for n in values)):.1f}")
print(f"any rank leaves 1 mod 4 and at most 4 * {widest} + 3, and shared_fixed_squares.py proves 98 tries for all such values under 2^34")
check("Four serves (R3), with a first root under 2^30 and other roots under 2^16",
      adds(values, found) and 4 * widest + 3 < 2**32 and all(roots[0] < 2**30 and max(roots[1:]) < 2**16 for roots in found))
if CONTROL:
    print(len(failed), "of 3 checks fail")
sys.exit(len(failed) != 3 if CONTROL else bool(failed))
