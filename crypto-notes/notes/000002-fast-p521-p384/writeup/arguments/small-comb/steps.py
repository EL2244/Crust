#!/usr/bin/env python3
"""The steps R <- 2R + T of a comb that starts from 2P: the conditions for the layouts in use, and all scalars on small orders."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../programs")
from curves import CURVES
from layouts import small, go
ORDER = {c.bits: c.n for c in CURVES.values()}

bound = lambda c, t: sum(1 << c * v for v in range(t))
fits = lambda n, c, t: c >= 2 and t >= 2 and n < 1 << c * t and 1 << c <= ((1 << c * t) - n) // 2 and bound(c, t) + 2 < n

def columns(u, c, t): return [sum((2 * (u >> c * v + j & 1) - 1) << c * v for v in range(t)) for j in range(c)]

def fails(n, c, t, k, start):
    """the first step, counted from 1, with R = T, 2R + T = 0, or R or T zero modulo n; 0 if there is none"""
    u = k + ((1 << c * t) - 1 - n) // 2 - (1 << c if start else 0)
    T = columns(u, c, t)
    R = 2 if start else T.pop()
    for i, x in enumerate(reversed(T), 1):
        if (R - x) % n == 0 or (2 * R + x) % n == 0 or R % n == 0 or x % n == 0: return i
        R = 2 * R + x
    assert R == 2 * k - n
    return 0

rows = {(b, c) for b, _, _, c, _, join, *_ in small() + go() if "2P" in join}      # the others are for make check-layouts in code/small
assert all(fits(ORDER[b], c, -(-b // c)) and 4 * bound(c, -(-b // c)) < 3 * ORDER[b] for b, c in rows)
print("numbers of columns in the layouts that start from 2P, all of which meet the conditions:", ", ".join("P-%d %d" % r for r in sorted(rows)))

primes = [n for n in range(11, 1 << 11, 2) if all(n % d for d in range(3, int(n**.5) + 1, 2))]
cases = scalars = bad = bare = 0
for n in primes:
    for c in range(2, 12):
        for t in range(2, 7):
            if fits(n, c, t):
                cases += 1; scalars += n - 1
                bad += sum(fails(n, c, t, k, True) > 0 for k in range(1, n))
                bare += any(fails(n, c, t, k, False) for k in range(1, n))
assert bad == 0
print("prime orders below 2^11: %d layouts, %d scalars, %d exceptional; from the top column instead of 2P, %d layouts have an exceptional scalar" % (cases, scalars, bad, bare))
n, c, t = next((n, c, t) for n in primes for c in range(2, 12) for t in range(2, 7)
               if n < 1 << c * t and 1 << c <= ((1 << c * t) - n) // 2 and not fits(n, c, t) and any(fails(n, c, t, k, True) for k in range(1, n)))
print("a bound on the largest column is needed: n = %d, %d columns, %d teeth, largest column %d, fails" % (n, c, t, bound(c, t)))

n, c, t = ORDER[384], 64, 6
hits = sum(fails(n, c, t, sum((s >> 2 * v & 3) << c * v + c - 2 for v in range(t)) + (1 << 200) + 12345, False) == 1 for s in range(1 << 2 * t))
print("P-384, six bases, from the top column: the first step has R = T for %d of %d patterns of signs in the two top columns" % (hits, 1 << 2 * t))
