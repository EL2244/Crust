#!/usr/bin/env python3
"""Numbers for proofs/adaptive-rime.md and proofs/adaptive-nilas.md.

Run:  python3 adaptive-rime-nilas.py      (a few seconds)
It prints three tables and ends with the line "all checks pass". Expected values, among others:
  Rime 3 of 5: factors 10, 16, 10;  7 of 10: 210, 848, 210;  Nilas 3 of 128: 6.67 and 2.19
  log2 of the chance of a short kernel vector: under -700 in every row, and positive in the control
Controls that must fail: a box that is too wide, a cycle bound that is too small.
"""
import itertools
import math
from math import comb, log2

Q = 8380417
ok = True


def check(name, passed):
    global ok
    ok = ok and passed
    print(f"  check {name}: {'pass' if passed else 'FAIL'}")


print("1. Factors lost to adaptive corruption (bits in parentheses)")
for t, n in [(2, 2), (2, 3), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (5, 7), (7, 10), (17, 25), (67, 100), (3, 128)]:
    sets = comb(n, t - 1)
    every = sum(comb(n, f) for f in range(t))
    twin = sets if n > t else n * (n + 1) // 2
    best, j = min((comb(n, j) / comb(n - t, j - 1), j) for j in range(1, n - t + 2))
    other = comb(n - 1, j - 1) / comb(n - t, j - 1)
    print(f"  {t} of {n}: Rime UF-1 {sets:.4g} ({log2(sets):.2f}), released black box {every:.4g} ({log2(every):.2f}), "
          f"with twins {twin:.4g} ({log2(twin):.2f}); Nilas N ({log2(n):.2f}), 4N ({log2(4 * n):.2f}), "
          f"random set of {j}: {best:.2f} and {other:.2f}")
print("  planned committees at 3 of 5:", [round(e * log2(10), 1) for e in (2, 4)], "bits")


def kernel(b1, b2):
    """log2 of a union bound on Pr[some x != 0 has A x1 + x2 = 0, |x1| <= b1, |x2| <= b2] for uniform A.

    Let all of x1 vanish at exactly r of the 256 roots mod q. Then A x1 is uniform on q^(6 (256 - r)) values, an
    element of that ideal is fixed by 256 - r coefficients, and a nonzero one has 2-norm at least q^(r / 256)."""
    terms = []
    for r in range(256):
        least = Q ** (r / 256)
        if least > 16 * b1:
            break
        second = 6 * log2(2 * b2 + 1) if least <= 16 * b2 else 0
        terms.append(log2(comb(256, r)) + (256 - r) * (5 * log2(2 * b1 + 1) + second - 6 * log2(Q)))
    top = max(terms)
    return top + log2(sum(2 ** (x - top) for x in terms))


print("2. Two short preimages of one image: log2 of the chance (the box holds differences)")
rows = [("Rime, pieces in [-4, 4]", 8, 8), ("Rime, Gaussian pieces, 13 deviations", 2 * 104, 2 * 20)]
WIDE = [(47899, 1990), (25508, 1075), (44065, 1852), (48629, 2033), (38449, 1617), (43013, 1796), (40010, 1685),
        (95520, 4037), (195607, 8222)]  # 256 times the variances of a piece: suite 7, then renewal at 3 of 5
for v in WIDE:
    rows.append((f"Rime, pieces of variance {v[0]} / 256 and {v[1]} / 256", *(2 * math.ceil(13 * (x / 256) ** .5) for x in v)))
for name, w in [("T <= 9", 26), ("T <= 17", 17), ("T <= 67", 10), ("T <= 128", 5)]:
    rows.append((f"Nilas, {name}, 9 deviations", 2 * math.ceil(9 * 12.8 * 50 ** .5), 2 * math.ceil(9 * 12.8 * w ** .5)))
for e, v1, v2 in ((2, 95520 / 256, 4037 / 256), (4, 195607 / 256, 8222 / 256)):
    rows.append((f"renewal with images, 3 of 5, {e} generations", *(2 * math.ceil(13 * (11 ** .5 + 1) * v ** .5) for v in (v1, v2))))
for name, b1, b2 in rows:
    print(f"  {name}: {kernel(b1, b2):.0f}")
check("all rows under -700", all(kernel(b1, b2) < -700 for _, b1, b2 in rows))
check("control, a box of 20,000 gives no bound", kernel(20000, 20000) > 0)

print("3. Nilas's lower bound: most indices i with {i, .., i + T - 1} meeting J in i alone, over all sets J")
worst = {}
for n in range(2, 13):
    for t in range(2, n + 1):
        worst[t, n] = max(sum(all((i + k) % n not in js for k in range(1, t)) for i in js)
                          for size in range(1, n + 1) for js in map(set, itertools.combinations(range(n), size)))
check("equals floor(N / T) for N <= 12", all(v == n // t for (t, n), v in worst.items()))
check("control, the bound 1 fails for N >= 2T", any(v > 1 for v in worst.values()))


print("all checks pass" if ok else "a check failed")
