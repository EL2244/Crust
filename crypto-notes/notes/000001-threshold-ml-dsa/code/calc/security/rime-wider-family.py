"""Rime on a ramp at 17 of 25, on the family of 30,000 holder sets: the width of the hidden sum in whole numbers, larger corrupt sets, and the margin.

Run: python3 rime-wider-family.py   (about two minutes)

1. For each vector x, 1^T Theta^-1 1 >= (1^T x)^2 / x^T Theta x by the Cauchy-Schwarz inequality, and x^T Theta x = |x|^2 / v + |P x|^2 / z.
   Each set of 8 parties passes with x = 1 or with an integer x rounded from a solve. The test itself is on integers. Control: the variances over 1.011.
2. The counts that part 1 reads, found again by sums over subsets on a list that is drawn apart.
3. The least variance that a set of 8 to 11 parties leaves, in floating point, beside the formula for all holder sets.
4. The bound of Theorem 2 with the numbers of the family, at the prices of margins/.
"""
import hashlib
import importlib
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

import numba
import numpy as np

sys.path[:0] = [str(Path(__file__).resolve().parents[1] / d) for d in ("variants", "margins")]
prices, checks = importlib.import_module("_entries"), importlib.import_module("rime_wider_checks")
entry, margins, online, signed = prices.entry, prices.margins, prices.online, prices.signed
HARD, exact, family, walk = checks.HARD, checks.exact, checks.family, checks.walk

N, T, F, M = 25, 17, 8, 30000
ROW, ALL = ((968439, 627030159), (38463, 24903389)), (1186, 23069550)  # variances of a piece and of a noise, in squared steps of 2^-10
sets = family(N, T, M)
pairs = np.array([[i * N + j for i in range(N) for j in range(i + 1, N) if u >> i & 1 and u >> j & 1] for u in sets.tolist()], np.int32)
found = walk(sets, pairs, N, F)  # rows: corrupt set, hidden pieces, sum of squared counts of honest pairs, least count


def held(mask):
    """The hidden pieces by the honest pairs that hold them."""
    x = np.array([(sets[sets & mask == 0] >> j) & 1 for j in range(N) if not mask >> j & 1], np.int64).T
    i, j = np.triu_indices(x.shape[1], 1)
    return x[:, i] * x[:, j]


def width(v, z, h):
    left = [(a, n, s) for a, n, s, _ in found.tolist() if n * n * v * z * h.denominator < h.numerator * (z * n + v * s)]
    bounds = []
    for a, n, s in left:
        p = held(a)
        assert p.shape[0] == n and int((p.sum(0)**2).sum()) == s
        x = np.linalg.solve(np.eye(n) / v + p.astype(float) @ p.T / z, np.ones(n))
        x = [int(round(t)) for t in x / x.max() * 2**40]
        px = [sum(x[u] for u in np.flatnonzero(p[:, g]).tolist()) for g in range(p.shape[1])]
        bounds.append((Fraction(sum(x)**2 * v * z, z * sum(t * t for t in x) + v * sum(t * t for t in px)) / h, a))
    least, a = min(bounds)
    return f"{len(left)}; {sum(b < 1 for b, _ in bounds)}; {float(least):.5f} at parties {[j + 1 for j in range(N) if a >> j & 1]}"


print(f"1. {len(found):,} sets of 8 | sets that x = 1 leaves open; sets under 1 with the solved x; the least bound among them")
for part, (v, z) in enumerate(ROW):
    print(f"  part {part + 1}, the row: {width(v, z, HARD[part])}")
    print(f"  part {part + 1}, control, over 1.011: {width(v * 1000 // 1011, z * 1000 // 1011, HARD[part])}")


@numba.njit
def below(a, n):
    """Sums over subsets, in place."""
    for j in range(n):
        for b in range(0, 1 << n, 2 << j):
            for k in range(b, b + (1 << j)):
                a[k + (1 << j)] += a[k]


@numba.njit
def drop(u, i):
    return (u & ((1 << i) - 1)) | ((u >> (i + 1)) << i)


@numba.njit(parallel=True)
def by_pairs(sets, corrupt):
    squares, least = np.zeros((25, len(corrupt)), np.int64), np.full((25, len(corrupt)), 1 << 30, np.int64)
    for i in numba.prange(25):
        a = np.zeros(1 << 23, np.int16)
        for j in range(i + 1, 25):
            a[:] = 0
            for u in sets:
                if (u >> i) & 1 and (u >> j) & 1:
                    a[drop(drop(u, j), i)] += 1
            below(a, 23)
            for k in range(len(corrupt)):
                c = corrupt[k]
                if (c >> i) & 1 == 0 and (c >> j) & 1 == 0:
                    n = a[((1 << 23) - 1) ^ drop(drop(c, j), i)]
                    squares[i, k] += n * n
                    least[i, k] = min(least[i, k], n)
    return squares.sum(0), least


stream, again = iter(hashlib.shake_256(b"rime-wider/family" + bytes([T, N]) + M.to_bytes(4, "little")).digest(2_000_000)), []
for _ in range(M):
    s = set()
    while len(s) < N - T + 1:
        b = next(stream)
        s |= {b % N} if b < 256 - 256 % N else set()
    again.append(sum(1 << p for p in s))
again, corrupt = np.array(again, np.int64), found[:, 0].copy()
count = np.zeros(1 << N, np.int16)
np.add.at(count, again, 1)
below(count, N)
squares, least = by_pairs(again, corrupt)
print("2. all sets of 8 are listed once; hidden pieces, squares and least counts agree:",
      len(set(corrupt.tolist())) == comb(N, F) and all(c.bit_count() == F for c in corrupt.tolist()),
      bool((count[((1 << N) - 1) ^ corrupt] == found[:, 1]).all()), bool((squares == found[:, 2]).all()), bool((least.min(0) == found[:, 3]).all()))

print("3. corrupt parties | hidden pieces | least variance, in hard keys; with all holder sets | sets at which some honest pair holds no hidden piece")
h = float(HARD[1])
v, z, va, za = (t / h for t in ROW[1] + ALL)
for f in (8, 9, 10, 11):
    w = found if f == F else walk(sets, pairs, N, f)
    low, best = w[:, 1]**2 / (w[:, 1] / v + w[:, 2] / z), None
    for k in np.argsort(low):
        if best is not None and low[k] > best:
            break
        e = exact(sets, N, int(w[k, 0]), v, z)
        best = e if best is None else min(best, e)
    n = N - f
    print(f"  {f} | {w[:, 1].min()} to {w[:, 1].max()} | {best:.3f}; {1 / (1 / (comb(n, 9) * va) + comb(9, 3)**2 / (comb(n, 3) * za)):.3f} | {int((w[:, 3] == 0).sum()):,}")

print("4. model | row | margin in bits: static; under the guess of the corrupt set | log2 of the online error, static")
for model in ("ROM", "QROM"):
    for row in ("all holder sets", "family"):
        d = entry("rime-majority", model, T=T)
        if row == "family":  # K, pass rate and the bounds of its table (variants/rime_wider_tables_certify.out); hidden pieces and honest pairs
            d["setting"].update(att=103, p=0.7819, x181=-61.90, x256=-60.66, f181=-101.12, f256=-100.12)
            d["let"].update({k: x for k, x in (("Hp", "30000 if Ad else 454"), ("grp", "binom(h, 2)")) if k in d["let"]})
        print(f"  {model} | {row} | {signed(margins(d))} | {signed(margins(d, Ad=1))} | {online(d):.1f}")
