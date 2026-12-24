"""The squares of proofs/pingo-fixed.md: the scan that finds three squares, proved by exhaustion, and the price of each way.

Run: python3 shared_fixed_squares.py   (about three minutes)
"""
import random
from math import ceil, comb, log2, sqrt

from numba import njit

import _pingo
from _shared_fixed import *


@njit
def sums(top):
    t = np.zeros(top + 1, np.uint8)
    for u in range(int(sqrt(top / 2)) + 1):
        for v in range(u, int(sqrt(top - u * u)) + 1):
            t[u * u + v * v] = 1
    return t


@njit
def worst(t, lo, hi):
    """(tries, n) for the n = 1 mod 4 in [lo^2, hi^2) that needs most roots from the top, and the count of all n."""
    most, at, count = 0, 0, 0
    for s in range(lo, hi):
        for d in range((1 - s * s) % 4, 2 * s + 1, 4):
            j = 0
            while t[d + j * (2 * s - j)] == 0:
                j += 1
            count += 1
            if j >= most:
                most, at = j + 1, s * s + d
    return most, at, count


print("1. For each n = 1 mod 4 below 2^bits, n - (isqrt(n) - j)^2 is a sum of two squares for some j below the count of tries")
table, lo, most, hard = sums(2**25), 1, (0, 0), {}
for bits in range(20, 35, 2):
    found = worst(table, lo, 2**(bits // 2))
    assert found[2] == 2**(bits - 2) - (lo * lo + 2) // 4
    most, lo = max(most, found[:2]), 2**(bits // 2)
    hard[bits] = most
    print(f"   bits {bits}: {most[0]} tries, at n = {most[1]}")
assert all(hard[b][0] == TRIES[b] for b in (20, 24, 34)) and 2 * 98 * 2**17 < 2**25
radii = [4 * x * (h - x) + 1 for low, h in zip([2**15 + 1] + HIGH, HIGH) for x in range(low - 1, h + 1)]
need = max(next(j for j in range(99) if table[n - (isqrt(n) - j)**2]) for n in radii) + 1
print(f"   the {len(radii)} pairs of shell and radius in (R4): below 2^{log2(max(radii)):.2f}, {need} tries")
assert need == TRIES["radius"] and max(radii) < 2**34

print("2. The scan in a fixed number of steps; control: one try fewer misses the worst value")
rng = random.Random(4)
for bits in (20, 24, 34):
    tests = [1, 5, 9, 2**bits - 3, hard[bits][1]] + [4 * rng.getrandbits(bits - 2) + 1 for _ in range(40)]
    assert all(sum(y * y for y in three(n, bits)) == n for n in tests)
    assert sum(y * y for y in three(hard[bits][1], bits, TRIES[bits] - 1)) != hard[bits][1]
big = [4 * r * (3 * 2**30 - 1 - r) + 1 for r in (0, 2**31, 3 * 2**30 - 1)] + [4 * r * (M - 1 - r) + 1 for r in (3 * 2**30, M - 1)] + [(2**32 - 1)**2]
assert all(sum(y * y for y in four(n)) == n for n in big)
for x in [0, 1, 2**128 - 1, 2**129] + [rng.getrandbits(129) for _ in range(2000)]:
    y1, y2, z = rest(x)
    assert y1 * y1 + y2 * y2 + z == x and y2 * y2 <= 2 * y1 and 0 <= z <= 2 * y2
steps = lambda bits, tries: sum(isqrt(2 * (j + 1) << bits // 2) + 1 for j in range(tries))
each = [steps(20, 32), steps(34, 98), steps(34, need), steps(24, 43), steps(24, 43)]
print(f"   seen; steps for (R1), (R3), (R4), (R5), (R6): {each}, in all {sum(each)}; with roots first, {5 * each[0] + 2 * each[3]} for seven scans and {3 * each[0] + 2 * each[3]} for five")

print("3. Ways to show the seven ranges: entries | bits at T = 5 and 17 | beside the first | largest side of an equation at T = 17, bits")
masked = lambda m, t: _pingo.bits(m, t, t // 2, 43)
reach = lambda m, t=17: log2(2.0**(masked(m, t) - 1) + 17 * comb(t - 1, t // 2) * 2.0**(m + 43) + 2.0**32)
over = reach(0)


def stretched(bits, room):
    """Two roots and a rest on 2^s x, with s so large that the longest rest moves x by less than 2^room."""
    s = next(s for s in range(0, 300, 2) if ceil((s + bits) / 4 + 1.5) + over <= s + room)
    return [ceil((s + bits) / 2), ceil((s + bits) / 4 + 0.5), ceil((s + bits) / 4 + 1.5)]


WAYS = {"three squares by a search for primes, rank of 36 bits": [35] + [m for m in (10, 36, 17, 12, 12, 34, 34) for _ in range(3)],
        "the same at the tight sizes, rank of 32 bits": [31] + [m for m in (9, 31, 15, 11, 11, 33, 33) for _ in range(3)],
        "four squares each": [31] + [m for m in (8, 30, 14, 10, 10, 32, 32) for _ in range(4)],
        "bits, with weights that read the shell (ten levels of folding, one more than the mix; its 64 bytes are not counted)": [31] + [0] * (18 + 32 + 17 + 2 * 21 + 66),
        "roots from the top, then three squares below 2^24": [31, 9, 9, 9, 31, 16, 9, 9, 9, 15, 9, 9, 9] + [11] * 6 + [33, 17, 9, 9, 9] * 2,
        "the same with two roots and a rest for the gap": [31, 9, 9, 9, 31, 16, 9, 9, 9, 15, 9, 9, 9] + [11] * 6 + [63, 63, 32, 33],
        "two roots and a rest in each range": [31] + stretched(18, 13) + stretched(62, 0) + stretched(31, 15) + 2 * stretched(21, 0) + [63, 63, 32, 33],
        "the mix": [31, 9, 9, 9, 31, 16, 16, 16, 15, 15, 15] + [11] * 6 + [63, 63, 32, 33]}
first = None
for name, sizes in WAYS.items():
    total = [sum(masked(m, t) for m in sizes) for t in (5, 17)]
    first = first or total
    print(f"   {name}: {len(sizes) - 1} | {total[0]}, {total[1]} | {(total[0] - first[0]) / 8:+.1f}, {(total[1] - first[1]) / 8:+.1f} bytes | {1 + 2 * reach(max(sizes)):.0f}")
one = [31, 9, 9, 9, 31, 16, 16, 16, 15, 15, 15] + [11] * 6 + [63, 63, 64]
for t, b in ((5, 0.0427), (7, 0.0460), (9, 0.0475), (13, 0.0495)):  # the least B of the rows
    theta = 2.0**63 * (1 + (0.0226 * b + 1e-5) / float(LAM))
    print(f"   one root and a rest for (R9), T = {t}: {(sum(masked(m, t) for m in one) - sum(masked(m, t) for m in WAYS['the mix'])) / 8:+.1f} bytes; the gap passes its bound by "
          f"{2.0**reach(64, t) / 2 / theta / 2**63 * float(LAM):.1e} nat, and the margin has {0.00008 * b:.1e} left")
