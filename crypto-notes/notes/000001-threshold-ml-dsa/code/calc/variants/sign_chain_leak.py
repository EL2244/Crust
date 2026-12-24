#!/usr/bin/env python3
# What tested signs of the nonce show under the one scalar test, to first order,
# and its consequence for tested bits. Constants are those of specs/moulin-signing.md.
# Run: python3 sign_chain_leak.py   (standard library, a few seconds)
import re
from itertools import combinations, product
from math import ceil, exp, expm1, log, log2, sqrt
from pathlib import Path

Q = 8380417
P = 240 * Q * 2**13 + 1
VAR, BLOCK, STEP, CELL = 472433829120, 11264, 2**31, 2**37
UNIT = 6 * VAR
WT = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
WT2 = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
SETS = {"small": ((5, 20), (1341888974713, 10705314658420)), "large": ((6, 24), (1608560234020, 10207528307714))}
CS = 49 * 20 / 3                    # variance of a coefficient of c s
SMOOTH = 1 + 1 / 160                # the response is seen under noise of variance sigma^2 / 160
# From moulin/engines.out: bits of the 22 chains of a coordinate, MB of all parts but the nonce, bits carried over from the gates.
# Each step is priced at the mean of these chains.
ENGINES = (Path(__file__).parent.parent / "moulin" / "engines.out").read_text().replace(",", "")
CHAIN, CELLS, CARRIED = map(float, re.search(r"sign chains: (\d+) bits .* cells ([\d.]+) \(\d+ AND gates (\d+) bits", ENGINES).groups())
REST = CELLS + float(re.search(r"shared parts a partner: .* = ([\d.]+)", ENGINES).group(1))


def cross(i, j, ones=0, zeros=0):
    """The mean product of the weights of signs i and j in an entry, given some of its seven bits."""
    free = 7 - ones - zeros
    m1 = ones + free / 2
    m2 = m1 * m1 + free / 4
    return (WT[i] * WT[j] + (WT[i] * WT2[j] + WT[j] * WT2[i]) * m1 + WT2[i] * WT2[j] * m2) / 4


variance = lambda **known: sum(cross(i, i, **known) for i in range(14))


def best_mean(tests):
    """The largest mean that this many tested signs and bits give, spread over entries at will."""
    one = [0.0] * (tests + 1)
    for t in range(1, tests + 1):
        for bits in range(min(7, t - 1) + 1):
            for ones in range(bits + 1):
                w = sorted((abs(a + b * (ones + (7 - bits) / 2)) / 2 for a, b in zip(WT, WT2)), reverse=True)
                one[t] = max(one[t], sum(w[:t - bits]))
    best = [0.0]
    for t in range(1, tests + 1):
        best.append(max(one[s] + best[t - s] for s in range(1, t + 1)))
    return best[tests]


def rates(window, points=4001):
    """The means of p_0(v) and of p_0(v) / (1 - p_0(v)) over a uniform v."""
    lo, hi = window
    x = exp(-STEP / UNIT)
    const = (1 - x) / (1 - x**6144) * (expm1(STEP / UNIT) / (STEP * expm1(1 / UNIT))) ** 4 / STEP * UNIT
    a = b = 0.0
    for i in range(points):
        v, p = (2 * i + 1) * P // (2 * points), 0.0
        for j in range(120):
            top, bottom = (v - CELL * j) % P, (v - min(CELL * (j + 1), P) + 1) % P
            if lo <= bottom <= top < hi:
                p += const * (exp(-bottom / UNIT) - exp(-(top + 1) / UNIT))
        a, b = a + p / points, b + p / (1 - p) / points
    return a, b


heavy = best_mean(1)
bit = abs(variance(zeros=1) - variance())
pair = max([2 * heavy**2] + [2 * abs(cross(i, j)) for i, j in combinations(range(14), 2)])
print(f"variance of a coordinate {BLOCK * variance():.0f} against {VAR}; with one weight moved by 2 it would be {BLOCK * (variance() + (WT[0] + 1) + 3.5 * WT2[0]):.0f}")
print(f"mean from the heaviest sign of an entry {heavy}; from three tests {best_mean(3)}, {best_mean(3) / sqrt(VAR):.4f} of a deviation;"
      f" from the three heaviest signs of one entry {sum(sorted((abs(a + 3.5 * b) / 2 for a, b in zip(WT, WT2)))[-3:])}")
print(f"change of a coordinate's variance: one bit of an entry {bit:.3e}, the best pair of signs {pair:.3e}")
for name, (g, window) in SETS.items():
    p0, odds = rates(window)
    nu2 = 4 * g[1] ** 2 * CS
    norm2 = 1280 * 4 * g[0] ** 2 * CS + 1536 * nu2
    accept = lambda last, mean: last * odds / 2 * mean**2 * nu2 / VAR**2      # nats in the accept bit
    shown = lambda square: 4 * p0 * square * norm2 / (2 * VAR**3 * SMOOTH)    # nats in the responses of a block
    print(f"{name} set: the test accepts {p0:.3f}")
    trades = sorted(((accept(a, best_mean(b)) / (2 ** (a + b) - 1), a, b) for a in range(1, 6) for b in range(1, 9)), reverse=True)
    print("   per failed batch, by last signs and tests in entries:", ", ".join(f"({a}, {b}) 2^{log2(x):.2f}" for x, a, b in trades[:4]))
    four = accept(1, best_mean(3))
    more = shown(3 * (2 * heavy**2) ** 2)
    print(f"   four signs: 2^{log2(four):.2f} nats per passed batch, 2^{log2(four / 15):.2f} per failed batch; the responses add {more / four:.0%}")
    print(f"   failed batches for all of s2: 2^{log2(1536 * log(9) * 15 / four):.1f}; order 512 over 2^23 failed batches: {512 * 2**23 * (four + more) / 15:.3f} nat")
    need = {}
    for label, k, nats in (("four signs", 4, four + more), ("a last sign and a sign of an entry", 2, accept(1, heavy)),
                           ("two signs of entries", 2, shown(pair**2)), ("one bit of an entry", 1, shown(bit**2))):
        need[label] = 65 + log2(nats)
        print(f"   {label}: 2^{log2(nats):.2f} nats per pass; 2^-9 nats over 2^56 batches needs m = {ceil(need[label] / k)}")
    mb = ceil(need["one bit of an entry"])
    ms = ceil(need["two signs of entries"] / 2)
    ml = ceil(need["a last sign and a sign of an entry"]) - ms
    cost = lambda steps: (steps * CHAIN / 22 * 2816 / 8e6 + REST + CARRIED * (65 - 30) * CHAIN / 22 / 8e6) * 1.726
    if name == "small":
        print(f"   MB per partner and signature, with 65 steps for the bits of noise and mask: m = {mb} throughout {cost(22 * mb):.0f};"
              f" {mb} for bits, {ms} for signs of entries, {ml} for last signs {cost(7 * mb + 14 * ms + ml):.0f}")


def toy(mean, delta, known, n=8):
    """Normal entries mixed by a Sylvester matrix, entry 0 with this mean and variance 1 + delta, summed over all last signs.
    Gives the log of the accept ratio and the mean of the response along the shift."""
    nu = [0.05 * (i + 1) for i in range(n)]
    total = along = 0.0
    for f in product((1, -1), repeat=n):
        if known and f[-1] < 0:
            continue
        dot = sum(a * b for a, b in zip(f, nu))
        w = exp(-mean * dot / n + delta * dot * dot / (2 * n * n))
        total += w
        along += w * (mean * dot - delta * dot * dot / n)
    norm2 = sum(x * x for x in nu)
    return log(total / 2 ** (n - known)), along / total, -mean * nu[-1] / n, -delta * norm2 / n


print("toy with eight coordinates, exact against first order:")
r = toy(0.1, -0.01, 1)
print(f"   a known sign of an entry and a known last sign: log accept ratio {r[0]:.6f} against {r[2]:.6f}")
r = toy(0.1, -0.01, 0)
print(f"   control, the last sign unknown: log accept ratio {r[0]:.6f}, mean response along the shift {abs(r[1]):.6f}")
r = toy(0, 0.1, 0)
print(f"   a variance moved by a tenth: mean response along the shift {r[1]:.6f} against {r[3]:.6f}")
