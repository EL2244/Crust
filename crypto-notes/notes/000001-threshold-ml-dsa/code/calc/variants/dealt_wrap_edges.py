"""The dealt wrap (proofs/dealt-wrap.md): the window of test (b) and the margins of test (c) of Lemma 1 near each edge, and the count of near coefficients.

Run: python3 dealt_wrap_edges.py

Part 1 takes one coefficient of the low part near each edge of each cell, with every mask and digit, four dropped parts of V
and three shifts. Whatever passes test (b) must be a pass of FIPS 204 with the same high bits, and each hint must be counted by
test (c). The controls widen the window by one, and count hints with one unit less. Part 2 checks that the envelopes of the
proof on exact tests bound the near pieces at every frequency (control: pieces ten times as long), and gives the tails.
"""
from fractions import Fraction
from math import comb, log2

import numpy as np

Q, G1, G2, BETA, M, V0 = 8380417, 2**19, 261888, 196, 1047997, 261880
Y0 = G1 - 288


def decompose(r):
    r = r % Q
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * G2)), np.where(top, r0 - 1, r0)


def edges(lo, hi, up, down):
    bad = missed = passed = 0
    near = np.concatenate([np.arange(-225, -184), np.arange(-184, 185, 23), np.arange(185, 226)])
    edge = np.concatenate([2 * G2 * a + G2 + near for a in range(16)])
    cut = np.concatenate([2 * G2 * a + s * (G2 - 5000) + np.arange(-22, 23) for a in range(16) for s in (1, -1)])
    r, m, u, drop = np.meshgrid(np.concatenate([edge, cut]), np.arange(-9, 9), np.arange(16), np.array([0, 1, 14, 15]), indexing="ij")
    for d in (-196, 0, 196):
        w = (r + d) % Q
        x = (16 * (w + m + V0) + u) % Q
        w1 = (u - x) % 16
        v = (((x - 16 * d - drop) % Q + w1) >> 4) - V0
        ok = (v >= lo) & (v <= hi)
        h1, r0 = decompose(w - d)
        passed += ok.sum()
        bad += (ok & ((decompose(w)[0] != w1) | (h1 != w1) | (np.abs(r0) >= G2 - BETA))).sum()
        for e in (5000, -5000):
            missed += (ok & (decompose(w - d + e)[0] != h1) & ~((v + up + e > G2) | (v - down + e <= -G2))).sum()
    return int(passed), int(bad), int(missed)


print("passing cases, of them outside the stock tests, hints not counted:", *edges(-261683, 261681, 10, 8))
print("controls: window wider above", edges(-261683, 261682, 10, 8)[1], "; wider below", edges(-261684, 261681, 10, 8)[1],
      "; hints counted with 9", edges(-261683, 261681, 9, 8)[2], "; with 7", edges(-261683, 261681, 10, 7)[2])
print(f"response in [{BETA - Y0 - 287}, {M - BETA - 1 - Y0 + 288}], bound {G1 - BETA - 1}; nonce in [{-Y0 - 287}, {M - 1 - Y0 + 288}]")
a0 = ((2 * (G1 - BETA) - 1) / (2 * G1)) ** 1280 * (16 * (2 * (G2 - BETA) - 1) / Q) ** 1536
nu = (2**20 / M) ** 1280
print(f"factor {nu:.4f}; the coin's bias at L = 2 and 3: {nu / (1 + (1 - a0)):.3f}, {nu / (1 + (1 - a0) + (1 - a0) ** 2):.3f}")

NU = np.arange(1, Q // 2 + 1, dtype=np.float64)
modulus = lambda n: np.minimum(n, abs(np.sin(np.pi * (n * NU % Q) / Q) / np.sin(np.pi * NU / Q)))
LOW, HIGH = 6288, 8373841
cells = set()
for a in range(16):
    x = 16 * np.arange(-(-a * Q // 16), -(-(a + 1) * Q // 16)) - a * Q
    cells.add((len(x), int((x < LOW).sum()), int((x >= HIGH).sum())))
print("cells with their near pieces:", sorted(cells))


def fits(scale):
    psi_y = np.where(NU <= 2, 1 - NU**2 / 42, np.where(NU <= 14, 17 / 20, 12 / NU))
    psi_w = np.where(NU <= 10, 1 - 3 * NU**2 / 2000, np.where(NU <= 16384, 10.19 / NU + 0.00076, 33 / NU))
    cases = [(M, 392, 392, psi_y)] + [(n, a, b, psi_w) for n, a, b in cells]
    return all(np.all(modulus(n - scale * (a + b)) + modulus(scale * a) + modulus(scale * b) <= n * psi) for n, a, b, psi in cases)


def more_than(j):
    law = lambda n, p: [comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(j + 1)]
    a, b = law(1280, Fraction(784, M)), law(1536, Fraction(Q - HIGH + LOW, Q))
    return 1 - sum(a[i] * b[k] for i in range(j + 1) for k in range(j + 1 - i))


print("the envelopes bound the near pieces:", "yes" if fits(1) else "no", "; control:", "seen" if not fits(10) else "not seen")
print(f"near coefficients in the mean: {1280 * 784 / M + 1536 * (Q - HIGH + LOW) / Q:.2f}")
for j, eta in ((21, -36.4), (24, -45.0), (28, -57.3), (32, -70.4)):
    ideal = float(more_than(j))
    need = log2(2 * (2**eta - ideal))
    print(f"J = {j}: 2^{log2(ideal):.2f} for a uniform w; passing 2^{eta} needs epsilon above 2^{need:.1f}, of chance under 2^{-395 - need:.0f}")
