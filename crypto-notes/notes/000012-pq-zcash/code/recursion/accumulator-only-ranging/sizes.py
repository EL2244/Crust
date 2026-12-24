#!/usr/bin/env python3
"""Norm bounds, block sizes, security bounds and constants for Sections E to G. Output in sizes.out."""
import cmath, os, random, sys
from math import ceil, comb, log, log2, pi, sin, sqrt
from statistics import median

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import sis_block_l2

print('Section E: least probability in H4\' for the challenges of Section D.1')
for h in 4, 8:
    # Modulo 2 a challenge is a uniform word of weight 30. Count its classes modulo (1 + X)^(h + 2).
    size = 1 << h + 2
    count = [[0] * size for _ in range(31)]
    count[0][0] = 1
    for i in range(64):
        x = sum((comb(i, t) & 1) << t for t in range(h + 2))
        for w in range(30, 0, -1):
            count[w] = [a + count[w - 1][r ^ x] for r, a in enumerate(count[w])]
    mu = min(count[30][r] for r in range(size) if r & 3 == 2) / comb(64, 30)
    L = 40 * 64 // h
    print(f'  h={h}: mu=2^{log2(mu):.3f}; at l=40, {3 * L + 64 // h * 7 + 2} folds, {(2 * L + 1) / mu:.0f} queries')
# At h = 32, the class modulo (1 + X)^32 = 1 + X^32 is a pattern of even weight w, with odd and even positions as it has
# order 1. It comes from 2^w C(32 - w, (30 - w) / 2) words, which the two further conditions split evenly in four.
mu = min(2**w * comb(32 - w, (30 - w) // 2) // 4 for w in range(2, 31, 2)) / comb(64, 30)
print(f'  h=32: mu=2^{log2(mu):.3f}; at l=40, {3 * 80 + 2 * 7 + 2} folds, 2^{log2((2 * 80 + 1) / mu):.2f} queries')

print('Section F: Theorem 4 with theta^2 = 1.15^2 - 1')
theta2 = 1.15 ** 2 - 1
for name, rank, d, N, q, sigma in ('fold', 8, 162, 2048, 2 ** 36, 80), ('seal', 23, 64, 4096, 2 ** 40, 96):
    alpha2 = (rank + 1) * d * q * q / (4 * sigma ** 2)
    print(f'  {name}: height {ceil(log2(4 * alpha2 / (theta2 * N)))} if e <= {sqrt(theta2 * N / (8 * (rank + 1))):.2f}')
print('Section F: Theorem 5(c)')
for d in 64, 128, 256, 512:
    w = max((128 + log2(2 * d) - 2 * d * log2(sum(2 ** (-lam * j * j) for j in range(-8, 9)))) / lam
            for lam in (i / 100 for i in range(100, 1000)))
    print(f'  d={d}: weight {w:.3f}, {log2(w) / 2:.3f} bits per level')

print('Section G: core-SVP block sizes')
T, cells, digits = 56, 64 * 4096, 23 * 64 * 10
B, B1 = 1.15 * 96 * sqrt(82 * 56 * cells), 1.15 * 4.61 * sqrt(82 * 56 * digits)
print(f"  B=2^{log2(B):.2f}, B'=2^{log2(B1):.2f}")
W = sin(140 * pi / 486) / sin(pi / 486)
beta = lambda w: log2(2 * w * 1023 * sqrt(3 * 81 * 2048))
print(f'  Lemma 6: W={W:.2f}, hexagonal norm 2^{beta(W):.2f}, or 2^{beta(64):.2f} for light openings')
# A pair of cells has covolume sqrt(3)/2 in the hexagonal norm, so beta counts as (4/3)^(1/4) beta in the Euclidean one.
for name, rows, width, q, norm in (('fold, A', 8 * 162, 2048 * 162, 2 ** 36 - 347, 2 ** 27.4 * (4 / 3) ** 0.25),
                                   ('fold, name stage 1', 162, 16 * 18 * 162, 2 ** 36 - 347, 3 * sqrt(16 * 18 * 162)),
                                   ('fold, name stage 2', 67, 36 * 162, 2 ** 36 - 347, sqrt(36 * 162)),
                                   ('seal, A', 23 * 64, cells, 2 ** 40, 8 * T * B),
                                   ("seal, A'", 18 * 64, digits, 2 ** 32, 8 * T * B1),
                                   ('seal, name stage 1', 4 * 64, 18 * 64 * 8, 2 ** 27, 15 * sqrt(18 * 64 * 8)),
                                   ('seal, name stage 2', 2 * 64, 4 * 64 * 27, 2 ** 20, sqrt(4 * 64 * 27)),
                                   ('seal, name stage 3', 2 * 64, 2 * 64 * 20, 2 ** 16, sqrt(2 * 64 * 20))):
    print(f'  {name}: norm 2^{log2(norm):.2f}, {rows * log2(q) / 1000:.1f} kbit, block {sis_block_l2(rows, width, q, norm)}')

print('Section G: the filter at its median, over 2,000 samples')
random.seed(1)
powers = [[cmath.exp(1j * pi * (2 * e + 1) * i / 64) for i in range(64)] for e in range(32)]


def spectrum():
    c = [(i, random.choice((-1, 1)) * (1 + (j < 13))) for j, i in enumerate(random.sample(range(64), 43))]
    return [abs(sum(a * row[i] for i, a in c)) ** 2 for row in powers]


pool = [spectrum() for _ in range(8000)]
for k in 3, 4, 8, 57:
    eta2 = median(max(map(sum, zip(*random.sample(pool, k)))) for _ in range(2000))
    B0, B10 = sqrt(eta2 * k * cells) * 166, sqrt(eta2 * k * digits) * 8
    kbit = lambda *norms: ' and '.join(f'{60.8 * log2(x) ** 2 / 1000:.1f}' for x in norms)
    print(f"  k={k}: eta^2/82k={eta2 / (82 * k):.2f}, B0/B={B0 / B:.2f}, B0'/B'={B10 / B1:.2f};"
          f' kbit with B=B0: {kbit(8 * T * B0, 8 * T * B10)}; for Corollary 10: {kbit(B + B0, B1 + B10)}')

print('Section G: log2 Q at which a term of Theorem 2 reaches 1, with time Q per run')
k1 = 57 / 2 ** 8
runs = 2 + 3 * k1
bits = lambda time: log2(time / runs) / 2          # the reduction takes time runs * Q^2
print(f'  {runs:.2f} Q runs')
print(f'  five lattice problems: {bits(2 ** 186 / 5):.1f} as strict time, {bits(2 ** 186 / 20):.1f} truncated')
for lam in 256, 384:
    # Strict time x finds a collision with probability x^2 / 2^(lam+1). Truncation adds t/x, minimized over x.
    print(f'  {lam}-bit hash: {bits(2 ** ((lam + 1) / 2)):.1f} as strict time, {bits(2 ** (lam / 2) / 1.5 ** 1.5):.1f} truncated')
for s in 500, 3 * 2**16:
    print(f'  Theorem 2(b), 256 bits, {s} digests per seal: {(256 - log2((5 + k1) * s + 0.5)) / 2:.1f}')

print("Section G: Hoeffding's bound on an overflow among the 17-bit cells of z")
overflow = lambda k: log2(2 * cells) - 2**32 / (2 * 82 * k * 166**2) / log(2)
print(f'  9 columns: 2^{overflow(9):.1f}; 8 columns, after a filter that passes half: 2^{overflow(8) + 1:.1f}')
