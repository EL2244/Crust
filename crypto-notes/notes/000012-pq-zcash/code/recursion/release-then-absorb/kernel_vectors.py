#!/usr/bin/env python3
"""Constants of Lemma 45(b) and (d), in Appendix B, in double precision. The output is in kernel_vectors.out."""

from math import comb, exp, gamma, log, log2, pi, sqrt

d, L = 64, 170


def hermite(m):
    """A bound on the m-th power of Hermite's constant: exact up to dimension 8, and Blichfeldt's above."""
    return (1, 1, 4 / 3, 2, 4, 8, 64 / 3, 64, 256)[m] if m <= 8 else (2 / pi) ** m * gamma(2 + m / 2) ** 2


# (b) Scale the shortest multiple to norm 1. Each principal minor of size m of the Gram matrix is then at least
# 1 / hermite(m), so for every t > 0 the mean of log(1 + t v_k^2) over the embeddings is at least least_mean(t).
def least_mean(t):
    return log(sum(comb(d, m) * t**m / hermite(m) for m in range(d + 1))) / d


# Pairs (t, weight), found by linear programming and rounded. Any positive pairs give a valid bound.
TERMS = (0.01, 7.612), (0.25, 0.678), (2.0, 0.324), (200.0, 0.079)


def f(v):
    return sum(w * log(1 + t * v * v) for t, w in TERMS)


# f(v) <= v + gap for all v >= 0: f increases, and its slope is below 1 once v exceeds twice the sum of the weights.
step, end = 1e-4, 2 * sum(w for _, w in TERMS)
gap = max(f((i + 1) * step) - i * step for i in range(int(end / step) + 1))
mean = sum(w * least_mean(t) for t, w in TERMS) - gap  # a lower bound on the mean of the v_k
assert 1.911 * mean > 1
print('(b) shortest multiple over the mean length: at most %.4f, within 1.911' % (1 / mean))
for cap in 256, L:
    print('    L = %d: 8 sqrt(L) 1.911 = %.1f' % (cap, 8 * sqrt(cap) * 1.911))

# (d) Of N points, either n are collinear, or a random triple is off a line with probability at least off_line.
N, n = 128, 31
off_line = (1 - 1 / N) * (1 - (n - 1) / N)
kappa2 = 2 * n / (n - 1) * n ** (1 / (n - 1)) * exp(-1 / 2)
assert max(sqrt(6 / off_line), 2 * kappa2) < 2.812
print(
    '(d) geometric mean over sqrt(L) B: from a triple %.5f, from two ruled openings %.5f'
    % (sqrt(6 / off_line), 2 * kappa2)
)
print('    close pair: kappa %.4f, log2 of the field norm at most %.1f' % (sqrt(kappa2), d / 2 * log2(kappa2 * L)))
