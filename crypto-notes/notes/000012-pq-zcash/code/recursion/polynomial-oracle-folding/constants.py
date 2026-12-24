#!/usr/bin/env python3
"""The computed figures of the introduction and Sections A to D, and an exact check of ideal_basis.txt."""
from math import e, erfc, exp, log2, pi, sin, sqrt
from pathlib import Path

P = 2**254 + 45560315531419706090280762371685220353
D, N = 134, 2**17                                  # bits per test polynomial; cells per column
BYTE = sum(x * x for x in range(-128, 128)) / 256  # mean square of a uniform centered byte


def determinant(rows):
    """Absolute value of an integer determinant, by Bareiss elimination."""
    m, last = [row[:] for row in rows], 1
    while m:
        top = m.pop(next(i for i, row in enumerate(m) if row[0]))
        m = [[(top[0] * a - row[0] * b) // last for a, b in zip(row[1:], top[1:])] for row in m]
        last = top[0]
    return abs(last)


def overflows(variance):
    """Expected number of cells outside the range of two bytes, in the Gaussian approximation."""
    return N * sum(erfc(edge / sqrt(2 * variance)) / 2 for edge in (32639.5, 32896.5))


# The ideal of polynomials that vanish at a root of X^64 + 1 has index p. So 64 vectors
# that lie in it and have determinant p are a basis.
text = Path(__file__).with_name('ideal_basis.txt').read_text()
basis = [[int(x) for x in line.split()] for line in text.splitlines()]
w = pow(5, (P - 1) // 128, P)
assert P % 128 == 1 and pow(w, 64, P) == P - 1
assert len(basis) == 64 and all(len(row) == 64 for row in basis)
assert all(sum(x * pow(w, u, P) for u, x in enumerate(row)) % P == 0 for row in basis)
assert determinant(basis) == P
print('ideal_basis.txt is a basis of a prime ideal above p; its shortest row has norm %.1f'
      % min(sqrt(sum(x * x for x in row)) for row in basis))

norm_a, norm_b = 16 / sin(pi / 64) + 16 / sin(pi / 32), 4 / sin(pi / 128)
var_a = 16 * sum(sum(x * x for x in range(1, t + 1)) / t for t in (8, 16))
mu = 129 / 5**64
print('Lemma 2(a): 2T = %.2f, field norm at most 2^%.2f, variances sum to %d, beta grows %.1f times'
      % (norm_a, 16 * log2(20480), var_a, 490 / 163 * sqrt(var_a / 128)))
for k in 12, 22:
    print('  %d uniform byte columns: %.0f cells overflow' % (k, overflows(k * var_a * BYTE)))
print('Lemma 2(b): 2T = %.2f, mu = 2^%.2f' % (norm_b, log2(mu)))

counts = [1]
for stride in 1, 2, 6:
    product = [0] * (len(counts) + stride * (D - 1))
    for i, c in enumerate(counts):
        for j in range(D):
            product[i + stride * j] += c
    counts = product
print('Lemma 4(b): a coefficient of psi is at most', max(counts))
for strides in (1,), (1, 1, 1), (1, D, D * D), (1, 2, 6):
    length, slack = 1, 0
    for stride in strides:
        slack += -(-length // (2 * stride))
        length += stride * (D - 1)
    print('  strides %s: %d outputs, slack 2^%d' % (strides, length, slack))

field = (2**13 + 6 * 11 + 4 * 64 * 64 + 9 * D + 1000) / P
print('Theorem 6 at k = 64, m = 2^13, E = 1000: middle terms 2^%.2f' % log2(3 / 2**D + 64 * mu + field))

runs = (3 + 1) * (11 + 1)  # the merge of two sets: rho = 3, k = 11
print('  last term in strict time, %d runs of unit time: 2^%.2f at block size 772; switched, 2^%.2f at 457'
      % (runs, 1 + (log2(runs) - 0.292 * 772) / 2, log2(3 * 2) + (log2(1.5 * runs) - 0.292 * 457) / 2))

print('Lemma 7, 45 uniform byte columns with each row at its mean square: second term %.4f'
      % (2 * N * exp(-32639**2 / (4 * 45 * 64 * BYTE))))
for k in 22, 29, 36:
    print('  %d columns of bytes of size 128: %.1f cells overflow' % (k, overflows(k * 128 * 128**2)))
print('  b_z = 2^21.15 is the root mean square norm of a fold of %.1f uniform byte columns'
      % (2**42.3 / (128 * N * BYTE)))
for k in 10, 17, 18:  # beside one range-checked column: 1198 * 22 digits of size at most 2
    print('  %d columns of bytes of size 128 at b_z = 2^21.15: the two terms total %.3f'
          % (k, 128 * (k * N * 128**2 + 4 * 1198 * 22) / 2**42.3
             + 2 * N * exp(-32639**2 / (4 * 64 * (k * 128**2 + 4)))))
for digits in 22, 23:
    limit = (4**digits - 1) / 3 / (2993 * 2 * sqrt(N))
    print('  two children, L = %d: b_z may be 1.4 times that norm for up to %d columns'
          % (digits, (limit / 1.4)**2 / (128 * N * BYTE)))


def block_size(rank, log_norm):
    """Section H's formula. Switching modulus leaves the rank times the logarithm of the modulus unchanged."""
    def log_delta(b):
        return log2((pi * b)**(1 / b) * b / (2 * pi * e)) / (2 * b - 2)
    return next(b for b in range(50, 5000) if 4 * rank * 64 * log2(P) * log_delta(b) <= log_norm**2)


for rank, log_norm in (4, 30.5), (5, 34):
    switched = log_norm + log2(1.5 * sqrt(2 * 6 * rank * 64))  # at a modulus near the sixth root of p
    print('Rank %d, norm 2^%.1f: block size %d; switched to rank %d, norm 2^%.1f: %d'
          % (rank, log_norm, block_size(rank, log_norm), 6 * rank, switched, block_size(rank, switched)))
