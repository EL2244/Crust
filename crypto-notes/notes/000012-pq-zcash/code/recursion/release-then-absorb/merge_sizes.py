#!/usr/bin/env python3
"""Norms and sizes of the merge of Theorem 16, plain and with the chained digits of Lemma 19, in Appendix B.
Vectors are priced at the entropy of a Gaussian of their typical size. The output is in merge_sizes.out."""

from math import ceil, e, exp, lgamma, log2, pi, sqrt

d, w, x, a, log_P = 256, 27, 2.5, 3.17, 130
log_B = log_P + d * x / (2 * a * a) * log2(e)
gamma = sqrt(2 / pi * exp(2 / d * lgamma(2 + d / 2)))  # Blichfeldt
log_radius = log2(1.3 * gamma * 2 * sqrt(2 * w) * a) + 4 * log_B / d  # over beta
s = sqrt(d) / 2 * 2 ** (log_B / d)
print('log2 B %.1f, width %.2f, gamma %.2f, log2(norm / beta) %.2f' % (log_B, s, gamma, log_radius))


def kB(count, deviation):
    return count * log2(deviation * sqrt(2 * pi * e)) / 8000


def show(name, log_N, cap, digits, witness, commitments, width):
    """digits: deviations of the columns' coefficients; witness: that of a folded witness."""
    N = 2**log_N
    log_rho = log_radius + log2(cap * sqrt(N))
    rank = ceil(60.8 * log_rho**2 / (d * 40))  # block size 638, 40-bit modulus
    side = sqrt(N * d)  # coefficients in a row or column of a square matrix over R
    values = sum(kB(side, t * width / sqrt(2 * pi) * sqrt(side)) for t in digits)
    one = rank * d * 40 / 8000
    print(
        '%s, N = 2^%d, width %.1f: log2 norm %.1f, rank %d, commitment %.1f kB, merge %.0f kB, witness %.0f kB'
        % (name, log_N, width, log_rho, rank, one, commitments * one + values, kB(N, witness))
    )


# Two children, two digits in base 13. A fold returns the variance v = 2 w (14 + v / 169).
v = 2 * w * 14 / (1 - 2 * w / 169)
assert 2 * w * (36 + (74 / 13) ** 2) < 0.799 * 68**2
print('two digits: typical coefficient %.1f' % sqrt(v))
for log_N, width in (16, s), (16, 16.2), (18, 16.2), (20, 16.2), (27, 16.2):
    show('two digits', log_N, 68, 2 * [sqrt(14), sqrt(v) / 13], sqrt(v), 2, width)

# Three chained digits in base 11. The last is uniform modulo 121.
last = (121**2 - 1) / 12
v = w * last * (1 + 1 / 121 + 1 / 121**2) / (1 - w * (2 / 121 + 1 / 121**2))
middle = (v + last) / 121
worst = 60**2 + (679 / 11) ** 2 + ((619 + 679 / 11) / 11) ** 2
assert w * worst < 0.8 * 619**2
print('chained digits: typical coefficient %.1f' % sqrt(v))
show('chained digits', 16, 619, [sqrt(last), sqrt(middle), sqrt((v + middle) / 121)], sqrt(v), 1, 16.2)
