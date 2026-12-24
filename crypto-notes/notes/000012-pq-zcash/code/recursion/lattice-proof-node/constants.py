#!/usr/bin/env python3
"""Block sizes of Parts 1, 3 and 4, and error terms and norm bounds of Parts 1 to 3."""

import os, sys
from math import log, log2, sqrt, pi, sin

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import delta

p = 2**254 + 45560315531419706090280762371685220353
N, n, mu = 2**17, 2**11, 129 / 5**64


def block(rows, lq, lbeta):
    """Least block size b with log^2 beta >= 4 rows log q log delta(b)."""
    b = 50
    while lbeta**2 < 4 * rows * lq * log2(delta(b)):
        b += 1
    return b


print('Core-SVP block sizes (ML-DSA-65 has 638, ML-DSA-87 has 909)')
for name, beta in (
    ('Part 1', 652 * sqrt(3.11e12)),
    ('Part 3', 652 * sqrt(2**42 - 1)),
    ('Part 4', 660 * sqrt(2**42 - 1 + 13 * 2**37)),
):
    print('  A, %s: log2 beta %.3f: %d' % (name, log2(beta), block(256, log2(p), log2(beta))))
for name, lb in (('Part 1', 8.5), ('Part 3', 8)):
    print('  digest, %s: log2 norm %.1f: %d' % (name, lb, block(32, log2(p), lb)))
lb = log2(660 * sqrt(2**42 - 1 + 13 * 2**37) * sqrt(1 + 16 / 15 * 1280 / 12))
print('  A after Lemma M+ (module rank 20, 50-bit modulus): log2 norm %.2f: %d' % (lb, block(1280, 50, lb)))
lb = log2(1001986232870)  # Dao et al., Table 14, module rank 10 over X^128 + 1
print('  the same shape at log2 norm %.2f: %d' % (lb, block(1280, 50, lb)))

print('Part 1')
print('  operator norm of a difference %.2f; log2 mu %.2f' % (4 / sin(pi / 128), log2(mu)))
deg = 150 + 33 + 2063 + 90 + 32770 + 6143 + 2047 + 894 + 16383 + 2 * 8191
print(
    '  Theorem C: degrees %d, log2 error %.2f, with 256 nonces %.2f'
    % (deg, log2(2**-135 + 29 * mu + deg / p), log2(2**-135 + 256 * (29 * mu + 150 / p) + deg / p))
)
print('  Lemma I0: log2 of the honest bound %.2f' % log2(16 * sqrt(2 * N) * sqrt(2 * 3.11e12)))
print('  25 Q^2 / p reaches 1 at log2 Q = %.1f' % (log2(p / 25) / 2))

print('Part 2')
l, s = 11, 5.86
print('  Lemma 3: log2 of the mean %.1f' % log2(2 * l * l / p + l * (2 / s) ** 2 ** (l - 2)))

print('Part 3')
deg = 99 + 63 + 33 + 12 + 6 + 2047 + 90 + 3 + 32767 + 8191 + 2047 + 894 + 16384 + 2 * 8191
print(
    "  Theorem C': degrees %d, log2 error %.3f, with 256 tries %.3f"
    % (deg, log2(2**-135 + 31 * mu + deg / p), log2(2**-135 + deg / p + 256 * (31 * mu + 162 / p)))
)
psi = lambda u: (-log(1 - u) - u) / (2 * u * u)
tr = 64 * sum(t + 2 for t in (6.4, 5.95, 1.3)) + 0.14
Fr = sum(sqrt(64 * (f + 2.08)) for f in (6.2, 6.0, 1.65)) + 0.1
l, a, x, unit = 4.57, 0.0748, 131 * log(2), 5461 * N
sq = 2 * tr + 2 * (x + 4 * a * a * Fr**2 * psi(2 * a * l)) / a
print('  Lemma S: tr %.1f, Fr %.2f, bound on the norm %.0f against %d' % (tr, Fr, sqrt(sq * unit) + 6 * sqrt(N), 2**21))
for t, T, w in ((32, 64, 5.88), (14, 0, 8)):
    tail = t / 2 - pi * 120**2 / (2 * w * w) / log(2)  # mass beyond norm 120 in dimension t
    row = log2(w**-t + 2**tail)
    print(
        '  Lemma R, t = %d, w = %g: log2 of the tail %.0f, of the mean excess %.0f'
        % (t, w, tail, 6 + (256 + T) * log2(p) + n * row)
    )
print('  width of the carries %.3f' % ((150**-2 + 4250 / 8750**2) ** -0.5 / 17))
