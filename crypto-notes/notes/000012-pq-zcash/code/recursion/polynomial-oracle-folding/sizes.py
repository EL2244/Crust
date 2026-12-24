#!/usr/bin/env python3
"""The computed figures of Sections E to H."""
from math import ceil, e, exp, log2, pi, sqrt

P = 2**254 + 45560315531419706090280762371685220353
D, N = 134, 2**17                                  # bits per test polynomial; cells per column
BYTE = sum(x * x for x in range(-128, 128)) / 256  # mean square of a uniform centered byte

norm, steps = 8 * P, 0
while norm > 2**18:
    norm, steps = 81.5 * (norm / 256 + 2056), steps + 1
print('Proposition 8: fixed point 2^%.3f; below 2^18 after %d steps' % (log2(81.5 * 2056 / (1 - 81.5 / 256)), steps))

assert 2**254 < P < 2 * 5**109 < 2 * P
gap = (P - 2**254) / P
print('Condition 2: no bit string with probability 2^%.2f; base-5 factor %.4f' % (log2(gap), 2 * 5**109 / P))
offsets = sorted(o for o in (D * t % 254 for t in range(128, 192)) if o + D <= 254)
print('Proposition 9: largest offsets of third-level test polynomials', offsets[-4:])

rest, digits = P, []
for _ in range(32):
    digits.append((rest + 128) % 256 - 128)
    rest = (rest - digits[-1]) // 256
assert rest == 0
print('Lemma 11: the centered bytes of p lie in [%d, %d]' % (min(digits), max(digits)))

assert 3 * P < 2**256 < 4 * P
print('Lemma 12: 4p - 2^256 = 2^%.2f, p - 2^254 = 2^%.2f; two commitments at rank 4 lack digits with probability 2^%.2f'
      % (log2(4 * P - 2**256), log2(P - 2**254), log2(512 * gap)))

print('Names: a collision in one field element takes 2^%.0f classical or 2^%.0f quantum queries'
      % (log2(P) / 2, log2(P) / 3))

smooth = 257 * 5.86 / sqrt(2 * pi)  # carries in base 256 stretch the integers by at most 257
mask = sqrt(4250 / (smooth**-2 - 810**-2))
print('Carries in base 256: deviation above %.0f; at 810, 22 columns and S_c^2 = 4250, the mask takes %.0f'
      % (smooth, mask))
masked = sqrt(N * (mask**2 + 22 * 128 * 810**2))
print('  the masked fold has norm 2^%.2f, so beta = 2^%.2f' % (log2(masked), log2(652 * masked)))
cell = log2(810 * sqrt(2 * pi * e))  # entropy of a Gaussian cell of standard deviation 810
print('Lemma 16(b): the ball has volume 2^(384 * 254 - %.2f)' % (384 * 254 - 4096 * log2(2 * pi * e * 923.9**2)))
print('  128 rows hold the entropy of %.1f field elements; 384 take %d rows'
      % (8192 * cell / log2(P), ceil(384 * log2(P) / (64 * cell))))
print('Lemma 18: exception 2^%.2f; alpha = 25 gives M = %.3f'
      % (log2(33 / 31 * exp(-13.33**2 / 2)), exp(13.33 / 25 + 1 / (2 * 25**2))))
print('  width 6 smooths Z^N with error 2^%.2f; expected tries below %.3f M'
      % (log2(2 * N) - 36 * pi * log2(e), 1 / (1 - 2 / 32)))

print('Test: %d challenge bits' % (3 * 64 * D))
for L in 22, 23, 24, 25, 26:
    print('  L = %d: %d range-checked cells, b_z up to 2^%.3f, squared norm at most 2^%d'
          % (L, 1198 * L, log2((4**L - 1) / 3 / (2993 * 2 * sqrt(N))), 17 + 4 * L + 136))
print('Error terms at k = 64: 2^%.2f, 2^%.2f, 2^%.2f'
      % (log2(3 / 2**D), log2(64 * 129 / 5**64), log2((2**13 + 6 * 11 + 4 * 64 * 64 + 9 * D + 1000) / P)))
draws, test, units = ceil(128 / -log2(0.53)), 3 / 2**D, 45 * 129 / 5**64
field = (2**13 + 6 * 11 + 4 * 64 * 45 + 9 * D + 1000) / P
print('  %d draws at success rate 0.47, k = 45: 2^%.2f if only the fold is redrawn, 2^%.2f if every challenge is'
      % (draws, log2(test + draws * units + field), log2(draws * (test + units + field))))
bound = 1.4 * sqrt(30 * 128 * N * BYTE)
print('1.4 times the root mean square norm of a fold of 30 columns: b_z = 2^%.2f, beta = 2^%.2f'
      % (log2(bound), log2(652 * bound)))


def block_size(equations, beta):
    """Section H's formula, for this many equations modulo p."""
    def log_delta(b):
        return log2((pi * b)**(1 / b) * b / (2 * pi * e)) / (2 * b - 2)
    return next(b for b in range(50, 5000) if 4 * equations * log2(P) * log_delta(b) <= log2(beta)**2)


def report(label, equations, beta):
    # Six times the equations at the sixth root of p: only the norm changes in the formula.
    switched = beta * 1.5 * sqrt(2 * 6 * equations)
    print('  %-37s norm 2^%4.1f: %4d; switched, norm 2^%4.1f: %3d'
          % (label, log2(beta), block_size(equations, beta), log2(switched), block_size(equations, switched)))


print('Block sizes')
for rank, log_beta in (3, 30.5), (4, 30.5), (4, 34), (5, 34):
    report('A, rank %d' % rank, 64 * rank, 2**log_beta)
for rows, commitments in (24, 1), (24, 3), (32, 2):
    for rank in 4, 5:
        width = 127 * 64 * rank * commitments  # a kernel vector has this many entries in [-3, 3]
        report('B, %d rows, %d commitment(s) at rank %d' % (rows, commitments, rank), rows, 3 * sqrt(width))
for log_beta in 30.5, 30.61:  # Lemma M+ at theta = 1/15: rank 20, modulus 2^50
    loss = sqrt(1 + 16 / 15 * 1280 / 12)
    print('  A, rank 4, norm 2^%.2f, by the tighter switch: norm grows 2^%.2f, block size %d'
          % (log_beta, log2(loss), block_size(20 * 64 * 50 / log2(P), 2**log_beta * loss)))

print('B in memory at rank 4: %.0f MB for transcripts, %.0f MB for names'
      % (24 * 127 * 256 * 32 / 1e6, 32 * 2 * 127 * 256 * 32 / 1e6))

print('The open step with two children and three sets')
k, element = 2 * 2 + 1 + 3 * 2, 255 / 8000  # folded columns; kB for a field element
sumcheck = 11 * 5 * element
for rank in 4, 5:
    pair = (rank + 1) * 64 * element
    print('  rank %d: z %.0f kB, %d columns of %.1f kB, sumcheck %.1f kB: %.0f kB; the fold itself sends %.0f kB'
          % (rank, 2 * N / 1000, k, pair, sumcheck, 2 * N / 1000 + k * pair + sumcheck,
             (3 * rank + k) * 64 * element + sumcheck))
