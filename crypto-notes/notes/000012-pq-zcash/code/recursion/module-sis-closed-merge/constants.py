#!/usr/bin/env python3
"""The constants of Sections A to D and the counts of permutations in Section F."""

from math import ceil, exp, log2, pi, sin, sqrt

p = 2**254 + 45560315531419706090280762371685220353
n, N, bz2 = 2**11, 2**17, 3.11e12
bz = sqrt(bz2)
late = (p - 2**254) / p  # the probability that a uniform word is 2^254 or more

print('Section A')
print('  Lemma 1: operator norm %.2f; b_z^2 = 2^%.2f, beta = 2^%.2f' % (4 / sin(pi / 128), log2(bz2), log2(652 * bz)))
mu = 129 / 5**64
print('  Lemma 2: mu = 2^%.3f' % log2(mu))
weight = max(sum(0 <= l - 9 * j < 4 * 136 and (l - 9 * j) % 4 == 0 for j in range(136)) for l in range(13 * 136))
print(
    '  Lemma 4: degree %d, weight %d, coefficients below 2^%.2f'
    % (255 + 13 * 135, weight, log2(weight * sqrt(2 * N) * sqrt(2) * bz))
)

print('Section C')
degrees = [87 + 63, 11 * 3, 10 + 6 + 2047, 15 * 6, 3 + 32767, 6143, 2047, 894, 16383 + 2 * 8191]
print('  Theorem 5: degrees sum to %d; error 2^%.3f' % (sum(degrees), log2(2**-135 + 29 * mu + sum(degrees) / p)))
est, low = 0.292 * 800, 0.292 * 425  # core-SVP costs at the governing block sizes of lattice_sizes.out
print('    solver at block size 800: 120 T / 2^%.1f, below 2^-134.6 up to T = 2^%.1f' % (est, est - log2(120) - 134.6))
print(
    '    after switching, at 425: 540 T / 2^%.1f = T 2^%.1f, 1/2 at T = 2^%.1f'
    % (low, log2(540) - low, low - log2(540) - 1)
)
print('    strict time, at 800: 2^%.2f sqrt(T)' % (1 + (log2(120) - est) / 2))
high = (bz + sqrt(6000 * N)) ** 2 / 256**2 / N
print(
    '  Lemma 8: high digit %.1f N; mean squared norm %.4f b_z^2' % (high, 128 * (14 * 6000 + 2 * 374 + 33000) * N / bz2)
)
psi = lambda a: 128 * exp(-(32639**2) / (256 * a))
chord = lambda low, top, mean: psi(low) + (psi(low + top) - psi(low)) * mean / top
u, w = 14 * 128**2, 2 * 128**2
print(
    '    overflow %.4f; psi is convex below %.2e'
    % (n * (chord(40000, u, 84000) + chord(40000 + u, w, 748) - psi(40000 + u)), 32639**2 / 512)
)
print('  256 nonces fail: 2^%.1f; one of 1,571 words out of range: 2^%.1f' % (256 * log2(0.66), log2(1571 * late)))
print(
    '  25 Q^2 / p = 1 at Q = 2^%.1f; keys below 2^254: factor 1 + 2^%.1f'
    % (log2(p / 25) / 2, log2(5 * N * (p - 2**254) / 2**254))
)
count, depth = 1, 1  # a leaf; a self-merge doubles count + 1, and a step with one child adds 1
for bit in bin(p - 1)[4:]:  # the leaf stands for the leading bits 10
    count, depth = 2 * count + 1, depth + 1
    if bit == '1':
        count, depth = count + 1, depth + 1
assert count == p - 2
print('  Lemma 6: with no range, three more steps take the count p - 2 to %d at depth %d' % ((count + 3) % p, depth + 3))
count, merges = 1, 1
while 2 * count < 2**40:
    count, merges = 2 * count + 1, merges + 1
print('    the 40-bit range refuses nested self-merge number %d' % merges)

print('Section D')
s = 5.86
print('  epsilon_1 = 2^%.2f' % log2(2 * sum(exp(-pi * (s * x) ** 2) for x in (1, 2))))
l = 11
big_psi = log2(l) + 2 ** (l - 2) * log2(2 / s)
print(
    '  Lemma 11, l = 11: one point 2^%.2f, two points 2^%.2f'
    % (log2(2 * l * l / p + 2**big_psi), log2(5 * l * l / p + 2 ** (big_psi + 2 * log2(p))))
)
print('  Lemma 12: tail 2^%.1f' % (16 - pi * 120**2 / (2 * s * s) * log2(exp(1))))
for f in 0, 1, 2:
    excess = (256 + 64 * f) * log2(p) + 6 + n * log2(s**-32 + 2**-934)
    print('    f = %d: mean excess 2^%.0f, fraction of keys 2^%.0f' % (f, excess, excess + 9000 + 11 * f * log2(p)))
print('  Lemma 13: p / |(16^u)| = %.2f' % (p / sqrt(sum(256**u for u in range(64)))))
print('  Lemma 15: mean divergence 2^%.1f' % (32 * log2(p) - 8640))
print('    distance 2^%.0f; the digest has %.0f bits' % (log2(sqrt(2.0**-300) / 2), 32 * log2(p)))
print('  Lemma 16: tail 2^%.3f' % log2(exp(-(13.5**2) / 2)))

print('Section F')
fold, g1, g3 = 2 * 64 * n, 32 * (28 * 256 + 2 * 48), 32 * (29 * 64 + 88 + 64)
rest = 32 * (256 + 7 * 15 + 21 + 3 * 11)  # U_Y, two sumchecks, 21 scalars; a receiver recomputes the digests
print('  bytes: fold %d, G1 %d, G3 %d, the rest %d; in all %d, without the fold %d'
      % (fold, g1, g3, rest, fold + g1 + g3 + rest, g1 + g3 + rest))
for rate in 7, 4:
    absorbed = [32, 32] + [7] * 15 + [21] + [3] * 11 + [33]  # three digests, two sumchecks, 21 scalars
    squeezed = [35, 3] + [1] * 15 + [3] + [1] * 11 + [21]
    calls = sum(ceil(a / rate) + ceil(b / rate) - 1 for a, b in zip(absorbed, squeezed))
    print('  rate %d: %d permutations for a child, of 128 in the circuit' % (rate, calls))
spare = 128 - 2 * 50 - (1 + 5 + 1)  # the step hashes a_1, a digest for the name, and the header
print('  %d spare at rate 7; splitting the three digests of two commitments takes %d' % (spare, 3 * ceil(32 / 7)))
