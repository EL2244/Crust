#!/usr/bin/env python3
# The sampling and guessing terms of Theorem 9 and Lemma 14, and the depth of an epoch tree under the base block limit.
from decimal import Decimal, getcontext
from math import log2

getcontext().prec = 80
PHI = 2048


def magnitudes(deviation2, count):
    "Pr[|x| = i] for i < count, where x has weight exp(-x^2 / (2 deviation2))"
    weight = [(1 if i == 0 else 2) * (-Decimal(i * i) / (2 * deviation2)).exp() for i in range(count)]
    total = sum(weight)
    return [w / total for w in weight]


def table_distance(p, size=None):
    """Total variation between p and the sampler with thresholds floor(2^63 Pr[|x| <= i]), taken exactly.
    The table has size entries or, as in reads/checked_pass.h, stops where the tail falls below 2^-62."""
    scale, cuts, c = Decimal(2) ** 63, [0], Decimal(0)
    for i, x in enumerate(p):
        c += x
        if (i == size) if size else (1 - c < Decimal(2) ** -62):
            break
        cuts.append(int(c * scale))
    cuts.append(int(scale))
    drawn = [(b - a) / scale for a, b in zip(cuts, cuts[1:])]
    drawn += [Decimal(0)] * (len(p) - len(drawn))
    return log2(sum(abs(a - b) for a, b in zip(p, drawn)) / 2)


print('== checked pass (Theorem 9)')
draws = 2**18.3 + 12 * PHI + PHI + 64 * PHI  # errors of the query and the keys, the secret, the blur
print('draws at the largest table of Lemma 10: 2^%.2f' % log2(draws))
print('distance a draw at which 2^19 draws add 2^-118: 2^%d' % (-118 - 1 - 19))
for sigma in ('3.2', '11.7'):
    print(
        '63-bit table at parameter %s: distance 2^%.1f' % (sigma, table_distance(magnitudes(Decimal(sigma) ** 2, 400)))
    )
print('three guesses and a collision of 256-bit seeds: T 2^%d' % (log2(4) - 256))
print('entries of the covariance matrix at 2^21 entries: 2^%.1f' % (2 * log2(2**21 + 12 * PHI)))

print('== default pass (Lemma 14)')
narrow = magnitudes(Decimal(1) / 4, 12)  # weight exp(-2 x^2)
print('a coefficient is 0 with probability %.2f' % narrow[0])
eta = table_distance(narrow, 4)  # shared/private-read/arith.h
draws = 2**16 + PHI + 5 * PHI + PHI  # errors of the two levels and the keys, the secret
print(
    '63-bit table: distance 2^%.1f; draws a request 2^%.1f; term a request 2^%.1f'
    % (eta, log2(draws), eta + log2(draws))
)

print('== bundles')
print('2,272 bytes against 412: %.1f times' % (2272 / 412))

print('== epoch tree under the base block limit')
n = 2**21 // 64 * 4096
depth = 1
while n // 3 + 1 > 4**depth:
    depth += 1
print('blocks of 2^21 bytes, actions of 64 bytes: 2^%d words an epoch, depth %d' % (log2(n), depth))
