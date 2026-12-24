#!/usr/bin/env python3
"""Chance matches in the filter, the tags, the prints and the prefixes (Sections 6 and 10, Appendices A and B).  Logarithms are to base 2."""

import hashlib, random
from math import comb, exp, lgamma, log, log2

# Poisson, more than k
over = lambda mean, k: log2(sum(exp(-mean + j * log(mean) - lgamma(j + 1)) for j in range(k + 1, k + 400)))
binom = lambda n, p, k: log2(sum(comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(k + 1, n + 1)))
q, rate = 4096, 2.0**-15  # 4,096 keys at 27 bits, or a mark at 15 bits

print('reserve of J1: entries, pass size; all chance matches overflow; those of marks alone overflow')
for N, g, entries, marks in ((115200, 56, 16, 27), (139264, 56, 16, 27), (384000, 120, 32, 53), (588288, 120, 32, 53)):
    print(
        N,
        g,
        'more than %d: %.1f; more than %d: %.1f'
        % (g - 8 - entries, over(2 * N * rate, g - 8 - entries), g - 4 - marks, over(N * rate, g - 4 - marks)),
    )
for N in 139264, 588288:
    print(
        'least f_1, f_2, f_3 for 2^-33 at',
        N,
        [min(k for k in range(3, 99) if over(N * rate / 2**i, k) < -33) for i in (1, 2, 3)],
    )
whole = {N: log2((q + 1) * N) - 64 for N in (115200, 384000, 588288)}
print('a whole tag or mark matches:', {N: round(v, 1) for N, v in whole.items()})
print(
    'a year of 821 windows, worst cases: %.1f, %.1f'
    % tuple(
        log2(821.25 * (2 ** over(2 * N * rate, k) + (q + 1) * N * 2.0**-64)) for N, k in ((139264, 32), (588288, 80))
    )
)

print('second rows of Files, at 76,801 rows of 48 words and 128,001 rows of 96')
print('more than 4 of 116 unspent notes: %.1f, %.1f' % tuple(binom(116, R / 2**32, 4) for R in (76801, 128001)))
for k in 8, 20:
    print('more than 4, if %d were spent without a mark: %.1f, %.1f' % (k, binom(k, 1 / 48, 4), binom(k, 1 / 96, 4)))
print('one ground prefix meets one of 116 notes: %.1f' % log2(116 / 2**32))
print(
    'half of an epoch ground: %.1f, %.1f'
    % tuple(log2(116 * (2 * r * 307200 / w) / 2**32) for r, w in ((3, 240), (10, 480)))
)
print('a table of 2^17 or 2^18 rows ground: %.1f, %.1f' % tuple(log2(116 * (R / 5) / 2**32) for R in (2**17, 2**18)))
print('grinding 240 or 480 words to 32-bit prefixes: %.1f, %.1f' % tuple(log2(w) + 32 for w in (240, 480)))

print(
    'prints: 116 notes, buckets of 128, 9 + 2 * 48 buckets a note: %.1f; 8 keys, 11 passes: %.1f'
    % (log2(116 * 128 * 105) - 44, log2(8 * 128 * 11) - 44)
)

T = 10 * 86400 * 365
print(
    'nonces: 17 equal ones take %.1f; 16 Grover searches %.1f; copying one of a year\'s tags %.1f, one of them twice %.1f'
    % ((64 * 16 + lgamma(18) / log(2)) / 17, log2(16 * 3.14159 / 4) + 32, 64 - log2(T), 64 - log2(T) + log2(2 * T) / 2)
)
W, one = 10**6, 64 - log2(T)  # wallets of equal share, and the cost of one copy
pair = next(c for c in range(2, W) if lgamma(W + 1) - lgamma(W - c + 1) - c * log(W) < -log(2))
mean = 384000 / W
busy = 1 - exp(-mean) * (1 + mean)  # two or more receipts in a window
hit = next(c for c in range(1, W) if (1 - busy) ** c < 1 / 2)
print(
    'copies among 10^6 wallets: two for one wallet after %d, %.1f queries; one beside two receipts after %d, %.1f; '
    'one copy by Grover search %.1f' % (pair, one + log2(pair), hit, one + log2(hit), log2(3.14159 / 4) + one / 2)
)


def mul(a, b):
    """The product in F_2[x]/(x^128 + x^7 + x^2 + x + 1)."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a >> 128:
            a ^= (1 << 128) | 0x87
    return r


random.seed(2)
d, together, total, most = random.getrandbits(64), 0, 0, 0
for t in range(1500):
    salt = random.getrandbits(128)
    together += mul(salt, d) >> 123 == 0
    c = sum(
        mul(int.from_bytes(hashlib.sha256(b'%d %d' % (salt, i)).digest()[:16], 'big'), d) >> 123 == 0 for i in range(40)
    )
    total, most = total + c, max(most, c)
print(
    '5-bit filter, 40 tags wrong by one difference: with one multiplier all match under %d of 1500 salts; '
    'with one a nonce the mean is %.2f and the most %d' % (together, total / 1500, most)
)
