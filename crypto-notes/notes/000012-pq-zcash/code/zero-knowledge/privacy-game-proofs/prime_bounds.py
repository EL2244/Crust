"""The bound 4QZ/N of the prime design's four models, at other sizes.  Usage: python3 prime_bounds.py > prime_bounds.out"""

from math import log2

# From the Lean theorems `counted`: Z = u U + n (a w^2 + b w + k + 2w (be + 3) + (r w + s) n), with be = n / 4096
# epochs, and Q = c ((w + 1)(w + 2) + x) + n (d w^2 + e w + f) + Z + 1.
MODELS = {
    'PrimeOpaque': (14, 44, 199, 254, 0, 14, 0, 1, 0, 20),
    'PrimeChange': (14, 88, 370, 478, 0, 14, 0, 3, 10, 20),
    'PrimeInBand': (19, 2, 172, 270, 1, 16, 9, 4, 10, 26),
    'PrimeChecked': (19, 2, 204, 451, 1, 17, 9, 4, 11, 30),
}
N, U, w = 2**256, 2**32, 2**12


def bound(model, c, n):
    u, a, b, k, r, s, x, d, e, f = MODELS[model]
    Z = u * U + n * (a * w * w + b * w + k + 2 * w * (n // 4096 + 3) + (r * w + s) * n)
    Q = c * ((w + 1) * (w + 2) + x) + n * (d * w * w + e * w + f) + Z + 1
    return log2(4 * Q * Z) - log2(N)


print('log2 of 4QZ/N, at N = 2^256, 2^32 wallets and size 2^12')
for lc, ln in ((64, 30), (128, 30), (64, 40), (64, 58)):
    print(
        '  2^%d queries, 2^%d instructions:' % (lc, ln),
        ', '.join('%s %.2f' % (m, bound(m, 2**lc, 2**ln)) for m in MODELS),
    )
print('2^30 payments at 910 every 75 s: %.1f years' % (2**30 / 910 * 75 / 86400 / 365.25))
print('a 16-byte nonce repeats among 2^30 plans: below 2^%.1f' % (log2(2**30 * 2**30 / 2) - 128))
