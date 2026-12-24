"""Forgery bits of the limited-use signature (2^h few-time keys, k trees of t=2^a leaves, q signatures): -log2 E[(1-(1-1/t)^g)^k] and the bound E[(g/t)^k], g~Bin(q,2^-h)"""

from math import lgamma, log, log2, exp, log1p


def bits(k, a, h, q, exact=False):
    t = 2**a
    p = 2.0**-h
    s = []
    for g in range(1, min(q, int(q * p * 3) + 3 * k + 30) + 1):
        lp = (
            lgamma(q + 1)
            - lgamma(g + 1)
            - lgamma(q - g + 1)
            + g * log(p)
            + ((q - g) * log1p(-p) if p < 1 else (0 if g == q else -1e9))
        )
        s.append(lp + k * log(1 - (1 - 1 / t) ** g if exact else min(g / t, 1)))
    m = max(s)
    return -(m + log(sum(exp(x - m) for x in s))) / log(2)


Q = [64, 256, 512, 768, 1024, 2048, 4096, 2**14, 2**17, 2**20]
print('signatures', Q)
for k, a, h in [(22, 9, 8), (38, 10, 7)]:
    print(
        'k,a,h',
        k,
        a,
        h,
        'bound',
        [round(bits(k, a, h, q), 1) for q in Q],
        'exact',
        [round(bits(k, a, h, q, 1), 1) for q in Q],
    )

# many public keys, 768 signatures each: the chance that some few-time key has signed g messages or more, and the bits
# left to its public key
k, a, h, q = 22, 9, 8, 768
for lu, g in ((20, 18), (30, 21)):
    p = 2.0**-h
    tail = sum(
        exp(lgamma(q + 1) - lgamma(i + 1) - lgamma(q - i + 1) + i * log(p) + (q - i) * log1p(-p))
        for i in range(g, q + 1)
    )
    print(
        'public keys 2^%d: %d messages or more with probability %.2f, bits %.1f'
        % (lu, g, 1 - exp(-tail * 2 ** (lu + h)), h - k * log2(1 - (1 - 2.0**-a) ** g))
    )
