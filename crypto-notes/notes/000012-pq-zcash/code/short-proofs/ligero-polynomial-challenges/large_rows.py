# First- and last-round errors, with exact binomials, of the two largest P2 parameter sets (nu = 27 and 28).
# h, L, k, e, s, r and q are copied from sizes.out; g, the last round's grinding bits, is a little above its gq.
# As e <= s < 2e, the sum of Theorem 1 has only j = 1, with mu = omega.
from math import comb, log2

for h, L, k, e, s, r, q, g in ((23, 23, 6828, 4461, 8919, 855, 27, 26.0), (22, 22, 9696, 4947, 9892, 1259, 32, 27.4)):
    n = 2**h
    assert e <= s < 2 * e and r * e > s
    tot = comb(n, k + e + s) + 1
    t = k + 1
    c = comb(n, t)
    for w in range(s - e + 1):
        tot += c << (L * (s + 1 - e - w))
        for _ in range(3):
            c = c * (n - t) // (t + 1)
            t += 1
    print(
        k,
        'log2 eps1 <=',
        tot.bit_length() - L * (s + 1),
        'last round',
        round(log2(comb(2 * k - 2 + s, q)) - log2(comb(n, q)) - g, 2),
    )
