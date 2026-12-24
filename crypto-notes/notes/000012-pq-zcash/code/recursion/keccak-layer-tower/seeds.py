#!/usr/bin/env python3
"""Section G: seed lengths by Lemma 11 for the hidden layer of the test case. Section H: bits of the nonce chain."""
from math import ceil, exp, log, log2

TARGET = -128 - log2(16 / 15)  # log2 of the round error after grinding
OMEGA = 256                    # omega_0: the programs expand a seed under a 256-bit digest of the statement


def log_u(sigma, err, family):
    """log2 of the least U that Lemma 11 allows, for an error 2^err and a family of 2^family sets."""
    mean, need = sigma + err, (family + OMEGA + 128) * log(2)
    lo, hi = mean, max(mean, log2(need)) + 8
    for _ in range(80):
        mid = (lo + hi) / 2
        if 2**mid * ((mid - mean) * log(2) - 1) + 2**mean >= need:
            hi = mid
        else:
            lo = mid
    return hi


# the layer: n positions, r rows over GF(2^24), s = kappa = 120, and M equations
n, r, L, s, M = 12_500_000, 440, 24, 120, 8_396_288 + 256
rounds = [("commit", -172.8, n * r * L), ("combine", -s, max(M, r * s) + 1)]
rounds += [("Frobenius %d" % a, -s, a * s) for a in (12, 10)]
rounds += [("fold %d" % a, log2(2 * a - 2) - s, (2 * a - 1) * s) for a in (12, 12, 17, 17)]
rounds += [("tail", -s, 3 * s)] + [("pack %d" % a, -s, (a + 1) * s) for a in (12, 10)]
for g in (16, 18, 20):
    seeds = [next(x for x in range(64, 257) if log_u(x, err, family) - x - g <= TARGET) for _, err, family in rounds]
    # the variant: the last round has a seed of 256 bits and a clear nonce, as the layer with digests has
    sent = ceil((sum(seeds) + 256 + 2 * s) / 8)
    print("zero bits %d: seeds %s, bytes %d, against %d with digests, nonces left out" % (g, seeds, sent, 11 * 32 + 30))

print("chain: bits of a counter %.3f; 200 rounds: log2 of 2^11 R^4 = %.2f" % (1 / (1 - exp(-1)), 11 + 4 * log2(200)))
for R, g in ((160, 24),):
    print("%d rounds, g <= %d: chain %d bytes; nonces of 18 to 24 bits %d to %d bytes"
          % (R, g, ceil((R / (1 - exp(-1)) + 2 * g + 42) / 8), R * 18 // 8, R * 24 // 8))
assert all(((12 + 8 * i) ** 2 - (4 + 8 * i) ** 2) ** 2 >= 98 * ((12 + 8 * i) ** 2 + (4 + 8 * i) ** 2) for i in range(1000))
print("log2 e^-98 = %.2f" % (-98 / log(2)))
