#!/usr/bin/env python3
# python3 calc/security/ladder-tail-margin.py   (from code/)
# The figures of "A margin from the tail" in proofs/key-only.md, section 7.
from math import ceil, cosh, e, exp, log, log2
import numpy as np

q, g1, beta, tau = 8380417, 2**19, 196, 49
g2 = (q - 1) // 32

def key_passes(lam, cap, scale=100):
    """Chance that all 11 polynomials have a mean of cosh(lam s) at most cap, with values rounded up."""
    vals = [ceil(scale * cosh(lam * s)) for s in range(-4, 5)]
    size = 1 << 19
    one = np.zeros(size)
    for v in vals:
        one[v] += 1 / 9
    dist = np.fft.irfft(np.fft.rfft(one) ** 256, size)
    return dist[: int(256 * scale * cap) + 1].sum() ** 11

def row(b, lam, cap, log_n, big):
    wz, ww = 2 * (g1 - beta) - 1, 2 * (g2 - b) - 1
    mean = (1280 / wz + 1536 / ww) * 2 / (e * lam) * exp(tau * log(cap) - lam * b)
    most = 1 - (1 - (beta - b) / wz) ** 1280 * (1 - (beta - b) / ww) ** 1536
    p = (wz / (2 * (g1 - beta + b) - 1)) ** 1280 * (ww / (2 * g2)) ** 1536
    kappa = p / (1 - p)
    tail = big / most * log2(e * mean * 2.0**log_n / big)
    return mean, most, p, kappa, tail, kappa * big / log(2)

stock = ((2 * (g1 - beta) - 1) / (2 * g1)) ** 1280 * ((2 * (g2 - beta) - 1) / (2 * g2)) ** 1536
print("control, the stock rate of the two norm tests: %.3f" % stock)
for b, lam, cap, log_n in ((165, 0.95, 9.297, 70), (160, 0.88, 7.302, 64), (155, 0.80, 5.574, 58), (150, 0.75, 4.727, 53)):
    mean, most, p, kappa, tail, bits = row(b, lam, cap, log_n, 4)
    print("margin %d: a key passes %.3f; mean missing share 2^%.2f, at most %.3f; pass %.3f, odds %.3f; 2^%d attempts lose %.2f bits, tail 2^%.1f"
          % (b, key_passes(lam, cap), log2(mean), most, p, kappa, log_n, bits, tail))
mean, most, p, kappa, tail, bits = row(150, 0.75, 4.727, 64, 4)
print("control that fails, margin 150 at 2^64 attempts: the tail bound is 2^%.1f" % tail)
