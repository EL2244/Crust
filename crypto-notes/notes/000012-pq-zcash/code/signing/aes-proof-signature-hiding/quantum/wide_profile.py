# Estimated signature bytes at soundness error 2^-256, challenge field of degree 4, digests of 48 or 64 bytes.
import os, sys

print('N, k, l, eta, g, ground work, rows, digest bytes, bytes')
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/aes-signer'))
from params import *

for N, ht, lm in ((1024, 6, 50), (3328, 7, 37), (4096, 7, 36)):
    D = dist(N, lm, ht)
    h = (N - 1).bit_length()
    for k in (8, 16):
        kap = k.bit_length() - 1
        e = 4
        rows = ceil((62 + e * 23 + 8) / k) + e  # 8 extra symbols
        for l in sorted(D):
            d = k + l - 1
            g = max(0, ceil(256 - l * h + log2(comb(d, l)) + lgamma(l + 1) / log(2) - 1e-9))
            pv = lc(N, l) + lgamma(l + 1) / log(2) - l * h
            if g - pv > 14.2 or g == 0:
                continue
            need = 256 + lc(N, d + 2)
            eta = ceil((need - 12) / 64)
            tot = sum(D[l].values())
            mean = sum(s * c for s, c in D[l].items()) / tot
            for dig in (48, 64):
                print(
                    N,
                    k,
                    l,
                    eta,
                    g,
                    round(g - pv, 1),
                    rows,
                    dig,
                    round(dig + 8 * eta * (d + 1) + 8 * e * (24 + 2 * kap + d) + 18 + 8 * rows * l + dig * mean),
                )
