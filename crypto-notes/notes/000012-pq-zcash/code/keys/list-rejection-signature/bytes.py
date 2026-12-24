#!/usr/bin/env python3
"""Byte counts of an action, the size of the challenge set, and the size of the relation in a circuit.

The circuit is counted as in ../shift-after-sign-signature/costs.py, in units of one BLAKE3 compression."""
from math import ceil, comb, log2
from sets import *

bits = lambda x: ceil(log2(x))
tree = lambda b: ceil(b / 64) + ceil(b / 1024) - 1      # chunks of 1,024 bytes are joined by one call each
AND = 10416                                             # AND gates in a compression
products = lambda d, l1, l2: (l1 + 1 + l2) * d // 2 * bits(d) + (l1 + 1) * l2 * d
# Blocks of ML-DSA's ring check with a public matrix, from code/signing/product-lane-signature-proof/ring.out.
BUILT = {'lane': ((products(256, 5, 6), 84), (products(256, 7, 8), 120)),
         'adders': ((products(256, 5, 6), 341), (products(256, 7, 8), 495))}

print('set; bytes of tau, signature, tag, action, four actions; bits of a challenge; log2 of the quantum queries to guess one')
for i, (d, k, l1, lk, l2, q, *_) in SETS.items():
    dl, sig, g = MORE[i][1], MORE[i][5], MORE[i][6] // 8
    tau = (((q // dl) ** (l2 * d) - 1).bit_length() + 7) // 8
    c = log2(comb(d, k)) + k
    print(i, '|', tau, sig, g, tau + sig + g, 4 * (tau + sig + g), '| %.1f | %.1f' % (c, (c - 2) / 2))

print()
print('set; hash calls for t, tau, tag, derived tag, and their sum; calls\' worth for f(r) and ok over one large prime;')
print('over a binary field with the product lane; with adders')
for i, (d, k, l1, lk, l2, q, *_) in SETS.items():
    a0, dl, nu, B, Bs, sig, lam = MORE[i]
    m1, n, l, g = l1 * d, l2 * d, l1 + l2, lam // 8
    calls = [tree(b) for b in (n * bits(q) // 8, n * log2(q // dl) / 8, 3 + 2 * g + g + 34, 2 * g)]
    # Over the integers: A r1 + r2 + t - rk = q x and g = sum r r*, then the d/2 sums of the test ok.
    R = max(dl, 2 * a0)
    br, bx, bg, slack = bits(R + 1) + 1, bits(m1 ** 0.5 * Bs / 2 + 2) + 1, bits(Bs * Bs) + 1, 16 + bits(Bs * Bs)
    ring = log2(m1 * q / 2 * R + q * 2 ** (bx - 1) + R + q) + 1
    auto = log2((m1 + n) * R * R + 2 ** (bg - 1)) + 1
    sums = log2(2 ** (16 + bg - 1) * (d + 1) + 2 ** slack) + 1
    rows = (m1 + n) * br + n * bx + d // 2 * (bg + slack) + l * d // 2
    per = (l + l2 + 1) * d // 2 * bits(d) + l1 * l2 * d + l * d // 2 + n
    prod = ceil(max(ring, auto) / 22.9) * per + ceil(sums / 22.9) * d // 2 * (d // 2 - 1) // 2
    print(i, '|', *calls, sum(calls), '| %.1f' % (rows / AND),
          *('| %d to %d' % tuple(sorted(round(prod * b / p) for p, b in v)) for v in BUILT.values()))
