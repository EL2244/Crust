#!/usr/bin/env python3
"""Counts behind Section H: bytes, the verifier's work, and the size of the relation in a circuit."""
from math import ceil, log2, sqrt

# set: d, l1, l2, q, J_T, J, M, lambda, B_s, bytes of key, signature
SETS = {'I': (128, 9, 7, 319733, 1552, 102, 18, 256, 5415, 1188, 1858),
        'II': (128, 9, 8, 288733, 891, 70, 16, 256, 9475, 1255, 1993),
        'III': (256, 5, 4, 464413, 1290, 56, 16, 384, 10925, 1323, 2233)}
bits = lambda x: ceil(log2(x))
blocks = lambda nbytes: ceil(nbytes / 64)
tree = lambda nbytes: blocks(nbytes) + ceil(nbytes / 1024) - 1  # BLAKE3 joins chunks of 1,024 bytes by one call each
AND = 10416  # AND gates in a BLAKE3 compression


def products(d, l1, l2):
    """Products modulo an auxiliary prime in a ring check of ML-DSA's shape: transforms of z, c and w, then A z and c t."""
    return (l1 + 1 + l2) * d // 2 * bits(d) + (l1 + 1) * l2 * d


# Blocks of the ring check with a public matrix, from code/signing/product-lane-signature-proof/ring.out.
BUILT = {'adders': ((products(256, 5, 6), 341), (products(256, 7, 8), 495)),
         'lane': ((products(256, 5, 6), 84), (products(256, 7, 8), 120))}

for name, (d, l1, l2, q, JT, J, M, lam, Bs, kb, sb) in SETS.items():
    m1, n, l, g = l1 * d, l2 * d, l1 + l2, lam // 8
    m, total = m1 + n, kb + sb + g
    print('set', name)
    print(' bytes of an action; growth of four actions over 96 bytes each:', total, 4 * (total - 96))
    print(' verifier: ring products', l1 * l2 + l2, ', hash calls', tree(n * bits(JT) // 8) + tree(n * bits(J) // 8 + 3 * g))
    # The tag reads the type, cm and theta, and theta fills the last block.
    t, rk, tag = tree(n * bits(q) // 8), tree(n * bits(JT) // 8), blocks(1 + g + g + 34 - 64) + 1
    print(' hash calls for t, rk, tag:', t, rk, tag, '=', t + rk + tag)
    # The relation over the integers: A r1 + r2 + t - rk = q x and g = sum r r*, then the d/2 sums of the test ok.
    br = bits(Bs) + 1                              # a coordinate of r, since ok(r) gives |r| <= B_s
    bx = bits(sqrt(m1) * Bs / 2 + 2) + 1           # a coordinate of the quotient x
    bg, bslack = bits(Bs * Bs) + 1, 16 + bits(Bs * Bs)
    ring = log2(m1 * q / 2 * 2 ** (br - 1) + q * 2 ** (bx - 1) + 2 ** (br - 1) + q) + 1
    auto = log2(m * 4 ** (br - 1) + 2 ** (bg - 1)) + 1
    sums = log2(2 ** (16 + bg - 1) * (d + 1) + 2 ** bslack) + 1
    print(' bits of r, x, g, slack:', br, bx, bg, bslack, '; bits of modulus against wrapping: %.1f %.1f %.1f' % (ring, auto, sums))
    rows = m * br + n * bx + d // 2 * (bg + bslack) + l * d // 2
    print(' one large prime, linear maps free: constraints %d, over %d = %.1f' % (rows, AND, rows / AND))
    per = (l + l2 + 1) * d // 2 * bits(d) + l1 * l2 * d + l * d // 2 + n
    p1, p2 = ceil(max(ring, auto) / 22.9), ceil(sums / 22.9)
    prod = p1 * per + p2 * d // 2 * (d // 2 - 1) // 2
    print(' primes of 23 bits: %d for the ring and %d for the sums, products %d' % (p1, p2, prod))
    for kind, v in BUILT.items():
        print('  blocks with %s: %d to %d' % (kind, *sorted(round(prod * b / p) for p, b in v)))
