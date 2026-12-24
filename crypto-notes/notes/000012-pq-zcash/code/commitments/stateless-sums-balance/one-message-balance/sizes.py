#!/usr/bin/env python3
"""Sizes of the advert, the answer and the closing proof (D.5), and the gates that opening C adds to the early proof.

Gaussian vectors and correction bits are counted at their entropy, and uniform residues at log2 of their range."""
from math import ceil, e, log2, pi, sqrt
import numpy as np
from scipy.special import ndtr
from scheme import SETS, Scheme, carries, d
from inner import INNER

DIGEST = 256


def gauss(width):
    return log2(width * sqrt(2 * pi * e))


def correction(width, step, spread=0.0):
    """Entropy of the multiple of step nearest to x + n, given a uniform x.
    The noise n is a Gaussian of the given width plus a uniform error on an interval of length spread."""
    x = (np.arange(400) + 0.5) / 400 * step
    u = ((np.arange(41) + 0.5) / 41 - 0.5) * spread
    reach = int((8 * width + spread) / step) + 2
    edges = (np.arange(-reach, reach + 2) - 0.5) * step
    cdf = ndtr((edges[None, :, None] - x[:, None, None] - u[None, None, :]) / width).mean(axis=2)
    p = np.diff(cdf, axis=1).clip(1e-300)
    return float(-(p * np.log2(p)).sum(axis=1).mean())


def parts(s):
    """Bits of each part. The verifier recomputes W from b z_f + A z_r - cC, whose distance from the vector that
    was rounded has the width of z_e and of c times the rounding error of C; likewise for W_j."""
    h1 = correction(sqrt(s.sg ** 2 + s.tc * 4 ** s.drop / 12), round(3 * s.sg))
    h2 = correction(sqrt(s.so ** 2 + s.tc * 4 ** s.nu / 12), round(3 * s.so))
    h3 = correction(sqrt(2) * s.t1, 2 ** s.nu, 2 ** s.nu)
    return dict(
        C=s.m1 * d * (log2(s.q1) - s.drop),
        once=s.lg_ternary + d * (s.m1 * h1 + gauss(s.gf * s.sg) + s.l1 * gauss(s.sg) + gauss(s.gk * s.sg)),
        partner=d * (s.m2 * h2 + s.l2 * gauss(s.so)),
        share=d * gauss(s.gx * s.sg) if s.K > 2 else 0,
        c=s.m2 * d * (log2(s.q2) - s.nu),
        other=s.m2 * d * h3,
        masked=s.N3 * (log2(s.q3) - 5),
        opening=d * (gauss(sqrt(2) * s.tx) + s.l2 * gauss(sqrt(2) * s.t1)),
        hints=(h1, h2, h3))


def totals(s, k):
    """Bits of a proof, of an answer without its inner edges, of the closing proof and of all the verifier reads."""
    p = parts(s)
    proof = p['once'] + (k - 1) * p['partner'] + (k - 2) * p['share']
    close = k * proof + k * (k - 1) // 2 * (p['c'] + p['other'] + p['opening'])
    return proof, proof + (k - 1) * (p['c'] + p['masked']), close, close + k * (p['C'] + DIGEST)


def gates(s, security):
    """AND gates that open C in a Boolean circuit whose verifier draws challenges after the witness is committed."""
    wide = [(d, 5), (s.l1 * d, 5), (s.m1 * d, 10)]  # coefficients and bits of f, r and C - bf - Ar
    combinations = ceil(security / log2(s.q1))
    # A witness bit adds a public constant to a sum. Half its bits are ones, and a full adder removes one bit.
    linear = combinations * sum(n * b for n, b in wide) * log2(s.q1) / 2
    # A square of b bits has b(b-1)/2 products, and these and its b diagonal bits are added up.
    norms = sum(n * b * b for n, b in wide)
    # f_i = x_i - g0 t_i, with x_i made of two earlier carries.
    value = sum((bin(s.g0).count('1') + 2) * (t.bit_length() + 6) for t in carries(s.g0, s.a)[1])
    return combinations, linear, norms, value


if __name__ == '__main__':
    kB = lambda bits: '%.1f' % (bits / 8000)
    for name in SETS:
        print(name)
        s = Scheme(name, 2)
        p = parts(s)
        print('  C %s kB; advert' % kB(p['C']),
              ', '.join('%s kB at degree %d' % (kB(p['C'] + 8 * i.key_bytes()), i.d) for i in INNER[name]))
        for k in (2, 5, 16):
            s = Scheme(name, k)
            p = parts(s)
            proof, rest, close, reads = totals(s, k)
            print('  k %d: answer' % k, ', '.join('%s kB at degree %d' % (kB(rest + (k - 1) * 8 * sum(i.message_bytes())), i.d)
                                                  for i in INNER[name]))
            print('    closing proof %s kB, verifier reads %s kB, or %s kB per party' % (kB(close), kB(reads), kB(reads / k)))
            print('    proof %s kB; per partner: fresh commitment %s kB, masked input %s kB;' % (kB(proof), kB(p['c']), kB(p['masked'])),
                  'correction bits per coefficient: W %.2f, W_j %.2f, second commitment %.2f' % p['hints'])
        s, i = Scheme(name, 16), INNER[name][1]
        print('  K 16 for every k, degree %d:' % i.d, '; '.join(
            'k %d: answer %s kB, verifier reads %s kB' % (k, kB(totals(s, k)[1] + (k - 1) * 8 * sum(i.message_bytes())), kB(totals(s, k)[3]))
            for k in (2, 5)))
        setup = lambda s, i: ((i.t + 1) * i.k * i.n * log2(i.q) + d * s.m1 * (1 + s.l1) * log2(s.q1)
                              + d * s.m2 * (1 + s.l2) * log2(s.q2) + s.N3 * s.k3 * log2(s.q3))
        print('  setup string at K = 2, 5, 16:', '; '.join(
            ', '.join(kB(setup(Scheme(name, K), i)) for K in (2, 5, 16)) + ' kB at degree %d' % i.d for i in INNER[name]))
        call, security = 7 * 8 * 6 * 31, {'smaller': 128, 'larger': 256}[name]  # rounds, G functions, additions, carries
        n, *g = gates(Scheme(name, 2), security)
        print('  opening C at error 2^-%d: %d combinations; AND gates: linear %d, norms %d, value map %d;' % (security, n, *g),
              '%.0f BLAKE3 calls of %d gates' % (sum(g) / call, call))
    print('set, degree of the inner edge, k, bytes of the advert, bytes of the answer; K = k, or 5 for k = 3 and 4')
    for name in SETS:
        for i in INNER[name]:
            for k in range(2, 17):
                s = Scheme(name, 5 if k in (3, 4) else k)
                print('%s %d %d %.0f %.0f' % (name, i.d, k, parts(s)['C'] / 8 + i.key_bytes(),
                                              totals(s, k)[1] / 8 + (k - 1) * sum(i.message_bytes())))
