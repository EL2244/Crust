#!/usr/bin/env python3
"""lg of the classical work at which a bound reaches 1/2 and 2^-20, for ideal oracles.

kappa is Theorem K's bound, with the largest term over the rounds of all listed sizes of block. The ledger's
bound is that of Theorems C and A on set W, with kappa put in. T counts all work, and Q = Q' = T. With a scan
cost c, the reader spends c steps on each logged query, so T = (1 + c) Q + 2^73.
"""

import os, sys
from math import log2
import shape

sys.path.insert(0, os.path.join(shape.HERE, '..', '..', 'shared', 'flat-counts'))
from payment_proof import bits, terms

W = dict(
    ep=[119.4, 125, 119.7, 120.7, 116.5, 113.1, 110.9],
    l=63488,
    b=[18] * 6 + [20],
    d=[472] * 7,
    K=[1] * 7,
    om=480,
    nb=512,
    kap=134,
    nm=254,
)
K = shape.plain([key for _, key in shape.KEYS] + list(shape.OTHERS))
CHAIN = [s for _, key in shape.KEYS for s in shape.chain(key)]
time = lambda q, c: log2(2.0**q * (1 + c) + 2.0**73)


def ledger(kappa, c):
    def f(q, _):
        t = time(q, c)
        per_round, _, rest = terms(t, W, 0)
        return kappa(q, t) + 2.0**q * max(per_round) + rest

    return f


two = lambda f: '%.2f; %.2f' % (bits(W, 0.5, f), bits(W, 2.0**-20, f))
worst = lambda shapes, wh, *how: lambda q, t: max(s.kappa(q, t, wh, *how) for s in shapes)
print('R on set W:', two(ledger(lambda q, t: 2.0 ** (q - 134), 0)))
for name, shapes in (('K', K), ('chain', CHAIN)):
    for whole in (False, True):
        print('## %s, Get on %s' % (name, 'the whole matrix' if whole else 'the rows of the layout'))
        for wh in (254.6, 254, 252, 239.5):
            k = worst(shapes, wh, whole)
            print(
                '  lg W_h %.1f: kappa %s | ledger %s | scan cost 1: %s | 3: %s'
                % (wh, two(lambda q, _: k(q, q)), two(ledger(k, 0)), two(ledger(k, 1)), two(ledger(k, 3)))
            )
        k = worst(shapes, 254.6, whole, False)
        print('  kappa without the term J, lg W_h 254.6:', two(lambda q, _: k(q, q)))
        lo, hi = 230, 270
        while hi - lo > 0.01:
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if ledger(worst(shapes, mid, whole), 0)(120, 0) <= 0.5 else (mid, hi)
        print('  least lg W_h at which the ledger keeps 120 bits: %.1f' % hi)
