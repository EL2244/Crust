#!/usr/bin/env python3
"""Theorem 2 in numbers (D.4), at h = 2^20 adverts and E = Q = 2^64. Every value is a logarithm to base 2.

The statistical terms of (b) leave out sampler error. For the lattice terms, a quantum attacker's advantage at
block size b is taken to be its running time divided by 2^(0.265 b), and time is counted in multiplications.
A half or an oracle query costs 2^24 if the reduction has a second oracle, and q_H + E times as much if it evaluates
a 2(q_H + E)-wise independent function. A real pass of the inner edge costs t(2 + l^2)n^2 + 2^24."""
from math import e, log2, pi
import numpy as np
from scipy.optimize import brentq
from scheme import LOG_DELTA, SETS, Scheme, d
from inner import INNER, blocks, edge
from lattice_size import core_svp

H, E, WORK, add = edge.KEYS, edge.HALVES, 24, edge.log2_sum
ZETA = np.exp(1j * pi * (2 * np.arange(d) + 1) / d)


def eps_o(s):
    w = 2 * s.eta ** 2
    eps2 = add(log2(2 * d) - 2 * pi * pi * w * (1 - (2 + s.tc / s.Gam ** 2) / 6) * log2(e),
               2 * (log2(2 * d) - pi * pi * w * log2(e)))
    return log2(s.l2 + s.m2) / 2 + eps2


def eps_x(s):
    """The signed monomials u have |u/g| = |1/g|, and every other u has |u/g|^2 >= |u|^2 / max|g(zeta)|^2."""
    gz = abs(np.polyval(s.g[::-1], ZETA)) ** 2
    unit = log2(2 * d) - pi * pi * s.tx ** 2 * (1 / gz).mean() * log2(e)
    b = log2(2 * d) - pi * pi * s.tx ** 2 / gz.max() * log2(e)
    return add(unit, 2 * b)


def statistical(s, i):
    """The terms at q_H = 0, and the factor of q_H."""
    t = i.terms()
    xi = (H + i.mbar() + i.nu()) / 2
    terms = {'rejection': log2(140) + E + add(-s.t ** 2 / 2 * log2(e), log2(3) + H + s.log_dT),
             'reprogramming': 15 + E + 12 + E - 282,
             'stopping': 2 + add(H + edge.DELTA_K, 3 + E + xi, -130),
             'Theorem 1': add(t['eps2'], t['deltaK'], t['query'] + E, t['rest']),
             'Lemma D1': 1 + (E + log2(s.n3 + 2 * s.N3)) / 2 - 2 * pi * pi * s.eta1 ** 2 * log2(e),
             'eps_o': E / 2 + eps_o(s), 'eps_X': E / 2 + eps_x(s)}
    return terms, add(15 + E - 282, t['query'], 5 + xi)


def instances(s, i):
    """Name, loss, time spent on real passes and block size of the five Module-LWE instances."""
    key, session = blocks(i)
    passes, none = i.budget() + add(log2(i.t * (2 + i.l ** 2) * i.n ** 2), WORK), -1000
    return [('inner key', log2((4 * H + 7) * i.l * i.k) + H, none, key),
            ('inner session', i.loss(), passes, session),
            ('early commitment', log2(3) + H, log2(3) + passes, s.block(0)),
            ('fresh commitment', E, none, s.block(1)), ('masked input', E, none, s.block(2))]


for name, tests in (('smaller', 132.2), ('larger', 261.4)):  # log2 |C|, the least values in balance.out
    print('%s set: balance reaches 1 at %.1f quantum or %.1f classical queries' % (name, (tests - 3) / 2, tests))
    s = Scheme(name, 2)
    print('  eps_o %.1f, eps_X %.1f' % (eps_o(s), eps_x(s)))
    for i in INNER[name]:
        for K in (2, 5, 16):
            s = Scheme(name, K)
            terms, per_query = statistical(s, i)
            total, rows = add(*terms.values()), instances(s, i)
            print('  inner edge of degree %d, K = %d' % (i.d, K))
            print('    statistical terms %.1f:' % total, ', '.join('%s %.1f' % x for x in terms.items()) +
                  '; per query %.1f' % per_query)
            print('    loss, passes, cost:', ', '.join('%s %.1f %s %.1f' % (n, l, '%.1f' % p if p > 0 else '-', core_svp(b, True))
                                                     for n, l, p, b in rows))
            for title, power in (('with a second oracle', 1), ('with an independent function', 2)):
                each = lambda x: [l + add(p, power * add(x, E) + WORK) - core_svp(b, True) for _, l, p, b in rows]
                bound = lambda x: add(total, per_query + x, *each(x))
                key = log2(2 * i.l * i.k) + H - rows[0][1] + each(0)[0]  # (c) has the key instance in 2 eps_stop only
                print('    %s: lattice terms of (c) %.1f; of (b) %.1f, led by the %s;' 
                      % (title, add(key, each(0)[2]), add(*each(0)), rows[np.argmax(each(0))][0]),
                      'no guarantee' if bound(0) >= 0 else 'the bound reaches 1 at %.1f queries' % brentq(bound, 0, 400))
            shown = []  # the advantage taken as the square root of time over cost
            for power in (1, 2):
                each = lambda x: [l + (add(p, power * add(x, E) + WORK) - core_svp(b, True)) / 2 for _, l, p, b in rows]
                bound = lambda x: add(total, per_query + x, *each(x))
                shown.append('%.1f, ' % add(*each(0)) + ('no guarantee' if bound(0) >= 0 else 'reaches 1 at %.1f' % brentq(bound, 0, 400)))
            print('    square-root model, lattice terms of (b): with a second oracle %s; with an independent function %s' % tuple(shown))
keys, digests = log2(13) + H + 3, log2(7)  # 13 h eps_prf at 8 q^2 / 2^bits, and 7 eps_cr at q^3 / 2^bits
print('256-bit keys and digests: terms reach 1 at %.1f and %.1f queries; for 140.7 they need %.0f and %.0f bits'
      % ((256 - keys) / 2, (256 - digests) / 3, keys + 2 * 140.7, digests + 3 * 140.7))
print('a chosen seed for the setup: 2 delta (q + 1) reaches 1 at %.1f, 16 delta (q + 1)^2 at %.1f' % (-LOG_DELTA - 1, (-LOG_DELTA - 4) / 2))
