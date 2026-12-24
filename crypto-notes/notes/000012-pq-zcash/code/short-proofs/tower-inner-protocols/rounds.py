#!/usr/bin/env python3
"""Rounds of the four inner protocols: degrees, grinding, round errors, and the
number of queries at which the bound of Theorem 5, and Lean's variants of it, reach 1.

A schedule is a list of rounds (kind, field elements sent, challenges, degree).
Degree None marks a round of the opening test, whose error is computed in
../folded-tower-openings/level_bits.py or, for the wallet proofs, at the end here.
The shapes of the opening tests are read from ../folded-tower-openings/levels.tsv.
"""
import collections
import math
import os
from fractions import Fraction


def clog2(n):
    return (n - 1).bit_length()


def read_levels():
    """Shapes of the wallet proofs, of the folded levels and of the history proof."""
    here = os.path.dirname(os.path.abspath(__file__))
    wallets, levels, history = {}, collections.defaultdict(list), []
    for line in open(os.path.join(here, '..', 'folded-tower-openings', 'levels.tsv')):
        f = line.split()
        if f[0] == 'leaf':
            k, n, w, rho, A, t, g = map(int, f[2:9])
            wallets[f[1]] = dict(k=k, n=n, w=w, r=rho - 1, A=A, t=t, g=g)
        elif f[0] == 'level':
            _, R, l, n, k, t, g_points, g_folds = map(int, f[2:10])
            levels[f[1]].append(dict(R=R, l=l, n=n, g_points=g_points, g_folds=g_folds))
        elif f[0] == 'history':
            _, k, t, d, g = map(int, f[1:6])
            history.append(dict(k=k, t=t, d=d, g=g))
    return wallets, levels, history


def wallet(k, r):
    """Section 4."""
    s = [('seeds', None, 2 * (r + 1), None)]
    s += [('first coins', None, 8, 8), ('first coins', 0, 8, 8), ('first coins', 0, 3, 3), ('eta', 2, 1, 4)]
    for layer in (3, 2, 1, 0):
        s += [('eq, two bits', 8, 2, 4)] * 6 + [('radix (4,3)', 9, 1, 9)] * 6
        s += [('one factor', 1, 6, 4 if layer == 3 else 1)]
    fold_m = [('radix (5,2)', 8, 1, 8)] + [('radix (4,2)', 6, 1, 6)] * 3
    s += fold_m + [('ring', 16, 8, 2)] + fold_m + [('radix (2,2)', 2, 1, 2), ('b', 3, 1, 3)]
    s += [('radix (4,2)', 6, 1, 6)] * 2
    s += [('zeta', k // 16, 1, k // 16 + r - 1), ('points', Fraction(k + 127, 8), None, None)]
    return s + [('radix (4,2)', 6, 1, 6)] * 5


def end_batching(claims):
    """Step 5 of Sections 5 and 6, up to the folds."""
    return ([('mu', 0, 1, claims)] + [('sum, 2 tables', 2, 1, 2)] * 11
            + [('mu', claims + 1, 1, claims), ('ring', 32, 32, 1)])


def batch(products):
    """Section 5; products lists the length of the inner product in each of the five stages."""
    s = [('first coins', 2, 24, 24)]
    for length in products:
        s += [('eq', 2, 1, 2)] * 10 + [('cross', 2, 1, 2)] * clog2(length) + [('one factor', 1, 1, 1)]
    s += [('sum, 2 tables', 2, 1, 2)] * 11
    for layer in range(24):
        s += [('Laurent', 254 + (layer == 0), 1, 254), ('gamma', 7, 1, 7), ('skip', 381, 1, 381)]
        s += [('sum, 3 tables', 3, 1, 3)] * 18 + [('alpha', 25, 1, 24)]
    return s + end_batching(1) + [('fold', 2, 1, None)] * 7


def block(g):
    """Section 6, for 2^g copies."""
    log_items = 11 + g
    s = [('samples', 37, None, None), ('first coins', 28, 26 + g, 26 + g)]

    def quadratic(count, kind):
        s.extend([(kind, 2, 1, 2)] * count)

    def product_layer(k):
        quadratic(k, 'eq')
        s.append(('line', 2, 1, 1))

    for layer in (3, 2, 1, 0):
        quadratic(26 + g, 'eq')
        s.append(('alpha', 3, 1, 3))
        if layer:
            quadratic(13, 'sum, 2 tables')
        if layer in (0, 3):
            quadratic(2, 'sum, 2 tables')
    s.append(('list', 0, 3, 2 ** log_items))
    for k in range(log_items):
        product_layer(k)
    quadratic(13, 'sum, 2 tables')
    for k in range(4):
        product_layer(log_items + k)
    residuals = 7 + log_items + 5 + 4 + 3
    s += [('merge', 4, 21 + g, g + max(20, residuals))] + [('sum, 3 tables', 3, 1, 3)] * (g + 20)
    s += [('four values', 4, 2, 2)] + [('sum, 2 tables', 2, 1, 2)] * 15 + end_batching(5)
    return s + [('fold', 2, 1, None)] * 7 + [('residuals', 0, 1, 3), ('fold', 2, 1, None)]


def report(name, schedule, fixed, levels=()):
    """Grinding bits are those in fixed, or else the fewest with degree <= 2^(g-4)."""
    kinds = collections.OrderedDict()
    total, worst, grinding = Fraction(0), Fraction(0), []
    for kind, _, _, d in schedule:
        g = fixed[kind] if kind in fixed else clog2(d) + 4
        grinding.append(g)
        if d:
            assert d <= 2 ** (g - 4), (name, kind, d, g)
            total += Fraction(d, 2 ** g)
            worst = max(worst, Fraction(d, 2 ** g))
        kinds[(kind, d, g)] = kinds.get((kind, d, g), 0) + 1
    for i, lv in enumerate(levels):      # samples and folds of the later levels, and the points
        grinding += [lv['g_folds']] * ((lv['R'] + 1) * (i > 0)) + [lv['g_points']]
    if levels:                           # sumcheck on the row sent in the clear
        grinding += [5] * (levels[-1]['l'] - levels[-1]['R'])
    print(name, 'rounds with a degree', sum(1 for x in schedule if x[3]),
          'rounds with the opening', len(grinding),
          'max error 2^-%.2f' % (128 - math.log2(worst)), 'sum 2^-%.2f' % (128 - math.log2(total)),
          'mean tries 2^%.1f' % math.log2(sum(2 ** g for g in grinding)))
    print('   ', ', '.join('%s d%s g%d x%d' % (a, b, c, n) for (a, b, c), n in kinds.items()))


def reaches_one(bound, lo=40.0, hi=140.0):
    """log2 of the number of queries at which bound reaches 1."""
    for _ in range(80):
        mid = (lo + hi) / 2
        if bound(2.0 ** mid) < 1:
            lo = mid
        else:
            hi = mid
    return lo


P = 2.0 ** -256


def theorem5(c, eps, nu):
    return c * (eps + nu + P) + c * c * P / 2


def lean_variant(c, eps, birthday):
    return c * eps + birthday * c * c * P


def log2_binomial(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def main():
    wallets, levels, history = read_levels()
    for name, x in wallets.items():
        report(name, wallet(x['k'], x['r']),
               {'seeds': 0, 'first coins': 8, 'one factor': 6, 'zeta': 13, 'points': x['g']})
    report('batch', batch([2191, 2671, 3618, 4114, 2021]),
           {'one factor': 5, 'fold': levels['batch'][0]['g_folds']}, levels['batch'])
    for g in range(7):
        lv = levels['top%d' % g]
        report('top%d' % g, block(g), {'samples': lv[0]['g_folds'], 'fold': lv[0]['g_folds']}, lv)

    # The history proof: 64-bit words of each message, eight to a step of the transcript.
    words = ([55, 176] + [6] * 27 + ([6] * 16 + [9] * 7 + [18, 15]) * 12 + [6] * 15 + [96] + [6] * 7
             + [256, 4] + [6] * 4 + [192, 4] + [6] * 4 + [385] + [6] * 7)
    steps = sum((w + 7) // 8 for w in words)
    print('history steps', steps, 'calls', steps + 4 + 44 * 18 + 32 * 14 + 24 * 14,
          'largest error of Pi 2^-%.2f' % (192 - 31 - math.log2(33)),
          'mean tries 2^%.1f' % math.log2(sum(2 ** h['g'] for h in history)))

    e132, e140 = 2.0 ** -132, 2.0 ** -140
    formats = ((e132, 2.0 ** -264), (e132, 2.0 ** -252), (e140, 2.0 ** -208))
    print('Theorem 5: wallet, batch, history',
          [round(reaches_one(lambda c: theorem5(c, *f)), 3) for f in formats])
    print('Lean variants: wallet, batch, history',
          [round(reaches_one(lambda c: lean_variant(c, *f)), 3)
           for f in ((e132, 3 / 4), (e132 + 2.0 ** -215, 5 / 6), (e140, 1 / 2))])

    for name, x in wallets.items():
        k, n, w, r, A, t, g = (x[key] for key in ('k', 'n', 'w', 'r', 'A', 't', 'g'))
        assert A >= k + 3 * r
        seeds = (r + 1) * (64 - math.log2(w)) - log2_binomial(n, k + 2 * r + 1) + log2_binomial(A - r - 1, k + r)
        zeta = 128 + 13 - math.log2(k // 16 + r - 1)
        points = g - math.log2(((max(A, k + 127 + r) - 1) / n) ** t + t * 2.0 ** -128)
        print('%s: seeds %.2f zeta %.2f points %.2f' % (name, seeds, zeta, points))


main()
