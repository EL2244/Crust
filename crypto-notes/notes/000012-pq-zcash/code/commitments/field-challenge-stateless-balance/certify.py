#!/usr/bin/env python3
"""The constants of Section F.2, the side conditions and the constants of the opening theorem, in ball arithmetic.

Counts of points are exact integers. Every printed figure is rounded to the safe side, and a condition is reported
as holding only if it holds for every point of the balls. The polynomials pi_i and the values t_i of Lemma B4 come
from parameters.py. Any choice is allowed, so these floating-point numbers are read as exact, with leading
coefficients 1."""
from fractions import Fraction
from math import isqrt, prod

from flint import acb, acb_mat, arb, ctx, fmpz_poly

import parameters
from core import adjugate, conj, ints, mul
from kernel import ball, factor, ripple
from sets import LISTED, MBAR, PASSES, Q, SETS, SIGMA, TIES, row_counts

ctx.prec = 256
two, pi, ETA0 = arb(2), arb.pi(), arb(2) ** -15


def lg(x):
    return x.log() / arb.const_log2()


def up(x, digits=1):
    return float((x * 10 ** digits).upper().ceil().mid()) / 10 ** digits


def down(x, digits=1):
    return -up(-x, digits)


def points(d, r2):
    """The number of points of Z^d with squared norm at most r2; d is a power of two."""
    a = fmpz_poly([2 * (isqrt(j) ** 2 == j) - (j == 0) for j in range(r2 + 1)])
    while d > 1:
        a, d = (a * a).truncate(r2 + 1), d // 2
    return int(sum(a.coeffs()))


def volume(k):
    return pi ** (arb(k) / 2) / (arb(k) / 2 + 1).gamma()


def rk2(k):
    return Fraction(2 * k, k - 1)


def rejection_bound(name, s, types, count):
    """M* of Lemma B4."""
    d, half = s['d'], s['d'] // 2
    _, P, T = parameters.lemma_b4(parameters.SETS[name])
    roots = [acb(arb(2 * i + 1) / d).exp_pi_i() for i in range(half)]  # one of each conjugate pair
    g2 = [abs(sum(c * x ** e for e, c in s['g'].items())) ** 2 for x in roots]
    monic = acb_mat([[ball(float(P[i, j])) if j < i else int(i == j) for j in range(d)] for i in range(d)])
    values = (monic * acb_mat([[x ** j for x in roots] for j in range(d)])).table()
    entries = [([SIGMA ** 2 / ball(s['sz']) ** 2] * half, s['n'], False)]
    for y, c in count.items():
        word = y not in ('key', 'plain')
        entries.append(([arb(SIGMA) ** 2 / types[y][2] ** 2 * (x if word else 1) for x in g2], c, word))
    lg_delta = 192 if s['assets'] or s['digits'] else 128
    out = arb(1)
    for i in range(d):
        t, w = ball(float(T[i])), [abs(v) ** 2 * x for v, x in zip(values[i], g2)]
        logs, rest = arb(d).log() + lg_delta * arb.const_log2(), sum(w) / half * 256 / s['s0']
        for scale, c, word in entries:
            lam = [a * x for a, x in zip(scale, w)]
            assert all(2 * t * x < 1 for x in lam)
            logs -= c * sum((-2 * t * x).log1p() for x in lam)
            if word:
                top = max(x.upper() for x in lam)
                rest += c * d * top / (4 * SIGMA ** 2 * (1 - 2 * t * top))
        e = ripple((rest + logs / t).upper())
        assert e < 1
        out *= (1 + e) / (1 - e)
    return out


def constants(name):
    s = SETS[name]
    d, n, M, K, q, ns = s['d'], s['n'], s['M'], s['K'], arb(Q), s['nstar']
    types = {y: (D, m, sy, ball(b) / 10 ** 4) for y, (D, m, sy, b) in s['types'].items()}
    count, g = row_counts(s, K), [s['g'].get(i, 0) for i in range(d)]
    N, d0, d1 = arb(adjugate(g)[0]), (n + M) * d, d * (1 + n + sum(count.values()))
    a2, b2 = (4, rk2(17)) if ns == 17 else (rk2(4), rk2(9))
    tau, B, sz, sf = ball(a2 * s['tau2']).sqrt(), ball(b2 * s['B2']).sqrt(), ball(s['sz']), types['key'][3]
    nc = arb(points(d, int(a2 * s['tau2'])))
    c = dict(n1=nc * (d0 + 1) / (2 * d))
    zero = (4 * pi * arb.const_e() * B ** 2 / d0) ** (d0 // 2) * sz ** (n * d) * sf ** (M * d) \
        * (1 + ripple((d0 / (B * sz.min(q * sf)) ** 2).upper())) ** d0
    prime = 2 * (1 + (8 / q).sqrt() * B * sz) ** (n * d) * ((1 + (8 * q).sqrt() * B * sf) / q.sqrt()) ** (M * d)
    c['A'] = zero + prime
    c['two'] = c['n1'] ** 2 * prod((volume(d) * (4 * tau * types[y][3] + d / (2 * q.sqrt())) ** d) ** count[y]
                                   for y in ('word', 'plain') if y in count)
    radius = B * sf + d * tau * arb(M).sqrt() / (2 * types['key'][0]) + arb(M * d).sqrt() / (2 * q)
    c['op'] = nc * (zero * two ** -(d0 // 2) + prime + volume(M * d) * radius ** (M * d))
    c['W'] = (1 + arb(8).sqrt()) ** d0 * ((2 * pi).sqrt() * sz) ** -(n * d) + two ** -d0
    c['tie'] = (nc / (2 * d)) ** 3 / (6 * N ** (2 * TIES - 2)) if 'list' in types else arb(0)
    most, total = (max(2 * ns - 2, K + LISTED - 1), 2 * ns + K + LISTED) if s['assets'] else (ns - 1, ns + 1)
    c['classical'], c['quantum'] = c['two'].max(most / N).max(c['tie']), c['two'] + total / N
    c['forge'] = (ns - 1) / N
    c['M'] = rejection_bound(name, s, types, count)
    c['M table'] = c['M'] * (4 * d * ETA0).exp() * (1 + two ** -100)
    c['bind'], c['slope'] = 4 * tau * types['pad'][3].max(types['word'][3]), 2 * tau * B * sz
    gram = [Fraction(256 * int(x), s['s0']) for x in mul(ints([g]), conj(ints(g)))[0]]
    c['C'] = 1 / prod(1 + ripple(b) for b, _, _ in factor(gram))
    clip = 2 * d * arb(-128).exp()
    c['holds'] = all([
        two.sqrt() * B * sf < 1, 1 <= tau, tau < q.sqrt(), c['slope'] < q, c['bind'] < 1,          # Section B.3
        types['key'][2] <= q * sf,                                                                # Lemma B5
        2 * B - arb(M * d).sqrt() / (2 * types['key'][1] * sf) >= 2 * arb(d0).sqrt(),
        d1 <= 5400, c['M table'] <= MBAR,                                                         # Lemma B3
        PASSES * ((clip + two ** -d1) / MBAR + clip) / (1 - clip) < two ** -163,                  # Lemma B6
        'list' not in types or types['list'][3] < .25,
        arb(s['B2']).sqrt() * sf + 1 / arb(2 * types['key'][1]) <= .5,                            # ranges of hints
        *[types[y][3] + 1 / arb(2 * types[y][1]) <= .5 for y in count if y != 'key']])
    return c


def opening_theorem(c):
    """The constants of the opening theorem against Theorems 1 to 6."""
    one, both = [c[y] for y in c if 'assets' not in y], [c[y] for y in c if 'assets' in y]
    below = lambda sets, f, e: all(f(y) <= two ** ball(e) for y in sets)
    return dict(
        setup=below(one + both, lambda y: two ** -133 + y['A'], '-130'),
        classical=below(one, lambda y: y['classical'], '-129.2') and below(both, lambda y: y['classical'], '-128.2'),
        quantum=below(one[:3], lambda y: y['quantum'], '-128.9') and below(both, lambda y: y['quantum'], '-127.4'),
        requests=two ** -128 + two ** -163 <= two ** ball('-127.9'),
        sparse=below(one + both, lambda y: y['A'], '-131'),
        collisions=below(one + both, lambda y: 3 * (two ** -256 + y['W']), '-254'),
        opening=below(one + both, lambda y: y['op'], '-938'),
        forgery=below(one + both, lambda y: y['forge'], '-129.2'))


if __name__ == '__main__':
    found = {}
    for name in SETS:
        c = found[name] = constants(name)
        print('set %s: lg n1 %.1f, lg dA %.1f, lg d2 %.1f, lg dop %.0f, M* %.1f, classical %.1f, quantum %s'
              % (name, up(lg(c['n1'])), up(lg(c['A'])), up(lg(c['two'])), up(lg(c['op']), 0), up(c['M']),
                 up(lg(c['classical'])), 'none' if c['tie'] != 0 else '%.1f' % up(lg(c['quantum']))))
        print('  lg eW %.0f, M* with table error %.2f, 4 tau beta %.4f, lg 2 tau Bz %.2f%s; conditions hold: %s'
              % (up(lg(c['W']), 0), up(c['M table'], 2), up(c['bind'], 4), up(lg(c['slope']), 2),
                 ', lg tie %.0f' % up(lg(c['tie']), 0) if c['tie'] != 0 else '', c['holds']))
        print('  32 C >= %.3f; lg of the failure rate (1 - C r)^T at r = 0.45, 0.48, 0.6:' % down(c['C'], 3),
              ', '.join('%.0f' % up(PASSES * lg(1 - c['C'] / MBAR * ball(r)), 0) for r in ('0.45', '0.48', '0.6')))
    print('constants of the opening theorem:', ', '.join('%s %s' % x for x in opening_theorem(found).items()))
