#!/usr/bin/env python3
"""Constants, side conditions, byte counts, hash calls and pass rates of the parameter sets, in floating point.
certify.py evaluates the constants and conditions again in ball arithmetic.

A row type is (D, m, s_y, bound); the bound is s_f for key rows and a Euclidean norm for the others,
except list rows, where it is a max norm."""
import os
import sys
from functools import lru_cache
from math import e, exp, isqrt, lgamma, log, log2, pi, sqrt

import numpy as np
from scipy.special import ndtr

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
import lattice_size

import sets
from sets import LISTED, MBAR, Q, SIGMA, TIES

ETA0 = 2.0 ** -15


def make(s):
    """A set of sets.py with entries in floating point, and the numbers of rows at a full roster."""
    types = {t: (D, m, sy, float(b) * 1e-4) for t, (D, m, sy, b) in s['types'].items()}
    count = sets.row_counts(s, s['K'])
    return dict(K=s['K'], d=s['d'], n=s['n'], M=s['M'], nstar=s['nstar'], g=s['g'], s02=s['s0'] / 256,
                sz=float(s['sz']), tau2=s['tau2'], B2=s['B2'], key=types['key'], word=types['word'],
                plain=types.get('plain'), pad=types['pad'], lst=types.get('list'), nword=count['word'],
                npad=count['pad'], nlist=count.get('list', 0), assets=s['assets'], digits=s['digits'], q=Q,
                sig_s=SIGMA)


SETS = {name: make(s) for name, s in sets.SETS.items()}


def rk(k):
    return sqrt(2 * k / (k - 1))


def lg_vol(k):
    return (k / 2 * log(pi) - lgamma(k / 2 + 1)) / log(2)


def lg_sum(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


def tail(b):
    """e(b) = 2 sum_j exp(-2 pi^2 j^2 / b^2)."""
    b = np.asarray(b, float)
    return 2 * sum(np.exp(-2 * pi ** 2 * j * j / b ** 2) for j in range(1, 9))


@lru_cache(None)
def lg_counts(d, top=4096):
    """log2 of the number of points of Z^d with squared norm at most r, for r < top; d is a power of two."""
    x = exp(-d / top)
    a = np.zeros(top)
    a[0] = 1
    for j in range(1, isqrt(top - 1) + 1):
        a[j * j] = 2 * x ** (j * j)
    shift = 0.0
    while d > 1:
        a = np.convolve(a, a)[:top]
        s = a.max()
        a, shift, d = a / s, 2 * shift + log2(s), d // 2
    a = a * x ** -np.arange(top, dtype=float)
    return np.log2(np.cumsum(a)) + shift


def places(p):
    d = p['d']
    roots = np.exp(1j * pi * (2 * np.arange(d) + 1) / d)
    return roots, np.abs(sum(c * roots ** k for k, c in p['g'].items())) ** 2


def rows(p):
    """(type, count, is a word row) for the rows of a full roster."""
    out = [(p['key'], p['M'], False), (p['word'], p['nword'], True), (p['pad'], p['npad'], True)]
    if p['plain']:
        out.append((p['plain'], 1, False))
    if p['lst']:
        out.append((p['lst'], p['nlist'], True))
    return out


def lemma_b4(p):
    """The bound M* on the rejection constant, the monic polynomials that are optimal for the mean spectrum, and
    the best values t_i."""
    d = p['d']
    roots, g2 = places(p)
    lg_dt = 192 if p['assets'] or p['digits'] else 128
    ent = [(p['sig_s'] ** 2 / p['sz'] ** 2 * np.ones(d), p['n'], False)]
    ent += [(SIGMA ** 2 / t[2] ** 2 * (g2 if w else np.ones(d)), c, w) for t, c, w in rows(p)]
    mean = g2 * (1 / p['s02'] + d * sum(c * a * (1 + w / (12 * SIGMA ** 2)) for a, c, w in ent))
    V = roots[None, :] ** np.arange(d)[:, None]
    L = np.linalg.cholesky(((V * mean) @ V.conj().T).real / d)
    P = np.linalg.inv(L) * np.diag(L)[:, None]
    h = d // 2
    w = (np.abs(P @ V) ** 2 * g2)[:, :h]
    lam = [(w * a[:h], c, wd) for a, c, wd in ent]
    top = np.max([l.max(1) for l, c, wd in lam], 0)

    def bound(u):
        t = u / (2 * top)
        v = log(d) + lg_dt * log(2) - sum(c * np.log1p(-2 * t[:, None] * l).sum(1) for l, c, wd in lam)
        return v / t + sum(c * d / (4 * SIGMA ** 2) * l.max(1) / (1 - 2 * t * l.max(1)) for l, c, wd in lam if wd)

    lo, hi = np.zeros(d), np.ones(d)
    for _ in range(22):
        a, b = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        left = bound(a) < bound(b)
        lo, hi = np.where(left, lo, a), np.where(left, b, hi)
    best = bound((lo + hi) / 2)
    eb = tail(np.sqrt(best + w.mean(1) / p['s02']))
    value = float(np.exp(np.sum(np.log((1 + eb) / (1 - eb))))) if eb.max() < 1 else float('inf')
    return value, P, (lo + hi) / (4 * top)


def m_star(p):
    return lemma_b4(p)[0]


def hint_bits(p, t):
    """Entropy of one hint coefficient given the fractional part that the verifier knows."""
    s = t[1] * sqrt((t[2] / p['q']) ** 2 + p['d'] * p['s02'] / (12 * t[0] ** 2))
    f = (np.arange(256) + .5) / 256 - .5
    j = np.arange(-12, 13)[:, None]
    pr = np.maximum(ndtr((j + .5 - f) / s) - ndtr((j - .5 - f) / s), 1e-300)
    return float(-(pr * np.log2(pr)).sum(0).mean())


def sizes(p, k):
    """Advert and total bytes a party that the verifier reads at roster size k, as entropies."""
    d = p['d']
    wb = float(np.log2(places(p)[1]).sum() / 2)
    fixed = [(p['key'], p['M']), (p['word'], p['nword'])] + ([(p['plain'], 1)] if p['plain'] else [])
    adv = sum(c * d * log2(t[0]) for t, c in fixed) + (p['nword'] + 1) * wb + (600 if p['assets'] else 568) + 256
    gauss = lambda s: log2(s * sqrt(2 * pi * e))
    tot = adv + d * gauss(sqrt(p['s02'])) + p['n'] * d * gauss(p['sz']) + sum(c * d * hint_bits(p, t) for t, c in fixed)
    row = lambda t: d * (log2(t[0]) + hint_bits(p, t))
    if k == 2:
        tot += row(p['pad']) + wb
    elif not p['lst'] or k <= 3:
        tot += (k - 1) * (2 * row(p['pad']) + 1.5 * wb) + wb
    elif not p['digits']:
        tot += (k - 1) * (2 * row(p['lst']) + 1.5 * wb) + wb + TIES * (row(p['pad']) + wb)
    else:
        tot += -(-3 * (k - 1) // 2) * row(p['lst']) + (k - 1) * 1.25 * wb + wb / 2 + (TIES + 2) * (row(p['pad']) + wb)
    if p['assets']:
        tot += row(p['pad']) + wb
    return adv / 8, tot / 8


def bounds(p, smooth=False):
    d, n, M, q, sz, sf = p['d'], p['n'], p['M'], p['q'], p['sz'], p['key'][3]
    d0 = (n + M) * d
    a, b = (2, rk(17)) if p['nstar'] == 17 else (rk(4), rk(9))
    t1, B1 = a * sqrt(p['tau2']), b * sqrt(p['B2'])
    cnt = lg_counts(d)
    nc = float(np.interp(t1 * t1, np.arange(len(cnt)), cnt)) if smooth else float(cnt[int(t1 * t1 + 1e-9)])
    n1 = nc + log2((d0 + 1) / (2 * d))
    vs = B1 * min(sz, q * sf) / sqrt(d0)
    dz = d0 / 2 * log2(4 * pi * e * B1 ** 2 / d0) + n * d * log2(sz) + M * d * log2(sf) + d0 * log2(1 + tail(1 / vs))
    dp = 1 + n * d * log2(1 + sqrt(8 / q) * B1 * sz) + M * d * (log2(1 + sqrt(8 * q) * B1 * sf) - log2(q) / 2)
    t2 = [(p['word'], p['nword'])] + ([(p['plain'], 1)] if p['plain'] else [])
    d2 = 2 * n1 + sum(c * (lg_vol(d) + d * log2(4 * t1 * t[3] + d / (2 * sqrt(q)))) for t, c in t2)
    rad = B1 * sf + d * t1 * sqrt(M) / (2 * p['key'][0]) + sqrt(M * d) / (2 * q)
    dop = nc + lg_sum(dz - d0 / 2, dp, lg_vol(M * d) + M * d * log2(rad))
    lgN = float(np.log2(places(p)[1]).sum() / 2)
    ns, K = p['nstar'], p['K']
    if p['assets']:
        mx, sm = max(2 * ns - 2, K + LISTED - 1), 2 * ns + K + LISTED
    else:
        mx, sm = ns - 1, ns + 1
    tie = 3 * (nc - log2(2 * d)) - log2(6) - 8 * lgN if p['lst'] else None
    d1 = d * (1 + n + sum(c for t, c, w in rows(p)))
    hint_room = [t[3] + 1 / (2 * t[1]) <= .5 for t, c, w in rows(p)[1:]]
    hint_room += [sqrt(p['B2']) * sf + 1 / (2 * p['key'][1]) <= .5]
    ok = dict(sparse=sqrt(2) * B1 * sf < 1, unit=1 <= t1 < sqrt(q), slope=2 * t1 * B1 * sz < q,
              entropy=p['key'][2] <= q * sf and 2 * B1 - sqrt(M * d) / (2 * p['key'][1] * sf) >= 2 * sqrt(d0),
              dimension=d1 <= 5400, ranges=all(hint_room), lists=not p['lst'] or p['lst'][3] < .25)
    return dict(lgN=lgN, n1=n1, dA=lg_sum(dz, dp), d2=d2, dop=dop, tie=tie, ok=ok,
                bind=4 * t1 * max(p['pad'][3], p['word'][3]), slope=log2(2 * t1 * B1 * sz),
                eW=lg_sum(d0 * log2(1 + sqrt(8)) - n * d * log2(sqrt(2 * pi) * sz), -d0),
                bits=(-max(d2, log2(mx) - lgN, tie or -1e9), -lg_sum(d2, log2(sm) - lgN)))


def pass_rate(p, keys=200, draws=100, seed=1):
    """Share of ideal responses that pass the norm checks at a full roster, over fresh rows.
    Rounding errors of rows are uniform; wide Gaussians are continuous."""
    rng = np.random.default_rng(seed)
    d = p['d']
    tw = np.exp(1j * pi * np.arange(d) / d)
    xs = np.arange(-40, 41)
    pr = np.exp(-xs ** 2 / (2 * p['s02']))
    rates = []
    for _ in range(keys):
        z0 = rng.choice(xs, (draws, d), p=pr / pr.sum())
        good = (z0 ** 2).sum(1) <= p['tau2']
        Z = np.fft.fft(z0 * tw)
        for i, (t, c, w) in enumerate(rows(p)):
            r = np.fft.fft(rng.uniform(-.5, .5, (c, d)) / t[0] * tw)
            f = (np.fft.ifft(Z[:, None, :] * r[None]) / tw).real
            f += rng.normal(0, t[2] / p['q'], f.shape) + rng.uniform(-.5, .5, f.shape) / t[1]
            if i == 0:
                good &= rng.chisquare(p['n'] * d, draws) + (f ** 2).sum((1, 2)) / t[3] ** 2 <= p['B2']
            elif t is p['lst']:
                good &= np.abs(f).max((1, 2)) <= t[3]
            else:
                good &= ((f ** 2).sum(2) <= t[3] ** 2).all(1)
        rates.append(good.mean())
    return float(np.mean(rates))


def partner_bytes(p):
    """Bytes that one more partner adds, and the fixed bytes of ties and late rows."""
    wb = float(np.log2(places(p)[1]).sum() / 16)
    row = lambda t: p['d'] * (log2(t[0]) + hint_bits(p, t)) / 8
    out = {'partner, precise rows': 2 * row(p['pad']) + 1.5 * wb}
    if p['lst']:
        out['partner, list rows'] = 2 * row(p['lst']) + 1.5 * wb
        out['ties'] = TIES * (row(p['pad']) + wb)
    if p['digits']:
        out['partner, digits'] = 1.5 * row(p['lst']) + 1.25 * wb
        out['late rows'] = 2 * (row(p['pad']) + wb)
    return out


def expansion(p):
    """Vectors that the verifier expands for one party at a full roster, kB of one vector, and kB of A."""
    one = p['n'] * p['d'] * log2(p['q']) / 8000
    return sum(c for t, c, w in rows(p)[1:]), one, p['M'] * one


def hash_calls(p):
    """Calls of 64 bytes that a verifier makes for one party at a full roster, if the advert is hashed once."""
    bits = lambda t, j: p['d'] * log2(t[j]) / 512
    fixed = [(t, c) for t, c, w in rows(p) if t is not p['pad'] and t is not p['lst']]
    parts = dict(vector=expansion(p)[1] * 1000 / 64, advert=sizes(p, 2)[0] / 64,
                 W=sum(c * bits(t, 1) for t, c in fixed), row=bits(p['pad'], 0) + bits(p['pad'], 1), end=2)
    outside = parts['advert'] + parts['W'] + p['npad'] * parts['row'] + (p['K'] - 1) * parts['end']
    return parts, outside + expansion(p)[0] * parts['vector'], outside


def lwe_block(dim, q, sig_s=SIGMA):
    """BKZ block size by the primal core-SVP estimate, with the secret scaled to the width of the noise."""
    return lattice_size.lwe_block(dim, 2 * dim, q * sig_s / SIGMA, sig_s)


def report(name, p):
    b, ms = bounds(p), m_star(p)
    print('set', name)
    print('  lg N %.2f  lg n1 %.2f  lg dA %.2f  lg d2 %.2f  lg dop %.0f  lg eW %.0f' %
          (b['lgN'], b['n1'], b['dA'], b['d2'], np.ceil(b['dop']), np.ceil(b['eW'])),
          '' if b['tie'] is None else ' lg tie %.1f' % b['tie'])
    print('  M* %.2f  with table error %.2f  4 tau beta %.4f  lg 2 tau Bz %.2f  bits %.2f classical' %
          (ms, ms * exp(4 * p['d'] * ETA0), b['bind'], b['slope'], b['bits'][0])
          + ('' if p['lst'] else ', %.2f quantum' % b['bits'][1]))
    print('  conditions hold:', all(b['ok'].values()) and b['bind'] < 1 and ms * exp(4 * p['d'] * ETA0) < MBAR
          and lg_sum(-133, b['dA']) < -130)
    print('  advert %.0f B; totals' % sizes(p, 2)[0],
          ', '.join('k=%d %.0f' % (k, sizes(p, k)[1]) for k in sorted({2, min(3, p['K']), p['K']})))
    print('  bytes of a row with its hints', ' '.join('%.1f' % (p['d'] * (log2(t[0]) + hint_bits(p, t)) / 8)
                                                      for t, c, w in rows(p)))
    print('  hint bits', ' '.join('%.2f' % hint_bits(p, t) for t, c, w in rows(p)),
          ' pass rate %.2f' % pass_rate(p))


if __name__ == '__main__':
    for name, p in SETS.items():
        report(name, p)
        print('  bytes:', ', '.join('%s %.0f' % x for x in partner_bytes(p).items()))
        print('  proof for the rows of the advert %.0f B;' % (sizes(p, 2)[1] - sizes(p, 2)[0] - (1 + p['assets']) * (
            p['d'] * (log2(p['pad'][0]) + hint_bits(p, p['pad'])) + bounds(p)['lgN']) / 8),
              '%d vectors of %.2f kB, matrix A %.0f kB' % expansion(p))
        if name in ('2', '5'):
            parts, inside, outside = hash_calls(p)
            print('  hash calls:', ', '.join('%s %.1f' % x for x in parts.items()) + ';',
                  'total %.0f, or %.0f without the vectors' % (inside, outside))
    for dim, q, s in ((1152, Q, SIGMA), (1152, 1.001 * Q, SIGMA), (1088, Q, SIGMA), (1024, Q, SIGMA),
                      (1408, Q, 1), (1344, Q, 1), (1280, Q, 1)):
        print('Module-LWE, dimension %d, modulus %.3f q, secret width %d:' % (dim, q / Q, s),
              'block size %d, against 624 for ML-DSA-65' % lwe_block(dim, q, s))
