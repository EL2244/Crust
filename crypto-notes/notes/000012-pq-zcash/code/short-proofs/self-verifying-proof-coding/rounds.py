#!/usr/bin/env python3
"""Exact round errors of a tower of folded Reed-Solomon levels with a clear last row, over a field of 2^192 coins.

usage: rounds.py                      the table of least rounds
       rounds.py SOURCE SHAPE..       every round of the given shapes
A recursive shape is  b,R,1,zk,salt,1+256*gf,k,(kappa,d,t,g)..  with gf ground bits on each fold coin.
An inner shape is  history:  or  service:  then  (fold bits,t,d,g);..  and optionally  :ring bits,fold bits.
A source gives the number of bad coins on a line; the suffix * multiplies it by the rows of the first line.
Bits are rounded down. Coins are ideal."""
import sys
from fractions import Fraction as Fr
from math import isqrt, log2, floor

Q = 1 << 192
cd = lambda a, b: -(-a // b)


def bits(x, places=3):
    x = Fr(x)
    s = x.denominator.bit_length() - x.numerator.bit_length() + 80
    return floor(10 ** places * (s - log2((x.numerator << s) // x.denominator + 1))) / 10 ** places


def lst(n, D, A):
    """Johnson bound on codewords of degree <= D that fit A of n points."""
    return 1 if 2 * A > n + D else n * (A - D) // (A * A - n * D)


def mult(n, k, A, c=2, least=3):
    """Least m >= least with A >= (1 + 1/(c m)) sqrt(n k), or None."""
    if A * A <= n * k:
        return None
    lo, hi = least, 1 << 40
    while lo < hi:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if (c * m * A) ** 2 >= (c * m + 1) ** 2 * n * k else (m + 1, hi)
    return lo


def e_cubic(n, D, A):
    """Johnson range, after 2026/2056."""
    m = mult(n, D, A)
    if m is None:
        return None
    u = 2 * m + 1
    B, H = isqrt(u * u * n // (4 * D)), u * u * n // (12 * D)
    psi = 1 + (2 * D - 1) * (2 * B - 1) + 2 * max(B - 2 * D - 1, 0)
    return (2 * B - 1) * H + Fr(n - D, A - D) * (B + H * psi) + (n - D - 1) * B


def e_closed(n, D, A):
    """The closed bound (8/3) (m + 1/2)^3 n^2 / D."""
    m = mult(n, D, A)
    return m and Fr((2 * m + 1) ** 3 * n * n, 3 * D)


def degrees(n, D, A):
    """Multiplicity and degrees of the interpolating polynomial, closed form."""
    w = mult(n, D, A, least=1)
    if w is None:
        return None
    u = 2 * w + 1
    d1 = isqrt((u * u * n - 1) // (4 * D))
    return w, d1, max(cd(u * u * n, 12 * D), d1, w - 1)


def e_interp(n, D, A):
    """Johnson range, the interpolation count at closed-form degrees."""
    x = degrees(n, D, A)
    if x is None:
        return None
    w, d1, d2 = x
    return 2 * d1 * d2 + d1 * (1 + 4 * D * d2) * (n - D) // (A - D) + d1 * (1 + n - A)


def e_five(n, D, A):
    """Johnson range, leading term (2/3) (m + 1/2)^5 n (n/D)^1.5 a row, after 2026/1463."""
    m = mult(n, D, A, c=1)
    return m and isqrt((2 * m + 1) ** 10 * n ** 5 // (48 ** 2 * D ** 3)) + 1


def e_unique(n, D, A):
    return n if 2 * A >= n + D + 1 else None


def e_seven(n, D, A):
    """(m + 1/2)^7 n^2 / (3 rho^1.5), rho = k/n, after 2025/2051; n past half the distance."""
    k = D + 1
    m = mult(n, k, A)
    return e_unique(n, D, A) or (m and isqrt((2 * m + 1) ** 14 * n ** 7 // (384 ** 2 * k ** 3)) + 1)


def e_cube(n, D, A):
    """Cube-root radius: (n + 1)/eta, eta = (A/n)^3 - D/n."""
    e = Fr(A, n) ** 3 - Fr(D, n)
    return None if e <= 0 else int((n + 1) / e)


SRC = {'cubic': e_cubic, 'closed': e_closed, 'interp': e_interp, 'five': e_five, 'seven': e_seven,
       'cube': e_cube, 'unique': e_unique,
       'square': lambda n, D, A: e_unique(n, D, A) and n * n,
       'mixed': lambda n, D, A: e_unique(n, D, A) or e_cube(n, D, A)}
INNER = {'history': (106496, 17, 3 << 22), 'service': (30720, 15, 3 << 21)}


def parse(s):
    """Levels (k, t, d, g, rows of the first line), ground bits at folds, fronts (name, degree, ground bits)."""
    if s[0].isalpha():
        nm, b, w = (s.split(':') + ['0,0'])[:3]
        k, m, first = INNER[nm]
        ring, gf = map(int, w.split(','))
        lv = []
        for f, t, d, g in (map(int, x.split(',')) for x in b.split(';')):
            if lv:
                m -= f
                k = 1 << m
            lv.append((k, t, d, g, 1 << f - 1 if lv else 64))
        return lv, gf, [('first', first, 0), ('ring', 1 << 31, ring)]
    a = list(map(int, s.split(',')))
    v = [a[i:i + 4] for i in range(7, len(a), 4)]
    lv = [(a[6] << sum(x[0] for x in v[l + 1:]), t, d, g, 1 << ka - 1 if l else cd(a[1], 2))
          for l, (ka, d, t, g) in enumerate(v)]
    wide = (1 << 3 * (a[0] - 5)) + (1 << 13) if v[0][0] == 7 else 0
    return lv, a[5] >> 8, [('front', max(1 << 31, wide), 0)]


def level(S, l, src, A, nxt, ground=True):
    """Round errors of level l at threshold A; nxt is the list size of the next level."""
    lv, gf, fronts = S
    k, t, d, g, rows = lv[l]
    n, D = t << d, k - 1
    E = SRC[src.rstrip('*')](n, D, A) if A * A > n * D else None
    if E is None:
        return None
    L = lst(n, D, A)
    o = {'fold': Fr(E * (rows if src[-1] == '*' else 1) + 2 * L) / (Q << gf * ground),
         'points': (Fr(A - 1, n) ** t + Fr((t + 1) * nxt, Q)) / (1 << g)}
    if l:
        o['sample'] = Fr(max(1, L * (L - 1) // 2 * (lv[l - 1][0] - 1)), Q)
    else:
        o.update((a, Fr(L * f, Q << w * ground)) for a, f, w in fronts)
    return o, L


def best(S, l, src, nxt, ground=True):
    """The threshold with the least largest error."""
    k, t, d = S[0][l][:3]
    n = t << d
    f = lambda A: level(S, l, src, A, nxt, ground)
    lo, hi = isqrt(n * (k - 1)), n
    while lo + 1 < hi:
        x = (lo + hi) // 2
        r = f(x)
        lo, hi = (lo, x) if r and r[0]['points'] >= max(r[0].values()) else (x, hi)
    return min((max(f(A)[0].values()), A) for A in range(hi - 3, min(hi + 2, n + 1)) if f(A))[1]


def cert(s, src, ground=True, show=False, at=None):
    """Least round of a shape, in bits."""
    S = parse(s)
    nxt, worst = 1, Fr(2, Q)
    for l in reversed(range(len(S[0]))):
        A = at[l] if at else best(S, l, src, nxt, ground)
        o, nxt = level(S, l, src, A, nxt, ground)
        worst = max(worst, *o.values())
        if show:
            k, t, d, g, _ = S[0][l]
            print('  level %d n %d k %d t %d g %d: A %d list %d ' % (l, t << d, k, t, g, A, nxt)
                  + ' '.join('%s %.2f' % (a, bits(x, 2)) for a, x in o.items()))
    return bits(worst)


def total(s, src, ground=True, at=None):
    """Errors of folds, points, samples and front summed over one proof, thresholds chosen level by level."""
    S, a = parse(s), list(map(int, s.split(',')))
    folds, nxt, tot = a[7::4], 1, 0
    folds[0] += a[3]
    for l in reversed(range(len(folds))):
        k, t, d = S[0][l][:3]
        n = t << d
        steps = {cd(isqrt((2 * m + 1) ** 2 * n * x - 1) + 1, 2 * m) for m in range(3, 400) for x in (k - 1, k)}
        steps |= {best(S, l, src, nxt, ground) + i for i in range(64)}
        r = [level(S, l, src, A, nxt, ground) for A in ([at[l]] if at else steps) if A <= n]
        e, nxt = min((sum(o.values()) + (folds[l] - 1) * o['fold'], L) for o, L in filter(None, r))
        tot += e
    return bits(tot, 2)


RUNG = {
    'Johnson': ('13,52,1,1,8,1,168,6,13,55,19,4,12,35,19,3,12,26,17',
                '12,50,1,0,0,4097,167,6,17,27,22,3,16,23,18,3,15,19,22',
                '18,106,1,0,0,1,640,7,12,204,18,5,10,81,16,4,9,46,16',
                '14,106,1,0,0,1,640,7,11,81,17,5,10,40,16',
                'history:0,56,16,19;4,36,16,16;4,25,16,17:8,8', 'service:0,45,15,20;4,32,14,16;4,24,13,18'),
    'cube root': ('13,52,1,1,8,1,206,6,14,63,21,4,13,44,18,3,13,33,18',
                  '12,50,1,0,0,1,204,6,14,55,21,3,12,49,19,3,12,36,18',
                  '17,106,1,0,0,1,400,7,11,252,20,4,13,64,18,5,11,44,18',
                  '14,106,1,0,0,1,640,7,10,128,18,5,10,55,14',
                  'history:0,76,16,20;4,55,15,18;4,46,13,15:8,8', 'service:0,61,15,19;4,44,14,16;4,34,13,15'),
    'unique': ('14,52,1,1,8,1,405,6,11,145,21,4,9,122,19,3,5,131,19',
               '13,50,1,0,0,1,401,6,12,118,23,3,9,119,22,3,5,130,20',
               '17,106,1,0,0,1,424,7,11,239,20,5,9,131,20,4,5,132,19',
               '14,106,1,0,0,1,384,7,10,148,17,4,7,135,14,2,4,151,14',
               'history:0,132,13,18;4,127,10,17;3,121,8,17', 'service:0,125,12,18;4,137,7,17')}
LISTED = ((105762, 14701, 4707), (199599, 45706, 10465), (563400, 30217, 3980), (60953, 5301))

if __name__ == '__main__':
    if len(sys.argv) > 2:
        for s in sys.argv[2:]:
            print(s)
            print('  least round', cert(s, sys.argv[1], show=True))
        sys.exit()
    print('rung, source: pool, seal, big, mid; history, service (ground folds of the seal count under seven only)')
    for r, srcs in (('Johnson', 'cubic closed interp five five* seven cube unique*'),
                    ('cube root', 'cube interp'), ('unique', 'unique* square* interp')):
        for src in srcs.split():
            print(r, src, [cert(s, src, src == 'seven' or s[0].isalpha()) for s in RUNG[r]])
    J = RUNG['Johnson']
    for src in 'cubic', 'interp':
        print('Johnson at the listed thresholds,', src, [cert(s, src, False, at=a) for s, a in zip(J, LISTED)])
    print('seal under cubic, folds ground and not', cert(J[1], 'cubic'), cert(J[1], 'cubic', False))
    print('history under cubic, unground', cert(J[4], 'cubic', False))
    print('unique, inner proofs at 160 and 140', cert('history:0,161,13,18;4,155,10,17;3,149,8,17', 'unique*'),
          cert('service:0,133,12,18;4,145,7,17', 'unique*'))
    for s, a in zip(RUNG['cube root'][4:], ((1389200, 301029, 42389), (505423, 102216, 21785))):
        print('cube root, at the thresholds of the inner proofs page,', s)
        print('  least round', cert(s, 'cube', show=True, at=a))
    for s in RUNG['unique'][4:]:
        print('unique,', s)
        print('  least round', cert(s, 'square*', show=True))
    for r, src in (('Johnson', 'cubic'), ('Johnson', 'seven'), ('cube root', 'cube'), ('unique', 'unique*')):
        print('summed over one proof,', r, src, [total(s, src, src == 'seven') for s in RUNG[r][:4]])
    print('summed at the listed thresholds, cubic', [total(s, 'cubic', False, a) for s, a in zip(J, LISTED)])
    for s in ('12,50,1,0,0,1,167,6,17,27,22,3,16,23,18,3,15,19,22', '12,50,1,0,0,1,167,6,17,26,24,3,16,22,22,3,15,19,20',
              '12,50,1,0,0,1,167,6,17,27,21,3,18,19,22,3,15,19,22'):
        print('unground seal, cubic', s, cert(s, 'cubic'))
    s = '12,50,1,0,0,4097,167,6,17,27,22,3,18,19,23,3,15,19,22'
    print('smaller ground seal', s, 'seven', cert(s, 'seven'), 'interp', cert(s, 'interp', False))
    for s in ('13,52,1,1,8,1,230,6,13,77,19,4,12,50,19,3,11,41,17', '12,50,1,0,0,1,228,6,14,57,19,3,12,50,19,3,11,40,19',
              '17,106,1,0,0,1,440,7,11,243,20,5,12,66,18,4,13,37,16', '13,52,1,1,8,1,242,6,12,93,20,4,13,45,19,3,11,41,17',
              '12,50,1,0,0,1,240,6,14,57,21,3,12,51,18,3,12,37,18', '17,106,1,0,0,1,464,7,11,250,20,4,13,67,18,5,12,41,18'):
        print('larger zone, cube root or half distance', s, cert(s, 'mixed'))
