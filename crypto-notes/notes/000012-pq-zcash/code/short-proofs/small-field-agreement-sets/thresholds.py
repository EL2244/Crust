#!/usr/bin/env python3
"""thresholds.py: the least threshold Theta on short agreement sets at which the seed and the rounds over F keep the bits of the last round,
for the dual form (D) and the product form without offsets (P), and both pairs (d0, s0). Exact fractions."""

from math import comb, log2
from functools import cache
from fractions import Fraction as Fr


def L2(x):
    x = Fr(x)
    f = lambda a: log2(a >> max(0, a.bit_length() - 64)) + max(0, a.bit_length() - 64)
    return f(x.numerator) - f(x.denominator)


# n, k, w, t, mu, grinding, r
S = {2: (34816, 200, 24, 17, 8, 18, 37), 3: (131072, 448, 48, 16, 16, 14, 92)}


@cache
def e1(n, k, w, r, A):
    return Fr(comb(n, k + 2 * r + 1), comb(A - r - 1, k + r)) * Fr(w, 2**64) ** (r + 1)


def T(sh, form, A, io, d0, s0, Th=None, F=192):
    """Theta and the bits of points, seed, zeta, column rounds, row rounds (c = 3)"""
    n, k, w, t, mu, g, r = sh
    H = k // mu
    d1 = 4
    if form == 'D':
        k2 = k + 3 * mu - 1
        k3 = max(k + 2 * d0 * mu, k2 + d0 * mu - io)
        k4 = k2 + (2 * d0 + 1) * mu - 1
    else:
        k2 = k + 2 * mu
        k3 = k + d0 * mu
        k4 = k2 + d1 * mu
    t1 = max(k2 + r, k4, (A + k3) // 2)
    if Th is not None:
        if Th + 1 < t1:
            return None
        t1 = Th + 1
    n1 = A - 1
    r1 = n1 - t1
    if r1 < io:
        return None
    Lf = lambda s: comb(3 * t1 * r1 + s + 3, 3)
    m = t1 * (r1 - io)
    z = max(H + r, Lf(H + 9 + s0))
    E = e1(n, k, w, r, A)
    if form == 'D':
        col = n1 + Fr((m + d0 + 2) * comb(m + d0, d0) * comb(n1, io), comb(r1, io))
        row = n1
    else:
        col = Lf(0)
        row = n1 + n1 ** (d0 + 1)
        a = t1 - d0 * mu
        n0 = max(0, 2 * a - n1)
        if a < k + r:
            return None
        if n0 < k:
            E += Fr(w, 2**64) ** (r + 1) * comb(n, n0) * Fr(comb(n, k - n0), comb(a - n0, k - n0)) ** 2
    return t1 - 1, [round(x, 2) for x in (g + t * log2(n / (t1 - 1)), -L2(E), F - L2(z), F - L2(col), F - L2(row))]


for i, sh in S.items():
    n, k, w, t, mu, g, r = sh
    b = lambda x: g + t * log2(n / x)
    for form, d0, s0, im in (('D', 2, 27, 20), ('D', 2, 27, 0), ('D', 4, 4, 20), ('P', 2, 27, 0), ('P', 4, 4, 0)):
        allb = []
        for A in range(k + 3 * r, k + 3 * r + 80):
            if -L2(e1(n, k, w, r, A)) < 125:
                continue
            for io in range(im + 1):
                x = T(sh, form, A, io, d0, s0)
                if not x:
                    continue
                for Th in range(x[0], A - 1):
                    y = T(sh, form, A, io, d0, s0, Th)
                    if y and min(y[1][1:]) >= y[1][0]:
                        allb.append((Th, A, io, y[1]))
                        break
        m = min(allb)[0]
        print(
            'shape',
            i,
            form,
            'd0',
            d0,
            'iota <=',
            im,
            '(Theta, A, iota, bits):',
            [a for a in allb if a[0] == m][:3],
            flush=True,
        )
    A, base = (326, 324) if i == 2 else (767, 764)
    print(
        ' (A+k+4mu)/2',
        (A + k + 4 * mu) / 2,
        'unique decoding',
        (A + k + 3 * mu - 1) / 2,
        'k+2r',
        k + 2 * r,
        '2mu <= r',
        2 * mu <= r,
    )
    for x in (
        (324, 279, 305, 270, 268, 263, 251, 298, 220) if i == 2 else (764, 645, 756, 622, 613, 600, 567, 682, 492, 780)
    ):
        print('  Theta', x, 'bits', round(b(x), 2), 'gain', round(b(x) - b(base), 2))
b1 = lambda x: 20 + 13 * log2(230685 / x)
print(
    'shape 1 (Theta, bits, gain):',
    [(x, round(b1(x), 2), round(b1(x) - b1(728), 2)) for x in (728, 481, 498, 591, 579, 572, 767)],
)
print('shape 1, bits at zeta for r = 105, 107, 95, 96:', [round(128 - log2(23 + r - 1), 2) for r in (105, 107, 95, 96)])
k, mu, A, r = 414, 18, 768, 234
k2 = k + 54
t1 = max(k2 + r, k2 + 162, (A + k + 18 * 18) // 2)
r1 = A - 1 - t1
print(
    "shape 1, c = 4, d0 = 9, product form, A = 768: Theta",
    t1 - 1,
    "r'",
    r1,
    'bits at zeta %.1f' % (128 - L2(comb(6 * t1 * r1 + 23 + 16 + 9 + 4, 4))),
)
for A, r in ((729, 105), (592, 107), (580, 95), (573, 96)):
    print(
        "shape 1, A",
        A,
        "r': product",
        A - 1 - max(k + 54 + r, k + 54 + 162, (A + k + 324) // 2),
        'without offsets',
        A - 1 - max(k + 54 + r, k + 54 + 162, (A + k + 162) // 2),
        'dual',
        A - 1 - (k + 71 + 19 * 18 - 1),
    )
for t, rho, e2, e3 in ((13, 106, 63, 118), (17, 38, 27, 49), (16, 93, 62, 113)):
    print(
        'direct check over t rho products: quadratic seeds %.2f, cubic seeds %.2f; seed over 2 rho words: %.2f, %.2f; log2 restart at 32 bits %.1f'
        % ((t + 2) * e2 / (t * rho), (t + 3) * e3 / (t * rho), 2 * e2 / rho, 1.5 * e3 / rho, log2(3 * e3 / 2**32))
    )
