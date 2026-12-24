#!/usr/bin/env python3
"""exact_rows.py [row]: errors of the staggered test on the three rows of section S5. All terms are exact rationals, except cells of P more than 60 bits below the largest
(bounded in double precision and charged at least 2^-59 of it each). Low = i<=I, u<=U, k+2i+u<=A. Cells: larger norm first, one value of u', common points cut at 0, 1, 2, 4, 8 and the multiples of 16 up to k; least price."""

import numpy as np, sys
from fractions import Fraction as Fr
from math import comb, log2
from functools import lru_cache

lg = lambda x: log2(x.numerator) - log2(x.denominator) if x else -1e9


def up(x, b=96):  # round a rational up to b bits
    s = b - (x.numerator.bit_length() - x.denominator.bit_length())
    return (
        Fr(-((-x.numerator << s) // x.denominator), 1 << s)
        if s >= 0
        else Fr(-(-x.numerator // (x.denominator << -s)) << -s)
    )


def row(n, k, L, A, e, ep, cp, rho, r1, r2, I, U, x1, x2):
    Q = 1 << L
    d = k - 1
    Ab = A - d
    r = rho - 1
    e1, e2 = Fr(1, 1 << x1), Fr(1, 1 << x2)
    es = e1 * e2
    qb = Fr(Q, Q - 1)
    n0 = min(rho, max(0, Ab - ep))
    q = lambda a: Fr(1, Q**a)
    assert n >= 2 * A and e > r and A >= k + r and r1 <= rho and n0 <= r2 <= rho and k + 2 * I <= A and I + U <= r
    low = lambda i, u: i <= I and u <= U and k + 2 * i + u <= A
    Cn = lru_cache(None)(lambda j: comb(n, j))
    b = lambda v: up(Fr(Cn(d + v), comb(A - v, d))) if v <= Ab else Fr(0)
    a = lambda s, i, u: Cn(u) * q(s * (i + u))
    nA = Q**e - 2 * Q ** (e // 2 + 1)
    p2 = up(Fr(d + 2 * r, nA) + q(e))
    p3 = up((Fr(2 * d + 3 * rho, nA) + q(e)) * q(e))

    def Lc(i, u):
        j = min(2 * i + 1, Ab - u)
        return Fr(Q ** (2 * i + 2 - j) - 1, Q - 1) * Fr(Cn(d + j), comb(A - u, d + j))

    hi = [(i, u) for i in range(rho) for u in range(rho - i) if not low(i, u)]
    S = lambda v: up(sum(map(up, filter(None, v)), Fr(0)) or Fr(1, 1 << 99999))
    Om = S(Lc(i, u) * a(2, i, u) for i, u in hi)
    C = S(a(2, i, u) * Fr(Cn(max(0, k + 2 * i - e)), comb(A - u, max(0, k + 2 * i - e))) for i, u in hi)
    mx = [a(1, min(i for i, z in hi if z == u), u) for u in sorted({z for i, z in hi})]
    pre = Fr(0)
    s1 = []
    for v in range(r1, rho):
        pre += b(v + 2)
        s1.append(pre * b(v + 2) * q(v))
    T = [
        qb**2 / es * q(e) * S(b(v + 2) for v in range(r1)),
        2 * qb**3 * p3 / es**2 * S(s1),
        p3 / es**3 * Om**3,
        p2
        / es**2
        * (
            Cn(A)
            * S((Fr(Q ** (2 * v + 2 - Ab) - 1, Q - 1) if 2 * v + 1 > Ab else 1) * q(v + Ab) for v in range(n0, r2))
        )
        ** 2,
    ]
    g1 = (
        q(e)
        + a(1, 0, r1)
        + a(1, 0, n0)
        + S(mx)
        + 5 * e2
        + (q(2 * rho) * b(rho) + (r2 < rho) * Cn(A) * q(r2 + Ab) + C) / e1
    )
    g2 = 3 * e1 + max(mx) + q(cp)
    X = [0, 1, 2, 4, 8] + list(range(16, k + 1, 16))
    Y = [x - 1 for x in X[1:]] + [10**6]
    v = lambda i, u: min(Fr(1), a(1, i, u) / e1)
    f = [
        [
            [
                up(v(i, u) * Fr(Cn(k + 2 * i - x), comb(A - u - x, k + 2 * i - x))) if low(i, u) else Fr(0)
                for u in range(U + 1)
            ]
            for x in X
        ]
        for i in range(I + 1)
    ]
    F = [[up(sum(y)) for y in z] for z in f]
    lf = np.array([[[lg(y) for y in z] for z in w] for w in f])
    lF = np.array([[lg(y) for y in z] for z in F])
    lv = np.array([[lg(v(i, u)) for u in range(U + 1)] for i in range(I + 1)])
    ln = np.array([log2(Cn(j)) for j in range(A + 1)])
    fa = np.concatenate([[0], np.cumsum(np.log2(np.arange(1, A + 2)))])
    lc = lambda x, y: fa[x] - fa[y] - fa[x - y]
    Xa, Ya, Ua = np.array(X)[None, :, None], np.array(Y)[None, :, None], np.arange(U + 1)[None, None, :]
    top = -1e9
    keep = []
    cells = 0
    for i in range(I + 1):
        for h in range(i + 1):
            t = np.arange(i, d + i + h + 1)
            cells += len(t) * len(X) * (U + 1)
            t = t[1 + lF[i, 0] + lF[h, 0] - L * np.minimum(t, e) > top - 61][:, None, None]
            im = d + i + h - t
            o = A - Ua - np.minimum(Ya, im)
            j = 2 * t - i + 1
            ok = j <= o
            jj = np.where(ok, j, 0)
            j2 = np.where(ok, np.maximum(0, k + 2 * h - t - j), 0)
            m1 = lF[i, 0] + ln[jj] - lc(np.maximum(o, jj), jj)
            m2 = 1 + m1 + lv[h][None, None, :] + ln[j2] - lc(A - Ua - jj, np.minimum(j2, A - Ua - jj))
            m = 1 + np.minimum(ln[Xa] + lF[i][None, :, None] + lf[h][None], lF[i, 0] + lf[h, 0][None, None, :])
            m = np.where(
                (Xa <= im) & (k + 2 * h + Ua <= A),
                np.where(ok, np.minimum(m, np.minimum(m1, m2)), m) - L * np.minimum(t, e),
                -1e9,
            )
            if m.size:
                top = max(top, m.max())
                keep += [(m[z], i, h, int(t[z[0], 0, 0]), int(z[1]), int(z[2])) for z in zip(*np.nonzero(m > top - 61))]
    P = cells * Fr(2) ** int(top - 59)
    arg = max(keep)
    for m, i, h, t, B, u in keep:
        if m > top - 61:
            o = A - u - min(Y[B], d + i + h - t)
            j = 2 * t - i + 1
            j2 = max(0, k + 2 * h - t - j)
            w = 2 * min(Cn(X[B]) * F[i][B] * f[h][B][u], F[i][0] * f[h][0][u])
            if j <= o:
                m1 = F[i][0] * up(Fr(Cn(j), comb(o, j)))
                w = min(w, m1, 2 * m1 * up(v(h, u) * Fr(Cn(j2), comb(A - u - j, j2))))
            P += up(w * q(min(t, e)))
    T.append(P * q(e) / e2)
    tot = sum(map(up, T)) + 2 * q(e // 2)
    print(
        n,
        k,
        L,
        A,
        e,
        ep,
        cp,
        '|',
        rho,
        r1,
        r2,
        I,
        U,
        x1,
        x2,
        '| terms',
        *['%.0f' % min(99999, -lg(y)) for y in T],
        '| bits %.2f %.4f %.4f' % (-lg(tot), -lg(g1), -lg(g2)),
        '| top cell i,i,t,a,u',
        arg[1:4],
        X[arg[4]],
        arg[5],
        'exact cells',
        sum(z[0] > top - 61 for z in keep),
        flush=True,
    )


R = [
    (1 << 23, 450, 23, 708, 348, 75, 5, 220, 33, 212, 91, 59, 115, 119),
    (1 << 23, 390, 24, 609, 289, 65, 5, 184, 27, 176, 84, 56, 118, 119),
    (1 << 24, 240, 24, 395, 221, 60, 5, 134, 33, 131, 46, 36, 118, 119),
]
for x in ([R[int(sys.argv[1])]] if len(sys.argv) > 1 else R):
    row(*x)
