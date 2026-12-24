#!/usr/bin/env python3
"""bought_poles.py [64|256]: a prover with fraction rows retries the seed until the denominator divides the response, then searches point sets.
 B=K=GF(2^b), F=GF(2^(bc)), sigma=X^2+X."""

import random, sys, itertools
from math import comb, log2

PRIM = {16: 0x1100B, 18: 0x40081}


class GF:
    def __init__(s, m):
        s.m = m
        s.N = N = 2**m - 1
        s.ex = ex = [0] * (2 * N)
        s.lg = lg = [0] * (N + 1)
        a = 1
        for i in range(N):
            ex[i] = ex[i + N] = a
            lg[a] = i
            a <<= 1
            if a >> m:
                a ^= PRIM[m]
        assert a == 1 and len(set(ex)) == N

    def mul(s, a, b):
        return s.ex[s.lg[a] + s.lg[b]] if a and b else 0

    def inv(s, a):
        return s.ex[s.N - s.lg[a]]

    def pw(s, a, e):
        return s.ex[s.lg[a] * e % s.N] if a else int(e == 0)

    def sub(s, d):
        return [0] + [s.ex[s.N // (2**d - 1) * i] for i in range(2**d - 1)]


def setup(b, c):
    global G, mul, inv, B, q, C
    G = GF(b * c)
    mul, inv = G.mul, G.inv
    B = G.sub(b)
    q = 2**b
    C = c


def ev(p, x):
    s = 0
    for a in reversed(p):
        s = mul(s, x) ^ a
    return s


def pm(p, r):
    o = [0] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(r):
                o[i + j] ^= mul(x, y)
    return o


def pa(p, r):
    return [x ^ y for x, y in itertools.zip_longest(p, r, fillvalue=0)]


def dm(p, d):  # d monic
    p = p[:]
    Q = [0] * max(0, len(p) - len(d) + 1)
    for i in range(len(Q) - 1, -1, -1):
        t = Q[i] = p[i + len(d) - 1]
        if t:
            for j, y in enumerate(d):
                p[i + j] ^= mul(t, y)
    return Q, (p[: len(d) - 1] + [0] * len(d))[: len(d) - 1]


def Z(T):
    o = [1]
    for x in T:
        o = pm(o, [x, 1])
    return o


def comp(p, sg):  # p=sum X^u p_u(sg)
    mu = len(sg) - 1
    o = [[] for _ in range(mu)]
    while any(p):
        p, r = dm(p, sg)
        for u in range(mu):
            o[u].append(r[u])
    return o


def lift(z):  # y -> coefficients of [y]
    cj = [G.pw(z, q**j) for j in range(C)]
    L = []
    for j in range(C):
        p = Z(cj[:j] + cj[j + 1 :])
        i = inv(ev(p, cj[j]))
        L.append([mul(i, x) for x in p])

    def f(y):
        o = [0] * C
        for j in range(C):
            yj = G.pw(y, q**j)
            o = [a ^ mul(yj, x) for a, x in zip(o, L[j])]
        return o

    return f


def solve(M, v):
    n = len(M)
    M = [r[:] + [x] for r, x in zip(M, v)]
    for i in range(n):
        p = next((j for j in range(i, n) if M[j][i]), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        iv = inv(M[i][i])
        M[i] = [mul(iv, x) for x in M[i]]
        for j in range(n):
            t = M[j][i]
            if j != i and t:
                M[j] = [x ^ mul(t, y) for x, y in zip(M[j], M[i])]
    return [r[n] for r in M]


def gen(R):
    while 1:
        z = R.randrange(q**C)
        if len({G.pw(z, q**j) for j in range(C)}) == C:
            return z


def second(form, sg, ka, z, V, dom, k):
    """returns k2, the tested word W on dom, and Phi on monomials"""
    mu = len(sg) - 1
    br = lift(z)
    if form == 'product':
        k2 = k + (C - 1) * mu
        W = [ev(br(v), ev(sg, x)) for v, x in zip(V, dom)]
        Phi = lambda p: xor(mul(a, ev(u, z)) for a, u in zip(ka, comp(p, sg)))
    else:
        k2 = k + C * mu - 1
        Phi = lambda p: ev(comp(p, sg)[mu - 1], z)
        uh = solve([[Phi([0] * (i + u) + [1]) for i in range(mu)] for u in range(mu)], ka)
        W = [ev(br(mul(v, ev(uh, x))), ev(sg, x)) for v, x in zip(V, dom)]
    return k2, W, Phi, br


def xor(it):
    s = 0
    for x in it:
        s ^= x
    return s


def best_g2(k2, W, Phi, br, dom, val, R, trials, stop):
    rows = list(zip(*[br(Phi([0] * i + [1])) for i in range(k2)]))
    rhs = br(val)
    best = 0
    at = 0
    for it in range(trials):
        I = R.sample(range(len(dom)), k2 - C)
        g2 = solve([list(r) for r in rows] + [[G.pw(dom[i], e) for e in range(k2)] for i in I], rhs + [W[i] for i in I])
        if g2 is None:
            continue
        a = sum(ev(g2, x) == y for x, y in zip(dom, W))
        if a > best:
            best, at = a, it + 1
            assert Phi(g2) == val and all(x in Bs for x in g2)
            if best >= stop:
                break
    return best, at


def search(q, n, k2, c, i):
    """tries until i further points pass: the factor that is left must have i roots among the other points"""
    return q**i / comb(n - k2 + c, i)


def rational(b, c, n, H, rho, runs, trials):
    global Bs
    setup(b, c)
    Bs = set(B)
    R = random.Random(7)
    sg = [0, 1, 1]
    mu = 2
    k = mu * H
    r = rho - 1
    w = 2
    dom = B[:n]
    out = B[n:]
    print('rational cheater q=%d c=%d n=%d k=%d r=%d w=%d' % (q, c, n, k, r, w))
    for form in ('product', 'dual'):
        for d in range(r + 1):
            res = []
            gr = []
            for _ in range(runs):
                D = Z(R.sample(out, d))
                P = [[R.choice(B) for _ in range(k + d)] for _ in range(w)]
                U = [[mul(ev(p, x), inv(ev(D, x))) for x in dom] for p in P]
                tr = 0
                while 1:  # grind the seed until D divides sum z_i P_i
                    tr += 1
                    y = [R.choice(B) for _ in range(rho)]
                    a = [R.choice(B) for _ in range(rho)]
                    zz = [[mul(s, G.pw(t, i)) for s, t in zip(y, a)] for i in range(w)]
                    g, rem = dm(pa(pm(zz[0], P[0]), pm(zz[1], P[1])), D)
                    if not any(rem):
                        break
                assert len(g) <= k + r and all(
                    ev(g, x) == mul(ev(zz[0], x), U[0][i]) ^ mul(ev(zz[1], x), U[1][i]) for i, x in enumerate(dom)
                )
                xi, xc = R.randrange(q**c), R.randrange(q**c)
                V = [mul(1 ^ xi, u) ^ mul(xi, v) for u, v in zip(*U)]
                h = [R.randrange(q**c) for _ in range(H)]
                z = gen(R)
                k2, W, Phi, br = second(form, sg, [1 ^ xc, xc], z, V, dom, k)
                res.append(best_g2(k2, W, Phi, br, dom, ev(h, z), R, trials, k2 + d))
                gr.append(tr)
            print(
                form,
                'd',
                d,
                'k2',
                k2,
                'bound k2+d-1 =',
                k2 + d - 1,
                'points passed',
                [x[0] for x in res],
                'mean seed trials %.0f (q^d %d)' % (sum(gr) / runs, q**d),
                'mean search %.0f (estimate %.0f)' % (sum(x[1] for x in res) / runs, search(q, n, k2, c, c + d - 1)),
                flush=True,
            )


if __name__ == '__main__':
    a = sys.argv[1:] or ['64', '256']
    if '64' in a:
        rational(6, 3, 56, 3, 4, 5, 6000)
    if '256' in a:
        rational(8, 2, 60, 3, 3, 5, 6000)
    for sh, n, k2, t in ((2, 34816, 223, 17), (3, 131072, 495, 16)):
        print(
            'shape',
            sh,
            'dual form, log2 of the search for i = 1..4 further points:',
            ['%.0f' % log2(search(2**64, n, k2, 3, i)) for i in range(1, 5)],
            'bits gained by one point %.2f' % (t * log2((k2 - 2) / (k2 - 3))),
        )
