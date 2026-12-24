#!/usr/bin/env python3
"""list_counts.py: (1) closed form sum L*w <= 7 rho C(n,k)/C(A,k) for s=2, Q>=max(n,4), exact rationals (e <= 1+x+x^2); (2) the list count L(i,u) by enumeration on F_5, F_7, several columns a point allowed."""

from fractions import Fraction as Fr
from math import comb, factorial
import itertools, random


def Lb(Q, n, d, A, i, u):
    return min(
        Fr((Q ** (2 * i + 2 - j) - 1) // (Q - 1) * comb(n, d + j), comb(A - u, d + j))
        for j in range(i + 1, min(2 * i + 1, A - d - u) + 1)
    )


w = 0
c = 0
for Q in (4, 5, 7, 8, 9, 16, 25, 32, 64):
    for n in sorted({Q, Q - 1, max(3, Q // 2), max(3, Q // 4)}):
        x = Fr(n, Q * Q)
        e = 1 + x + x * x
        for k in range(2, min(n, 14) + 1):
            for A in range(k, min(n, 3 * k + 6) + 1):
                d = k - 1
                t = {
                    (i, u): Lb(Q, n, d, A, i, u) * e * n**u / factorial(u) / Q ** (2 * (i + u))
                    for i in range(A - d)
                    for u in range(A - d - i)
                }
                for rho in range(1, A - d + 1):
                    c += 1
                    w = max(w, sum(v for (i, u), v in t.items() if i + u < rho) / (rho * Fr(comb(n, k), comb(A, k))))
print('closed form:', c, 'cases, largest constant %.3f (bound 7)' % w, flush=True)
assert w <= 7
random.seed(1)


def ev(f, x, p):
    r = 0
    for a in reversed(f):
        r = (r * x + a) % p
    return r


def gcd(a, b, p):
    a, b = list(a), list(b)
    while any(b):
        while not b[-1]:
            b.pop()
        while len(a) >= len(b):
            f = a[-1] * pow(b[-1], -1, p) % p
            a = [(y - f * z) % p for y, z in zip(a, [0] * (len(a) - len(b)) + b)][:-1]
        a, b = b, a or [0]
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


dg = lambda f: max([i for i, a in enumerate(f) if a], default=-99)
for p, d, A, im, n in (
    (5, 1, 3, 1, 5),
    (5, 1, 4, 2, 5),
    (5, 1, 4, 2, 9),
    (5, 1, 3, 1, 14),
    (7, 1, 4, 1, 7),
    (7, 2, 5, 1, 10),
    (7, 1, 5, 2, 7),
    (5, 2, 5, 1, 12),
):
    F = []
    for i in range(im + 1):
        for D in itertools.product(range(p), repeat=i):
            D = D + (1,)
            for P in itertools.product(range(p), repeat=d + im + 1):
                if len(gcd(D, P, p)) == 1:
                    F.append(
                        (
                            max(i, dg(P) - d),
                            frozenset((x, ev(P, x, p) * pow(ev(D, x, p), -1, p) % p) for x in range(p) if ev(D, x, p)),
                        )
                    )
    allp = [(x, v) for x in range(p) for v in range(p)]
    mx = 0
    bad = 0
    for it in range(40):
        S = {(x, random.randrange(p)) for x in range(min(p, n))}
        while len(S) < n:
            S.add(random.choice(allp))
        cnt = {}
        for i, g in F:
            u = max(0, A - len(g & S))
            if i + u < A - d:
                cnt[i, u] = cnt.get((i, u), 0) + 1
        for (i, u), v in cnt.items():
            r = v / Lb(p, n, d, A, i, u)
            mx = max(mx, r)
            bad += r > 1
    print(
        'list count p',
        p,
        'd',
        d,
        'A',
        A,
        'norm<=',
        im,
        'n',
        n,
        'violations',
        bad,
        'largest ratio %.3f' % mx,
        flush=True,
    )
    assert bad == 0
