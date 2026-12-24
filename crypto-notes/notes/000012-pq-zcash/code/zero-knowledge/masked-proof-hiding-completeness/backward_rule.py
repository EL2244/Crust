# The simulator's rule for inverse (backward) queries, Part 3: exact best classical advantage with forward and backward
# queries after the proof. Points 0..X-1, the line is the last two points (nonces), passing = y < P.
from itertools import product
from fractions import Fraction as Fr
from collections import defaultdict


def worlds(X, Y, P):
    inv = lambda t, y: t.index(y) if y in t else -1
    W = [defaultdict(Fr) for _ in range(3)]  # real; current-table rule; Sim's rule
    for t in product(range(Y), repeat=X):
        n = next((i for i in (X - 2, X - 1) if t[i] < P), None)
        b = tuple(inv(t, y) for y in range(Y))
        W[0][((n, t[n] if n else None), t + b)] += Fr(1, Y**X)
        for ys in range(P):
            if n is None:
                k1 = k2 = ((None, None), t + b)
            else:
                u = t[:n] + (ys,) + t[n + 1 :]
                k1 = ((n, ys), u + tuple(inv(u, y) for y in range(Y)))
                k2 = ((n, ys), u + tuple(n if y == ys else b[y] for y in range(Y)))
            W[1][k1] += Fr(1, P * Y**X)
            W[2][k2] += Fr(1, P * Y**X)
    return W


def adv(D, k, Q):
    if k == 0:
        return max(sum(D.values()), 0)
    best = 0
    for q in range(Q):
        g = defaultdict(dict)
        for t, w in D.items():
            g[t[q]][t] = w
        best = max(best, sum(adv(d, k - 1, Q) for d in g.values()))
    return best


def dist(A, B, k, Q):
    g = defaultdict(lambda: defaultdict(Fr))
    for (tr, t), w in A.items():
        g[tr][t] += w
    for (tr, t), w in B.items():
        g[tr][t] -= w
    return sum(adv({t: w for t, w in d.items() if w}, k, Q) for d in g.values())


for X, Y, P in ((3, 8, 4), (3, 16, 8), (3, 16, 16), (4, 8, 8)):
    W = worlds(X, Y, P)
    for k in (1, 2):
        print(
            'X',
            X,
            'Y',
            Y,
            'P',
            P,
            'calls',
            k,
            'current table',
            float(dist(W[0], W[1], k, X + Y)),
            'Sim rule',
            round(float(max(dist(W[0], W[2], k, X + Y), dist(W[2], W[0], k, X + Y))), 4),
            'bound X/Y+k/P',
            X / Y + k / P,
            'forward only',
            float(dist(W[0], W[2], k, X)),
        )
    print(' all of both tables', round(float(sum(max(W[2][z] - W[0].get(z, 0), 0) for z in W[2])), 3))
