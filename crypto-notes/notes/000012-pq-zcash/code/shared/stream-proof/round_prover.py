# table prover for the fragments of round_verifier.py: tables by their definitions (forward maps)
from round_verifier import *


class TP:
    def __init__(s, P, m, trace):
        s.P, s.m, s.trace = P, m, trace

    def row(s, tb, i):
        P, t = s.P, s.trace
        u = P.L ** tb['j']
        if tb['src'][0] == 'M':
            return sum((t[i * u + d * u // P.L] for d in range(P.L + 1)), [])
        return t[i * u] + t[(i + 1) * u]

    def table(s, tb):
        P = s.P
        lam = P.lam
        a, maps, u = tb['a'], tb['maps'], tb['upto']
        R = [s.row(tb, push(maps, a, y, lam)) for y in range(1 << a)]
        if tb['z']:  # rows (1, row) at their places after the first u maps, 0 elsewhere
            n = a + lam * sum(mp[0] == 'q' for mp in maps[u:])
            w = 1 + len(R[0])
            o = [0] * (w << n)
            for y, r in enumerate(R):
                t = push(maps[u:], a, y, lam)
                o[t * w : (t + 1) * w] = [1] + r
            return o, w
        w = len(R[0])
        A = H([v for r in R for v in r])
        n = 1 << a
        for c in tb['folds']:
            lib.fold(A, ct.c_long(n), w, c)
            n //= 2
        return A[: n * w], w

    def __call__(s, d):
        P = s.P
        tb = d['tab']
        if '_u' not in tb:
            tb['_u'] = s.table(tb)
        u, w = tb['_u']
        n = len(u) // w
        if d['t'] == 'scb':
            i, th, q = d['i'], list(d['th']), d['q']
            hi = tens(th[i:])
            B = w << i
            return sum(
                (
                    cmb(hi, sum((q.ev(1, cmb(lo, u[h * B : (h + 1) * B], w)) for h in range(len(hi))), []), q.n[1])
                    for lo in (tens(th[: i - 1] + [(1 ^ X, X)]) for X in range(3))
                ),
                [],
            )
        k = d['w']
        if k[0] == 'all':
            return list(u)
        if k[0] == 'ten':
            return cmb(tens(k[1]), u, w)
        if k[0] == 'syn':
            g = 1 << k[1]
            return sum(
                (
                    cmb([pw(y >> k[1], b) if y % g == j else 0 for y in range(n)], u, w)
                    for j in range(g)
                    for b in range(P.Del)
                ),
                [],
            )
        W, r = k[1], k[2]
        if not r:
            tb['_A'] = H(u)
        else:
            lib.fold(tb['_A'], ct.c_long(n >> (len(r) - 1)), w, r[-1])
        out = H([0] * ((P.D + 2) * w))
        lib.lin_round(W.I, W.Dt, len(r), H(r), tb['_A'], w, P.D + 2, out)
        return out[: (P.D + 2) * w]


# a 4-bit step function of four gates with a long cycle: (period, gates, a state on the cycle)
def findF():
    import random

    R = random.Random(1)
    best = (0,)
    for _ in range(20000):
        G = [
            (R.randrange(4 + k), R.randrange(4 + k), R.randrange(2), R.randrange(2), R.randrange(2), R.randrange(2))
            for k in range(4)
        ]
        if sum(g[5] and g[0] != g[1] for g in G) < 2:
            continue

        def st(c):
            r = list(c)
            for g in G:
                r.append(g[2] ^ g[3] & r[g[0]] ^ g[4] & r[g[1]] ^ g[5] & r[g[0]] & r[g[1]])
            return tuple(r[4:])

        c = (1, 0, 0, 0)
        for _ in range(16):
            c = st(c)
        d = st(c)
        p = 1
        while d != c:
            d = st(d)
            p += 1
        if p > best[0]:
            best = (p, G, c)
    return best
