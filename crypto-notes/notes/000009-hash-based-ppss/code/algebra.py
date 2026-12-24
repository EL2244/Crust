#!/usr/bin/env python3
"""Checks, in exact arithmetic over small fields (prime and of characteristic 2), of the linear algebra in the proof for the
one-round protocol (T > 2 f0).  For each (N, T, f0), corrupt set M, set A of f0 servers that contains M, set S, polynomial p and shares x
of a request, the answers of the honest servers G of S are an affine function of u (the value under the key of A) and of the pair
values among G.  Checked: (1) the sum of all prescribed answers is s + a(0)(pw - pw') for an honest request; (2) each g-1 rows of the
linear part have rank g-1 on the pair values alone; (3) the linear part has rank g if and only if pw != p*; (4) with all unknown keys
as variables, at most one password lowers the rank; (5) at T = 2 f0 identity (1) fails; (6) binom(2n, n) >= 4^n / (2n + 1);
(7) identity (1) and condition (3) with keys on a covering by sets of size d, for d + f0 <= T - 1, and the failure of (1) at T = d + f0;
(8) controls, in which (2), (3) and (4) have to fail.
All M, A, S and pw are enumerated; the shares x are enumerated up to a cap and sampled above it; p is sampled.  Standard library only."""
import itertools, random
from functools import reduce
from math import comb

class Field:
    def __init__(s, q):
        s.q = q; red = {4: 7, 8: 11, 16: 19}.get(q)
        def mul(a, b):
            if not red: return a * b % q
            r = 0
            while b:
                if b & 1: r ^= a
                a <<= 1; b >>= 1
                if a & q: a ^= red
            return r
        R = range(q)
        s.A = [[a ^ b if red else (a + b) % q for b in R] for a in R]; s.S = [[a ^ b if red else (a - b) % q for b in R] for a in R]
        s.M = [[mul(a, b) for b in R] for a in R]; s.I = [0] + [s.M[a].index(1) for a in range(1, q)]
    def sum(s, xs): return reduce(lambda a, b: s.A[a][b], xs, 0)
    def prod(s, xs): return reduce(lambda a, b: s.M[a][b], xs, 1)
    def beta(s, S, k): return s.prod(s.M[i][s.I[s.S[i][k]]] for i in S if i != k)
    def phi(s, A, k): return s.prod(s.S[1][s.M[k][s.I[i]]] for i in A)
    def ev(s, c, k): return reduce(lambda a, v: s.A[s.M[a][k]][v], reversed(c), 0)
    def interp(s, pts, k): return s.sum(s.M[v][s.prod(s.M[s.S[k][j]][s.I[s.S[i][j]]] for j in pts if j != i)] for i, v in pts.items())
    def rank(s, rows):
        rows = [list(r) for r in rows]; r = 0
        for c in range(len(rows[0]) if rows else 0):
            p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
            if p is None: continue
            rows[r], rows[p] = rows[p], rows[r]; t = s.M[s.I[rows[r][c]]]; rows[r] = [t[v] for v in rows[r]]
            for i in range(r + 1, len(rows)):
                if rows[i][c]: t = s.M[rows[i][c]]; rows[i] = [s.S[a][t[b]] for a, b in zip(rows[i], rows[r])]
            r += 1
        return r

def identity(N, T, f0, F, rng, runs):
    srv = range(1, N + 1); ok = 0; R = lambda n: [rng.randrange(F.q) for _ in range(n)]
    for _ in range(runs):
        S = sorted(rng.sample(srv, T)); s, p, x = R(T), R(f0 + 1), R(f0 + 1)
        val = {A: rng.randrange(F.q) for A in itertools.combinations(srv, f0)}; z = {e: rng.randrange(F.q) for e in itertools.combinations(S, 2)}
        tot = 0
        for k in S:
            a = F.sum(F.M[F.phi(A, k)][v] for A, v in val.items() if k not in A)
            ze = F.S[F.sum(z[k, i] for i in S if i > k)][F.sum(z[i, k] for i in S if i < k)]
            tot = F.sum([tot, F.M[F.beta(S, k)][F.A[F.ev(s, k)][F.M[a][F.S[F.ev(p, k)][F.ev(x, k)]]]], ze])
        ok += tot == F.A[s[0]][F.M[F.sum(val.values())][F.S[p[0]][x[0]]]]
    return ok

def ranks(N, T, f0, F, rng, cap, pairs=True):
    srv = list(range(1, N + 1)); q = F.q; n = tested = none = full = sets = 0; bad = [0, 0, 0]
    for f in range(f0 + 1):
        for M in itertools.combinations(srv, f):
            As = [A for A in itertools.combinations(srv, f0) if set(M) <= set(A)]; free = [k for k in srv if k not in M][:f0 - f]
            for S in itertools.combinations(srv, T):
                G = [k for k in S if k not in M]; g = len(G); prs = list(itertools.combinations(G, 2)) * pairs
                Z = {k: [(1 if k == i else F.S[0][1] if k == j else 0) for i, j in prs] for k in G}
                w = {(A, k): F.M[F.beta(S, k)][F.phi(A, k)] for A in As for k in G}
                bad[0] += sum(F.rank([Z[k] for k in H]) != g - 1 for H in itertools.combinations(G, g - 1))
                sets += 1; full += q ** g <= cap
                xs = itertools.product(range(q), repeat=g) if q ** g <= cap else ([rng.randrange(q) for _ in G] for _ in range(cap))
                on = [[F.ev(c, k) for k in G] for c in ([rng.randrange(q) for _ in range(f0 + 1)] for _ in range(3))]
                held = {k: rng.randrange(q) for k in M}                      # shares of pw at the corrupt servers
                for x in itertools.chain(xs, on):
                    x = dict(zip(G, x)); low = 0; star = {A: F.sum(F.M[w[A, k]][x[k]] for k in G) for A in As}
                    for pw in range(q):
                        pts = {0: pw, **held, **{k: rng.randrange(q) for k in free}}; d = {k: F.S[F.interp(pts, k)][x[k]] for k in G}
                        assert all(F.interp(pts, k) == v for k, v in pts.items())
                        for A in As: n += 1; bad[1] += (F.rank([[F.M[w[A, k]][d[k]]] + Z[k] for k in G]) == g) != (pw != star[A])
                        low += F.rank([[F.M[w[A, k]][d[k]] for A in As] + Z[k] for k in G]) < g
                    bad[2] += low > 1; tested += low == 1; none += low == 0
    return n, bad, tested, none, full, sets

def covering(T, F, rng, runs):
    """Nine servers, f0 = 2, keys on the twelve lines of the affine plane over F_3."""
    srv = range(1, 10); pt = {k: divmod(k - 1, 3) for k in srv}
    lines = [A for A in itertools.combinations(srv, 3) if all(sum(pt[k][c] for k in A) % 3 == 0 for c in (0, 1))]
    assert len(lines) == 12 and all(any(set(M) <= set(A) for A in lines) for M in itertools.combinations(srv, 2))
    R = lambda n: [rng.randrange(F.q) for _ in range(n)]; ok = bad = n = 0
    for _ in range(runs):
        S = sorted(rng.sample(srv, T)); s, p, x = R(T), R(3), R(3); val = {A: rng.randrange(F.q) for A in lines}
        tot = F.sum(F.M[F.beta(S, k)][F.A[F.ev(s, k)][F.M[F.sum(F.M[F.phi(A, k)][v] for A, v in val.items() if k not in A)][F.S[F.ev(p, k)][F.ev(x, k)]]]] for k in S)
        ok += tot == F.A[s[0]][F.M[F.sum(val.values())][F.S[p[0]][x[0]]]]
        M = rng.sample(srv, 2); A = next(A for A in lines if set(M) <= set(A)); G = [k for k in S if k not in M]
        prs = list(itertools.combinations(G, 2)); Z = {k: [(1 if k == i else F.S[0][1] if k == j else 0) for i, j in prs] for k in G}
        w = {k: F.M[F.beta(S, k)][F.phi(A, k)] for k in G}; y = dict(zip(G, R(len(G)))); star = F.sum(F.M[w[k]][y[k]] for k in G)
        for pw in range(F.q):
            c = [pw] + p[1:]; n += 1
            bad += (F.rank([[F.M[w[k]][F.S[F.ev(c, k)][y[k]]]] + Z[k] for k in G]) == len(G)) != (pw != star)
    return ok, runs, n, bad

if __name__ == '__main__':
    rng = random.Random(1); Fs = {q: Field(q) for q in (4, 5, 7, 8, 16, 101)}
    print('(1), (5) sum of the prescribed answers equals s + a(0)(pw - pw\'), 100 runs in each of the fields of 101 and 16 elements')
    for N, T, f0 in [(1, 1, 0), (3, 2, 0), (3, 3, 1), (4, 3, 1), (5, 4, 1), (5, 5, 2), (7, 5, 2), (7, 7, 3), (3, 2, 1), (5, 4, 2)]:
        print('   N=%d T=%d f0=%d %s: %d/100, %d/100' % (N, T, f0, 'T > 2 f0' if T > 2 * f0 else 'T = 2 f0', identity(N, T, f0, Fs[101], rng, 100), identity(N, T, f0, Fs[16], rng, 100)))
    print('(2), (3), (4) ranks: cases (M, A, S, x, pw), failures, requests that test one password, that test none; pairs (M, S) with all x enumerated')
    for N, T, f0, q, cap in [(2, 1, 0, 5, 400), (3, 2, 0, 5, 400), (3, 3, 1, 5, 400), (4, 3, 1, 5, 130), (4, 4, 1, 5, 130), (5, 4, 1, 7, 12), (5, 5, 2, 7, 20), (6, 5, 2, 7, 3),
                             (2, 1, 0, 4, 400), (3, 2, 0, 4, 400), (3, 3, 1, 4, 400), (4, 3, 1, 8, 64), (5, 4, 1, 8, 10), (5, 5, 2, 8, 16), (7, 7, 3, 8, 1)]:
        n, bad, *rest = ranks(N, T, f0, Fs[q], rng, cap)
        print('   N=%d T=%d f0=%d |F|=%d: %d cases, %d failures, %d test one, %d test none; %d of %d' % (N, T, f0, q, n, sum(bad), *rest))
    print('(6) binom(2n, n) (2n + 1) >= 4^n for n <= 200:', all(comb(2 * n, n) * (2 * n + 1) >= 4 ** n for n in range(201)))
    print('(7) N=9, f0=2, twelve lines (d = 3), |F|=16: a server holds 8 keys in place of', comb(8, 2))
    for T in (9, 7, 6, 5): print('   T=%d %s: sum %d/%d; ranks %d cases, %d failures' % ((T, 'T > d + f0' if T > 5 else 'T = d + f0') + covering(T, Fs[16], rng, 100)))
    print('(8) controls, |F|=5: cases, failures of (2), (3), (4), requests that test one password, that test none')
    for name, N, T, f0, pairs in [('no pair values', 3, 3, 1, False), ('no pair values', 2, 2, 0, False), ('T = 2 f0', 3, 2, 1, True)]:
        print('   %s, N=%d T=%d f0=%d:' % (name, N, T, f0), *ranks(N, T, f0, Fs[5], rng, 400, pairs)[:4])
