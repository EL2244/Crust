# paths of at most l edges, deleted lines, pivots (brute force); exact layer norms against the decomposition
import random, numpy as np

random.seed(5)


class G:
    def __init__(s, r, c, k, l):
        s.r, s.c, s.s, s.l = r, c, k, l
        s.N = 1 << r + c

    inn = lambda s, v: v & ((1 << s.c) - 1)
    cut = lambda s, v: (v >> s.c) & ((1 << s.s) - 1)

    def paths(s, D):
        P = [()]
        o = [()]
        for _ in range(s.l):
            P = [q + (e,) for q in P for e in D if s.inn(e[0]) == (s.inn(q[-1][1]) if q else 0)]
            o += P
        return o

    def bad(s, D):
        P = s.paths(D)
        a = [s.cut(q[-1][1]) for q in P if q]
        b = [s.inn(q[-1][1]) if q else 0 for q in P if len(q) < s.l]
        return len(set(a)) < len(a) or len(set(b)) < len(b)

    def typ(s, D, ds):
        return frozenset(q for q in s.paths(D) if q and s.cut(q[-1][1]) in ds)

    def cnt(s, T, ds):
        return [sum(s.cut(q[-1][1]) == d for q in T) for d in ds]

    def two(s, D, ds):
        return max(s.cnt(s.typ(D, ds), ds)) > 1

    def I(s, D, ds):
        return set(s.cnt(s.typ(D, ds), ds)) == {1}

    def rec(s, i):
        C = {}
        while len(C) < i:
            z = random.choice(
                [0, 0] + [s.inn(v) for v in C.values()] * 2 + [s.inn(v) for v in C] + [random.randrange(1 << s.c)]
            )
            x = random.randrange(1 << s.r) << s.c | z
            y = random.randrange(s.N)
            if x not in C and y not in C.values():
                C[x] = y
        return frozenset(C.items())


dele = lambda D, A: frozenset(e for e in D if (0, e[0]) not in A and (1, e[1]) not in A)


def Cj(g, D, j, X):
    if j[0]:
        return True
    y = [e[1] for e in D if e[0] == j[1]]
    return g.l > 1 and bool(y) and g.inn(y[0]) in {g.inn(e[0]) for e in D} | {g.inn(x) for x in X}


def ext(g, C, j):
    return (
        [C | {(j[1], v)} for v in range(g.N) if v not in {e[1] for e in C}]
        if j[0] == 0
        else [C | {(v, j[1])} for v in range(g.N) if v not in {e[0] for e in C}]
    )


def comb(r, c, s, l, tr, mx):
    g = G(r, c, s, l)
    N = g.N
    p, pc = 2.0**-s, 2.0**-c
    st = dict(piv=0, last=0, A=0, B=0, B1=0, B2=0, mv=0)
    for _ in range(tr):
        D = g.rec(random.randint(1, mx))
        L = list(
            {(0, e[0]) for e in D}
            | {(1, e[1]) for e in D}
            | {(random.randint(0, 1), random.randrange(N)) for _ in range(2)}
        )
        X = [j[1] for j in L if j[0] == 0]
        cu = sorted({g.cut(e[1]) for e in D})
        k = random.randint(1, min(2, len(cu)))
        ds = random.sample(cu, k)
        A = set(random.sample(L, random.choice([0, 0, 1, 2])))
        for B in (lambda E: g.bad(dele(E, A)), lambda E: g.two(dele(E, A), ds)):
            if B(D):
                P = [j for j in L if not B(dele(D, {j}))]
                n1 = sum(not Cj(g, D, j, X) for j in P)
                assert len(P) <= 4 * l and n1 <= 2 and sum(j[0] for j in P) <= 2 * l
                st['piv'] = max(st['piv'], len(P))
                st['last'] = max(st['last'], n1)
        j = random.choice(L)
        C = dele(D, {j})
        E = ext(g, C, j)
        i = len(C)
        cc = (i + 1) * pc if l > 1 else pc * j[0]
        for B, bd in (
            (lambda F: g.bad(dele(F, A)), cc + i * p * (1 - j[0])),
            (lambda F: g.two(dele(F, A), ds), cc + k * p * (1 - j[0])),
        ):
            n = sum(map(B, E))
            assert n == len(E) if B(C) else n <= bd * N
        T0 = g.typ(C, ds)
        Ts = [g.typ(F, ds) for F in E]
        S = [t for t in Ts if t != T0]
        assert len(S) <= (cc + k * p * (1 - j[0])) * N and len(set(S)) == len(S) and all(t > T0 for t in S)
        Is = [set(g.cnt(t, ds)) == {1} for t in Ts]
        if g.I(C, ds):
            assert all(a == (t == T0) for a, t in zip(Is, Ts))
            st['A'] += 1
        elif any(Is):
            st['B'] += 1
            if j[0] == 0:
                ol = [all(e[0] != j[1] for q in t for e in q[:-1]) for a, t in zip(Is, Ts) if a]
                assert sum(ol) <= p * N and len(ol) - sum(ol) <= cc * N
                st['B1'] += any(ol)
                st['B2'] += not all(ol)
        if j[0] == 0:
            assert sum(Cj(g, F, j, X) for F in E) <= (i + len(L)) * pc * N
        if j[0] == 0 and not g.two(dele(C, A), ds):
            assert sum(g.two(dele(F, A), ds) and not Cj(g, F, j, X) for F in E) <= k * p * N
        if any(Is):
            assert not g.two(C, ds)
        for j2 in L:  # other calls move C_j on a set of density p_c at most, forward calls not at all
            if j2 != j and j2[0] == 0:
                n = sum(Cj(g, F, j2, X) != Cj(g, C, j2, X) for F in E)
                assert n <= pc * N * j[0]
                st['mv'] += n > 0
    print('comb', r, c, s, l, st)


for a in ((2, 4, 2, 3, 1500, 6), (3, 3, 3, 2, 1500, 6), (3, 3, 2, 1, 1500, 6), (2, 3, 2, 4, 1200, 5)):
    comb(*a)


def layer(r, c, s, l, w, tr):  # exact norms in a layer block
    g = G(r, c, s, l)
    N = g.N
    nr = lambda M: np.linalg.norm(M, 2) if min(M.shape) else 0.0
    wr = [0, 0]
    big = 0
    for _ in range(tr):
        D = g.rec(random.randint(2, 4))
        L = random.sample(sorted({(0, e[0]) for e in D} | {(1, e[1]) for e in D}), w)
        X = [j[1] for j in L if j[0] == 0]
        C0 = dele(D, set(L))
        R = {C0}
        for j in L:
            R |= {F for C in R if dele(C, {j}) == C for F in ext(g, C, j)}
        R = sorted(R, key=sorted)
        ix = {F: i for i, F in enumerate(R)}
        n = len(R)
        O = []
        for j in L:
            eta = random.randrange(1, N)
            K = np.eye(n)
            d = np.zeros(n)
            for C in R:
                if dele(C, {j}) == C:
                    E = [ix[F] for F in ext(g, C, j)]
                    v = np.zeros(n)
                    v[ix[C]] = 1
                    v[E] = -len(E) ** -0.5
                    K -= np.outer(v, v)
                else:
                    e = next(iter(C - dele(C, {j})))
                    d[ix[C]] = (-1) ** bin(eta & e[1 - j[0]]).count('1')
            O.append(K @ (d[:, None] * K))
        suf = [np.eye(n)]
        for M in O[:0:-1]:
            suf.insert(0, suf[0] @ M)
        W = suf[0] @ O[0]
        B = np.array([g.bad(F) for F in R])
        Bj = [np.array([g.bad(dele(F, {j})) for F in R]) for j in L]
        Cm = [np.array([Cj(g, F, j, X) for F in R]) for j in L]
        r1 = [nr(M[B & ~c][:, ~B]) for M, c in zip(O, Cm)]
        r2 = [nr(M[B & c][:, ~B]) for M, c in zip(O, Cm)]
        rr = [nr(M[B][:, ~B]) for M in O]
        k1 = max(sum((B & ~b & ~c) * 1 for b, c in zip(Bj, Cm)))
        k2 = max(sum((B & ~b) * 1 for b in Bj))
        bd = (
            (k1 * sum(x * x for x in r1)) ** 0.5
            + (k2 * sum(x * x for x in r2)) ** 0.5
            + sum(x * nr(U[b][:, ~b]) + y * nr(U[c][:, ~c]) for x, y, U, b, c in zip(rr, r1, suf, Bj, Cm))
        )
        f = nr(W[B][:, ~B])
        assert f <= bd + 1e-9
        wr[0] = max(wr[0], f / bd if bd > 1e-9 else 0)
        ds = [g.cut(random.choice(sorted(D))[1])]
        T = [g.typ(F, ds) for F in R]
        I = np.array([len(t) == 1 for t in T])
        same = np.array([[a == b for b in T] for a in T]) & I[:, None] & I[None, :]
        W0 = np.eye(n)
        for M in O:
            W0 = (M * same) @ W0
        assert abs(W0 * ~same).max() < 1e-12
        if I.any():
            v = nr((W - W0)[I][:, I])
            bd = sum(nr((M * ~same)[I][:, I]) + nr(M[~I][:, I]) * nr(U[I][:, ~I]) for M, U in zip(O, suf))
            assert v <= bd + 1e-9
            wr[1] = max(wr[1], v / bd if bd > 1e-9 else 0)
            big += 1
    print('layer', r, c, s, l, w, 'ratios', np.round(wr, 3), 'with I', big)


layer(1, 2, 1, 2, 3, 40)
layer(2, 1, 2, 1, 3, 40)
layer(2, 2, 2, 2, 2, 40)
layer(1, 2, 1, 3, 3, 30)
