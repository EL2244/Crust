# one_run_algebra.py SEEDS: checks the algebra in the proof of Lemma 6(c), on records of an ideal permutation of 18
# points.
# The inner part is the value mod 6 and the digest the value div 6. Paths have at most 3 pairs, and a program makes
# three queries.
# A superposed query adds the inner part to the register r. The size is too small to test the lemma's constants.
# README.md explains the output. The fields ns, c1 and cross describe the run and need not be 0.
import random, sys, numpy as np
from collections import defaultdict as dd

n = 18
inn = lambda v: v % 6
cut = lambda v: v // 6
v0 = 0


def bad(D):
    P = [((), v0)]
    F = P
    for _ in range(3):
        F = [(p + (e,), e[1]) for p, v in F for e in D if inn(e[0]) == inn(v)]
        P = P + F
    c = [cut(v) for p, v in P if p]
    i = [inn(v) for p, v in P if len(p) < 3]
    return len(set(c)) < len(c) or len(set(i)) < len(i)


def blocks(S, adr):
    B = dd(dict)
    for (w, r, D, L), a in S.items():
        d, l = adr(w, r, L)
        e = [x for x in D if x[d] == l]
        C = tuple(x for x in D if x[d] != l)
        B[w, r, L, d, l, C][e[0][1 - d] if e else None] = a
    return B


def sets(d, C, L):
    fr = [v for v in range(n) if all(x[1 - d] != v for x in C)]
    A = {inn(v0)} | {inn(x[1]) for x in C} | ({inn(x[0]) for x in C} if d == 0 else set())
    SL = {v for v in fr if d == 0 and any(x[0] < 2 and cut(v) == cut(x[2]) for x in L)}
    S = {v for v in fr if inn(v) in A or d == 0 and any(cut(v) == cut(x[1]) for x in C)}
    return fr, S, SL


def refl(v, fr):
    z = v.get(None, 0) - sum(v.get(y, 0) for y in fr) / len(fr) ** 0.5
    o = dict(v)
    o[None] = o.get(None, 0) - z
    for y in fr:
        o[y] = o.get(y, 0) + z / len(fr) ** 0.5
    return o


pr = lambda d, l, y: (l, y) if d == 0 else (y, l)


def step(S, kind, adr, mode, st=None):  # mode U, 0 (psi0) or a piece A1 A2 B C Q of U - 0
    O = dd(complex)
    for (w, r, L, d, l, C), v in blocks(S, adr).items():
        lg = [x for x in L if x[1 + d] == l]
        fr, Sp, SL = sets(d, C, L)
        if lg:
            if mode in 'U0':
                for y, a in v.items():
                    assert y == lg[0][2 - d]
                    O[
                        w,
                        (r + y) % 6 if kind == 'Q' else r,
                        tuple(sorted(C + (pr(d, l, y),))),
                        L + (((2, 99, 99),) if kind == 'L' else ()),
                    ] += a
            continue
        if kind == 'Q':
            if mode not in 'U0Q':
                continue
            for y, a in refl(v, fr).items():
                if y is None or abs(a) < 1e-15:
                    continue
                for y2, b in refl({y: a}, fr).items():
                    D = C if y2 is None else tuple(sorted(C + (pr(d, l, y2),)))
                    if mode == 'U' or (mode == 'Q') == bad(D):
                        O[w, (r + y) % 6, D, L] += b
            continue
        if mode == 'Q':
            continue
        off = [y for y in fr if y not in Sp]
        m = len(Sp) / len(fr)
        u = len(fr) ** -0.5
        z = v.get(None, 0) - sum(v.get(y, 0) for y in fr) * u
        mu = sum(v.get(y, 0) for y in Sp) * u
        if mode == 'U':
            o = refl(v, fr)
        elif mode == '0':
            o = refl(v, off)
        elif mode == 'A1':
            o = {y: u * z for y in SL}
        elif mode == 'A2':
            o = {y: u * z for y in Sp - SL}
        elif mode == 'B':
            o = {y: -u * mu for y in off}
        else:
            z0 = v.get(None, 0) - sum(v.get(y, 0) for y in off) / len(off) ** 0.5
            z1 = z + mu
            o = {y: u * z1 - z0 / len(off) ** 0.5 for y in off}
        if st is not None:
            nv = sum(abs(a) ** 2 for a in v.values())
            no = sum(abs(a) ** 2 for y, a in o.items())
            ns = sum(abs(v.get(y, 0)) ** 2 for y in Sp)
            th = 1 - (1 - m) ** 0.5
            b = {
                'A1': 2 * len(SL) * u * u * nv,
                'A2': 2 * len(Sp - SL) * u * u * nv,
                'B': 2 * m * ns,
                'C': 8 * th * th * nv,
            }[mode]
            st['over'] += no > b + 1e-12
            st['ns'] += ns * (mode == 'B')
        for y, a in o.items():
            if y is not None and abs(a) > 1e-15:
                x = pr(d, l, y)
                O[w, r, tuple(sorted(C + (x,))), L + ((d,) + x,)] += a
    return O


def mix(S, sd):
    O = dd(complex)
    U = {}
    for (w, r, D, L), a in S.items():
        k = (r & 1, L)
        if k not in U:
            g = np.random.default_rng(abs(hash((sd, k))) % 2**32)
            U[k] = np.linalg.qr(g.normal(size=(2, 2)) + 1j * g.normal(size=(2, 2)))[0]
        for w2 in (0, 1):
            O[w2, r, D, L] += U[k][w2, w] * a
    return O


cnt = lambda L: [i for i, x in enumerate(L) if x[0] == 0 and any(y[0] < 2 and cut(y[2]) == cut(x[2]) for y in L[:i])]
ip = lambda a, b: sum(np.conj(v) * b.get(k, 0) for k, v in a.items())


def run(sd, prog):
    R = random.Random(sd)
    A = []
    for k in prog:
        c = [(R.random() < 0.25, R.randrange(5), R.randrange(3) * 6, R.randrange(n)) for _ in (0, 1)]

        def adr(w, r, L, c=c):
            d, m, o, z = c[w]
            p = [x for x in L if x[0] < 2]
            l = [o, o + r, 7, o + inn(p[-1][2]) if p else 6, 7][m]
            return (1, [z, o + r][m & 1]) if d else (0, l)

        A.append(adr)
    x = prog.count('Q')
    st = dd(float)
    U = Z = {(0, 0, (), ()): 1}
    P = [(('R', 0, 0), dd(complex))]
    q = 0
    for t, k in enumerate(prog):
        U = mix(U, (sd, t))
        Z = mix(Z, (sd, t))
        P = [(a, step(mix(s, (sd, t)), k, A[t], 'U')) for a, s in P]
        q += k == 'Q'
        for m in ('A1', 'A2', 'B', 'C', 'Q'):
            e = step(Z, k, A[t], m, st)
            if m == 'A1':
                for j in range(5):
                    P.append((('A1', t, j), {u: a for u, a in e.items() if len(cnt(u[3])) == j}))
                    st['k'] += j not in range(1, q + 2) and bool(P[-1][1])
            else:
                for u, a in e.items():
                    P[0][1][u] += a
        U = step(U, k, A[t], 'U')
        Z = step(Z, k, A[t], '0')
        for (w, r, D, L), a in Z.items():
            if abs(a) > 1e-12:
                st['bad'] += bad(D)
                st['inv'] += len([e for e in D if (0,) + e not in L and (1,) + e not in L]) + len(cnt(L)) > q
                st['c1'] += len(cnt(L)) > 0
    S = dd(complex, U)
    for s in [Z] + [s for a, s in P]:
        for u, a in s.items():
            S[u] -= a
    st['id'] = ip(S, S).real
    st['nsx'] = st['ns'] > x + 1e-9
    a1 = [(a, s) for a, s in P if a[0] == 'A1' and s]
    st['orth'] = max([abs(ip(s, u)) for a, s in a1 for b, u in a1 if a[1] < b[1] and a[2] == b[2]] + [0])
    st['cross'] = max([abs(ip(s, u)) for a, s in a1 for b, u in a1 if a[1] < b[1] and a[2] != b[2]] + [0])
    return st


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: one_run_algebra.py SEEDS')
    J = [(s, p) for p in ('LLL', 'LQL', 'QLL', 'QQL', 'QLQ') for s in range(int(sys.argv[1]))]
    o = [run(*j) for j in J]
    for pg in dict.fromkeys(p for s, p in J):
        r = [u for (s, p), u in zip(J, o) if p == pg]
        print(
            pg,
            len(r),
            {
                k: float('%.2g' % max(u[k] for u in r))
                for k in ('id', 'bad', 'inv', 'over', 'k', 'nsx', 'orth', 'ns', 'c1', 'cross')
            },
        )
