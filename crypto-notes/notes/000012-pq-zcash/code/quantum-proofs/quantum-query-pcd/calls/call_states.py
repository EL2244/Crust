# The identities and corrections in the proof of Theorem 14, on real states, with one-point cells and no transcript
# under a cell.
# A schedule is a string of queries (Q) and adaptive classical calls (C). S is the set of called points.
# G is the projector on a bad challenge (W on the page), and Q^S the projector on an empty cell (F^Q on the page).
# The tracked vectors have squared norms that sum to N(h) on a history h of weight n(h). 'one' is the largest N(h) /
# (n(h) Pr[h]), which may pass 1, and 'cut' is the largest sum of N(h) - n(h) Pr[h] over histories none of which extends
# another, which may not pass 0.
# usage: L | S|N p m d ud runs schedule...; ud = size of the phase register; N ignores the called points (control); d <
# 5 is a control
import sys
from tables import *

CTRL = sys.argv[1] == 'N'
from collections import defaultdict

nr = lambda v: float(np.vdot(v, v).real)


class St:
    def __init__(s, p, m, d, pts):
        s.A = A = Alg(p, m, d, pts)
        s.p = p
        R, piv = rref(A.V, p)
        assert piv[: A.nC] == list(range(A.nC))
        s.piv = piv
        s.r = r = len(piv)
        s.sh = (p,) * r
        gr = np.indices(s.sh)
        s.gr = gr
        # f(z) in primal coordinates
        s.f = [sum(int(R[i][z]) * gr[i] for i in range(r)) % p for z in range(len(A.P))]
        s.lab = list(product(range(p), repeat=r - A.nC))
        s._m = {}
        s._k = {}
        s.ax = tuple(range(r))

    def a(s, l):
        a = np.zeros(len(s.A.P), dtype=np.int64)
        a[s.piv[s.A.nC :]] = l
        return a

    def tab(s, S):
        S = frozenset(() if CTRL else S)
        if S not in s._m:
            A = s.A
            L = [A.loc(s.a(l), S) for l in s.lab]
            sh = (1,) * A.nC + s.sh[A.nC :]
            inB = [np.array([w in x[1] for x in L]).reshape(sh) for w in range(A.nC)]
            Q = [
                np.array([w in x[2] for x in L]).reshape(sh)
                & ((s.gr[w] + np.array([x[2].get(w, 0) for x in L]).reshape(sh)) % s.p == 0)
                for w in range(A.nC)
            ]
            s._m[S] = (L, inB, Q)
        return s._m[S]

    def K(s, S, z):
        k = (frozenset(S), z)
        if k not in s._k:
            L = s.tab(S)[0]
            A = s.A
            sh = (1,) * A.nC + s.sh[A.nC :]
            bp = [A.Bp(x[0], [z]) - x[1] for x in L]
            s._k[k] = [np.array([w in b for b in bp]).reshape(sh) for w in range(A.nC)]
        return s._k[k]

    def hat(s, v):
        return np.fft.fftn(v, axes=s.ax, norm='ortho')  # amplitude chi(phi(f)) sits at phi

    def un(s, v):
        return np.fft.ifftn(v, axes=s.ax, norm='ortho')


def empty_cell(p, m, d, pts, g, it):
    s = St(p, m, d, pts)
    A = s.A
    n = len(A.P)
    worst = 0
    cnt = 0
    for _ in range(it):
        S = list(g.choice(n, g.integers(0, 2), replace=False))
        J = list(g.choice(np.arange(A.nC, n), 1 if m == 1 else g.integers(1, 3), replace=False))
        w = int(g.integers(A.nC))
        if w in A.R(J) or w in A.R(S):
            continue
        G = s.f[w] == (sum(int(g.integers(p)) * s.f[z] for z in J) + int(g.integers(p))) % p
        Q = s.tab(S)[2][w]
        v = (g.normal(size=s.sh) + 0j) * Q
        for _ in range(12):
            v = s.hat(G * s.un(v)) * Q
            l = np.sqrt(nr(v))
            v /= l
        worst = max(worst, l * p)
        cnt += 1
    print('empty cell, Q^S: p,m,d', p, m, d, 'cases', cnt, 'max |GQ|^2/eps', round(worst, 3), flush=True)


def haar(g, n):
    return np.linalg.qr(g.normal(size=(n, n)) + 1j * g.normal(size=(n, n)))[0]


def play(s, Z, sched, seed, style, ud):
    A, p, nC = s.A, s.p, s.A.nC
    nz = len(Z)
    g = np.random.default_rng(seed)
    T = defaultdict(float)
    x = lambda M: M[..., None, None]
    G = []
    for w in range(nC):
        J = [z for z in g.permutation(np.arange(nC, len(A.P)))[:1]]
        assert w not in A.R(J)
        t = g.integers(p, size=p)
        G.append(x(s.f[w] == t[s.f[J[0]]]))
    ph = np.stack([np.stack([np.exp(2j * np.pi * (u * s.f[z] % p) / p) for u in range(ud)], -1) for z in Z], -2)

    def adv(h, v):
        q = np.random.default_rng([seed, len(h)] + list(h))
        U = haar(q, nz * ud)
        if style == 1:
            U = np.kron(
                np.eye(nz)[q.permutation(nz)] if len(h) > 1 else haar(q, nz), haar(q, ud)
            )  # keeps the point register entangled with the label
        if style == 2:
            U = np.kron(
                np.eye(nz) if len(h) > 1 and q.random() < 0.5 else haar(q, nz), np.roll(np.eye(ud), len(h) == 1, 0)
            )  # phase 1 always: every query loads
        return (v.reshape(-1, nz * ud) @ U.T).reshape(v.shape)

    mk = lambda M, v: s.un(x(M) * s.hat(v))

    def reset(w, y, psi, S, S0, v, ops, run):
        Q = s.tab(S)[2][w]
        u = mk(s.tab(S0)[1][w] & ~s.tab(S)[1][w], v)
        for o in ops:
            u = o(u)
        e = mk(Q, u)
        Np = psi - mk(Q, psi)
        T['id reset'] = max(T['id reset'], nr(y - Np - e))
        T['FRv', run] += nr(u)
        T['G reset', run] += nr(G[w] * e)
        return Np

    def excess(psi, y, n):
        N = sum(nr(t) for t in y.values()) + (nC - len(y)) * nr(psi)
        if n * nr(psi) > 1e-9:
            T['one'] = max(T['one'], N / (n * nr(psi)))
        return N - n * nr(psi)

    def go(i, h, psi, y, S, S0, v, ops, run):
        if nr(psi) + sum(nr(t) for t in y.values()) < 1e-14:
            return 0.0
        here = excess(psi, y, i)
        if i == len(sched) or sched[i] == 'Q':
            y = {w: reset(w, t, psi, S, S0, v, ops, run) for w, t in y.items()}
        if i == len(sched):
            Q0 = s.tab([])[2]
            for w in range(nC):
                N = psi - mk(Q0[w], psi)
                NS = y.get(w, psi)
                QS = s.tab(S)[2][w]
                a = mk(QS, N)
                b = mk(Q0[w], NS)
                T['id end'] = max(T['id end'], nr(N - NS - a + b))
                T['end a'] += nr(G[w] * a)
                T['end b'] += nr(G[w] * b)
                T['Phi'] += nr(G[w] * N)
                T['PhiS'] += nr(G[w] * NS)
                T['cnt'] += nr(NS)
            return here
        h = h + [i]
        ad = lambda t, h=h: adv(h, t)
        psi = ad(psi)
        y = {w: ad(t) for w, t in y.items()}
        if sched[i] == 'Q':
            o = psi * ph
            y1, y2 = {}, {}
            for w in y:
                M = np.stack([np.broadcast_to(s.tab(S)[2][w] & s.K(S, z)[w], s.sh) for z in Z], -1)[..., None]
                a = s.un(M * s.hat(psi))
                b = s.un(M * s.hat(o))
                y1[w] = y[w] + a
                y2[w] = o - mk(s.tab(S)[2][w], o)
                T['id query'] = max(T['id query'], nr(y2[w] - (y[w] + a) * ph + b))
                T['G qa', i] += nr(G[w] * a)
                T['G qb', i] += nr(G[w] * b)
            return max(here, excess(psi, y1, i + 1), go(i + 1, h, o, y2, S, S, o, [], run + 1))
        below = 0.0
        for j, z in enumerate(Z):
            e = np.zeros((nz, 1))
            e[j] = 1
            pz = lambda t, e=e: t * e
            ps = pz(psi)
            yz = {w: pz(t) for w, t in y.items()}
            S2 = S + [z]
            op = ops + [ad, pz]
            for w in list(yz):
                if w in A.R(S2):
                    Np = reset(w, yz.pop(w), ps, S, S0, v, op, run)
                    T['G enter'] += nr(G[w] * (ps - Np))
                    T['enter'] += nr(ps)
                else:
                    T['p', run] += nr(x(s.tab(S)[1][w] & ~s.tab(S2)[1][w]) * s.hat(ps))
            sub = 0.0
            for a in range(p):
                pa = lambda t, M=x(s.f[z] == a): t * M
                sub += go(i + 1, h + [j, a], pa(ps), {w: pa(t) for w, t in yz.items()}, S2, S0, v, op + [pa], run)
            below += max(excess(ps, yz, i + 1), sub)
        return max(here, below)

    psi = np.zeros(s.sh + (nz, ud), dtype=complex)
    psi[..., 0, 0] = p ** (-s.r / 2)
    cut = go(0, [], psi, {w: 0 * psi for w in range(nC)}, [], [], psi, [], 0)
    nq, nc = sched.count('Q'), sched.count('C')
    n = nq + nc
    runs = range(nq + 1)
    return dict(
        ids=max(T['id reset'], T['id end'], T['id query']),
        FRp=max(abs(T['FRv', r] - T['p', r]) for r in runs),
        pmax=max(T['p', r] for r in runs),
        p_nF=sum(T['p', r] for r in runs) / nq,
        reset=max([T['G reset', r] * p / T['p', r] for r in runs if T['p', r] > 1e-9] + [0]),
        query=max(max(T['G qa', i], T['G qb', i]) * p for i in range(n)),
        enter=T['G enter'] * p / max(nc, 1),
        enterC=T['enter'] / max(nc, 1),
        end=max(T['end a'], T['end b']) * p / n,
        cnt=T['cnt'] / n,
        one=T['one'],
        cut=round(cut, 9),
        Phi=T['Phi'] * p / (3 * nq + nc**0.5 + 2 * n**0.5) ** 2,
        PhiS=T['PhiS'] * p / (3 * nq + nc**0.5) ** 2,
    )


if sys.argv[1] == 'L':
    g = np.random.default_rng(1)
    for d in (5, 4, 3):
        empty_cell(7, 1, d, None, g, 40 if d == 5 else 80)
    empty_cell(3, 2, 5, None, g, 40)
else:
    p, m, d, ud, its = map(int, sys.argv[2:7])
    s = St(p, m, d, [(2, 0), (0, 2), (2, 2)] if m == 2 else None)
    mx = defaultdict(float)
    c = 0
    for sched in sys.argv[7:]:
        for seed in range(its):
            g = np.random.default_rng(seed + 99)
            n = len(s.A.P)
            nC = s.A.nC
            Z = list(map(int, g.choice(np.arange(nC, n), 2 if seed % 3 else 3, replace=False)))
            if seed % 3:
                Z.append(int(g.integers(nC)))
            for k, v in play(s, Z, sched, seed, seed % 4 if seed % 4 < 3 else 2, ud).items():
                mx[k] = max(mx[k], v)
            c += 1
    print(
        'control:' if CTRL else 'second locator:',
        'p,m,d',
        p,
        m,
        d,
        'runs',
        c,
        sys.argv[7:],
        {k: float('%.3g' % v) for k, v in mx.items()},
        flush=True,
    )
