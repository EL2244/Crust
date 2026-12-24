# Facts (a) and (c) in the proof of Theorem 14, on all states (real or not) in the compressed picture of operators.py:
# |G Q^S|^2 <= eps, and Q^S commutes with projectors on other cells. d = 4 is a control.
# S is the set of called points, G the projector on a bad challenge (W on the page), Q^S that on an empty cell (F^Q on
# the page).
from operators import *
import tables

g = np.random.default_rng(3)


def run(p, m, d, Z, cells, it):
    M = Mod(p, m, d, Z, cells)
    A = tables.Alg(p, m, d, Z)
    co = {}
    for a in product(range(p), repeat=len(Z)):
        co.setdefault(M.cls(sum(x * M.ev(z) for x, z in zip(a, Z)) % p), a)
    worst = 0
    com = 0
    cnt = 0
    loaded = 0
    for _ in range(it):
        S = [int(g.integers(len(A.P)))]
        J = [A.P[int(g.integers(A.nC, len(A.P)))]]
        X = int(g.integers(len(M.cells)))
        cell = M.cells[X]
        if set(cell) & (A.R(S) | A.R([A.ix[J[0]]])):
            continue
        vec = np.zeros((M.nc, M.dims[X]), dtype=complex)
        for c in range(M.nc):
            ps = A.loc(np.array([0] * A.nC + list(co[c])), S)[2]
            if all(x in ps for x in cell):
                o = M.psi(M.rep[c])
                vec[c, :-1] = [M.w ** (sum((o[x] - ps[x]) * y for x, y in zip(cell, h)) % p) for h in M.vals[X]]
                loaded += not M.miss[c, X]
        vec /= np.sqrt(M.dims[X] - 1)
        sh = (M.nc,) + tuple(-1 if i == X else 1 for i in range(len(M.dims)))
        vec = vec.reshape(sh)
        Q = lambda v: M.Cj(vec * (vec.conj() * M.Cj(v)).sum(axis=1 + X, keepdims=True))
        lam = [int(g.integers(1, p)) for _ in cell]
        k, k0 = int(g.integers(p)), int(g.integers(p))
        G = lambda v: M.F(
            J + [M.C[x] for x in cell],
            lambda ys, u: u * ((sum(l * y for l, y in zip(lam, ys[1:])) - k * ys[0] - k0) % p == 0),
            v,
        )
        worst = max(worst, p * top(lambda v: Q(G(Q(v))), M.rnd(g), 10))
        cnt += 1
        if len(M.cells) > 1:
            Y = (X + 1) % len(M.cells)
            Pt = M.diag(Y, g.integers(2, size=M.dims[Y]))
            v = M.rnd(g)
            com = max(com, nrm(Q(Pt * v) - Pt * Q(v)))
    print(
        p,
        m,
        d,
        cells,
        'cases',
        cnt,
        'max |G Q^S|^2/eps',
        round(worst, 3),
        '|[P_t,Q^S]|',
        float('%.1g' % com),
        'labels with xi in B(c) but in Q^S',
        loaded,
        flush=True,
    )


run(3, 2, 5, [(2, 0), (0, 2), (2, 2)], None, 25)
run(3, 2, 5, [(2, 0), (2, 1), (2, 2)], [[0, 1], [2], [3]], 25)
run(7, 1, 4, [(2,), (3,), (4,), (5,)], None, 25)
run(7, 1, 5, [(2,), (3,), (4,), (5,)], None, 8)
