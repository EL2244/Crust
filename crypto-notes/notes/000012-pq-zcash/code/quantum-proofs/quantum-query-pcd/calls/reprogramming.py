# Lemma 15 (reprogramming by a swap) and the programming step Pl of Theorem 13, as exact operators, plain picture. d = 4
# is the claim, d = 3, 2 are controls.
# (a) the swap fixes uniform registers; (b) it commutes with calls off the event R that the cell meets B+; (c)
#     restricted to cells avoiding B(c), it nearly commutes with a step.
# A ratio is the norm of a commutator over its bound; inf means that the bound is zero and the commutator is not.
from operators import *

g = np.random.default_rng(3)
for p, m, d, Z, cells in [
    (3, 2, 4, [(2, 0), (0, 2), (2, 2)], None),
    (3, 2, 3, [(2, 0), (2, 1), (1, 2)], [[0, 2], [1], [3]]),
    (5, 2, 4, [(2, 0), (3, 0)], None),
    (7, 1, 3, [(2,), (3,), (4,)], None),
    (5, 2, 2, [(2, 0), (3, 0)], None),
    (7, 1, 2, [(2,), (3,)], None),
]:
    s = Mod(p, m, d, Z, cells)
    pts = Z + s.C
    nd = len(s.dims)
    eb = er = on = rc = rp = ea = 0
    n = 0
    sh = lambda mk: mk.reshape((1, s.nc) + (1,) * nd)
    for X in range(nd):
        Sw = lambda v: np.swapaxes(v, 0, 2 + X)
        v = s.rnd(g, (s.dims[X],))
        v[-1] = 0
        for Y in range(nd):
            v = v * s.Nn(Y)
        v /= nrm(v)
        mi = sh(s.miss[:, X])
        Sp = lambda x: np.where(mi, Sw(x), x)
        w = s.onc(np.outer(s.ph[X], s.ph[X]), X, v[0]) * mi[0]
        u = np.multiply.outer(s.ph[X], w)
        ea = max(ea, nrm(Sw(u) - u))
        for J in [(z,) for z in pts] + [tuple(pts[i] for i in g.choice(len(pts), 2, replace=False)) for _ in range(4)]:
            n += 1
            y0 = tuple(int(g.integers(p)) for _ in J)
            F = lambda x: s.Fhat(J, lambda ys, a: a * (ys == y0), x)
            R = sh(np.array([bool(set(s.cells[X]) & s.Bp(c, J)) for c in range(s.nc)]))
            K = sh(s.K(J)[:, X])
            dl = Sw(F(v)) - F(Sw(v))
            eb = max(eb, nrm(dl * ~R))
            on = max(on, nrm(dl * R))
            er = max(er, nrm(F(v * R) - F(v) * R))
            ph = {y: np.exp(2j * np.pi * g.random()) for y in product(range(p), repeat=len(J))}
            O = lambda x: s.Fhat(J, lambda ys, a: a * ph[ys], x)
            b = 2 * (nrm(v * K) + nrm(O(v) * K))
            a = nrm(Sp(O(v)) - O(Sp(v)))
            rc = max(rc, a / b if b > 1e-9 else (np.inf if a > 1e-9 else 0))
            e = np.zeros(s.dims[X])
            e[g.integers(s.dims[X] - 1)] = 1
            Pl = lambda x: s.onc(np.outer(e, s.ph[X]), X, x * mi)
            x = s.rnd(g, (1,))
            tb = {y: g.random() < 0.4 for y in ph}
            G = lambda t: s.Fhat(J, lambda ys, a: a * tb[ys], t)
            if not any(s.C[i] in J for i in s.cells[X]):
                b = nrm(x * K) + nrm(G(x) * K)
                a = nrm(G(Pl(x)) - Pl(G(x)))
                rp = max(rp, a / b if b > 1e-9 else (np.inf if a > 1e-9 else 0))
    print(
        f'p{p} m{m} d{d} cases {n}: (a) {ea:.0e}; (b) off R {eb:.0e}, [R,F] {er:.0e}, on R {on:.2f}; (c) ratio {rc:.2f}; Pl-G ratio {rp:.2f}',
        flush=True,
    )
