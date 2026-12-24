# operator-level model: F = F_p, formal polynomials of individual degree d in m variables
import numpy as np, itertools
from itertools import product


def rref(M, p):
    M = np.array(M, dtype=np.int64) % p
    piv = []
    k = 0
    for c in range(M.shape[1]):
        r = [i for i in range(k, M.shape[0]) if M[i, c]]
        if not r:
            continue
        M[[k, r[0]]] = M[[r[0], k]]
        M[k] = M[k] * pow(int(M[k, c]), -1, p) % p
        for i in range(M.shape[0]):
            if i != k and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[k]) % p
        piv.append(c)
        k += 1
    return M[:k], piv


def null(M, p):  # rows x with M x = 0
    n = M.shape[1]
    R, piv = rref(M, p)
    o = []
    for f in range(n):
        if f in piv:
            continue
        x = np.zeros(n, dtype=np.int64)
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = -R[i, f] % p
        o.append(x)
    return o


class Mod:
    def __init__(s, p, m, d, Z, cells=None):
        s.p = p
        s.C = list(product((0, 1), repeat=m))
        nC = len(s.C)
        s.cells = cells or [[i] for i in range(nC)]

        def uni(l):
            a = np.zeros(d + 1, dtype=np.int64)
            a[: len(l)] = l
            return a % p

        def tens(fs):
            t = np.array(1, dtype=np.int64)
            for f in fs:
                t = np.multiply.outer(t, f) % p
            return t

        lin = {0: [1, -1], 1: [0, 1]}

        def basis(D):
            return [lin[0], lin[1]] + [[0] * (i + 1) + [1, -1] for i in range(D - 1)]  # 1-X, X, X^i X(1-X)

        mulu = lambda a, b: list(np.convolve(a, b) % p)
        s.Nb = np.array(
            [tens([uni(basis(d)[i]) for i in ix]).ravel() for ix in product(range(d + 1), repeat=m) if max(ix) > 1]
        )
        WN = [ix for ix in product(range(d), repeat=m) if max(ix) > 1]
        s.EW = np.array(
            [[tens([uni(mulu(lin[w[k]], basis(d - 1)[ix[k]])) for k in range(m)]).ravel() for ix in WN] for w in s.C]
        ).reshape(nC, len(WN), (d + 1) ** m)
        s.EE = np.array([[tens([uni(mulu(lin[w[k]], lin[x[k]])) for k in range(m)]).ravel() for x in s.C] for w in s.C])
        s.E1 = np.array([tens([uni(lin[b]) for b in w]).ravel() for w in s.C])
        s.ev = lambda z: tens([np.array([pow(x, i, p) for i in range(d + 1)]) for x in z]).ravel()
        s.u = lambda z: s.E1 @ s.ev(z) % p
        s.lab = {}
        s.rep = []
        for a in product(range(p), repeat=len(Z)):
            ph = sum(x * s.ev(z) for x, z in zip(a, Z)) % p
            k = tuple(s.Nb @ ph % p)
            if k not in s.lab:
                s.lab[k] = len(s.rep)
                s.rep.append(ph)
        s.nc = len(s.rep)
        s.U = []
        s.B = []
        s.q = []
        for ph in s.rep:
            R = (s.EW @ ph % p).T if len(WN) else np.zeros((1, nC), dtype=np.int64)  # rows span U(c)
            Ur, piv = rref(R, p)
            s.U.append(Ur)
            s.B.append(set(piv))
            I = null(R, p)
            q = {}
            for w in range(nC):
                if w in piv:
                    continue
                x = next(x for x in I if x[w])
                q[w] = x * pow(int(x[w]), -1, p) % p
            s.q.append(q)
        s.dims = [p ** len(X) + 1 for X in s.cells]
        s.shape = (s.nc, *s.dims)
        s.w = np.exp(2j * np.pi / p)
        s.vals = [list(product(range(p), repeat=len(X))) for X in s.cells]
        s.S = []
        s.ph = []
        for D in s.dims:
            ph = np.ones(D) / np.sqrt(D - 1)
            ph[-1] = 0
            a = ph.copy()
            a[-1] = -1
            s.S.append(np.eye(D) - np.outer(a, a))
            s.ph.append(ph)
        s.miss = np.array([[not (set(X) & B) for X in s.cells] for B in s.B])
        s._U = {}

    def cls(s, ph):
        return s.lab[tuple(s.Nb @ ph % s.p)]

    def psi(s, ph):
        c = s.cls(ph)
        return np.array(
            [(s.q[c][w] @ (s.EE[:, w] @ ph) if w in s.q[c] else s.E1[w] @ ph) % s.p for w in range(len(s.C))]
        )

    def chtab(s, e):
        to = []
        P = np.zeros(s.shape, dtype=complex)
        be = []
        for c, ph in enumerate(s.rep):
            to.append(s.cls(ph + e))
            b = (s.psi((ph + e) % s.p) - s.psi(ph)) % s.p
            be.append(b)
            t = np.array(1 + 0j)
            for X, vl in zip(s.cells, s.vals):
                t = np.multiply.outer(
                    t, np.array([s.w ** (sum(b[x] * y for x, y in zip(X, h)) % s.p) for h in vl] + [1])
                )
            P[c] = t
        return np.argsort(to), P, np.array(be), to

    def Uz(s, z, v):  # v[..., c, cells]
        if z not in s._U:
            s._U[z] = s.chtab(s.ev(z))
        inv, P, _, _ = s._U[z]
        return np.take(v * P, inv, axis=v.ndim - len(s.shape))

    def split(s, z, v):
        pw = [v]
        for _ in range(s.p - 1):
            pw.append(s.Uz(z, pw[-1]))
        return [sum(s.w ** (-k * y) * pw[k] for k in range(s.p)) / s.p for y in range(s.p)]

    def Fhat(s, J, fn, v, ys=()):  # fn(ys, vec) -> vec
        if not J:
            return fn(ys, v)
        return sum(s.Fhat(J[1:], fn, x, ys + (y,)) for y, x in enumerate(s.split(J[0], v)))

    def onc(s, mat, X, v):
        ax = v.ndim - len(s.dims) + X
        return np.moveaxis(np.tensordot(mat, v, axes=(1, ax)), 0, ax)

    def ctrlS(s, mask, v):  # mask[c,X]
        for X in range(len(s.cells)):
            mk = mask[:, X].reshape((s.nc,) + (1,) * len(s.dims))
            v = np.where(mk, s.onc(s.S[X], X, v), v)
        return v

    def Cj(s, v):
        return s.ctrlS(s.miss, v)

    def F(s, J, fn, v):
        return s.Cj(s.Fhat(J, fn, s.Cj(v)))

    def Bp(s, c, J):
        rows = list(s.U[c]) + [s.u(z) for z in J if z not in s.C]
        return (set(rref(rows, s.p)[1]) if rows else set()) | {s.C.index(z) for z in J if z in s.C}

    def K(s, J):
        return np.array(
            [[bool(set(X) & s.Bp(c, J)) and s.miss[c, i] for i, X in enumerate(s.cells)] for c in range(s.nc)]
        )

    def diag(s, X, vec):
        return np.array(vec).reshape((1,) + tuple(-1 if i == X else 1 for i in range(len(s.dims))))

    def Nn(s, X):
        return s.diag(X, [1] * (s.dims[X] - 1) + [0])

    def rnd(s, g, pre=()):
        v = g.normal(size=pre + s.shape) + 1j * g.normal(size=pre + s.shape)
        return v / np.linalg.norm(v)


nrm = np.linalg.norm


def top(op, v, it=25):  # top eigenvalue of a PSD operator
    l = 0
    for _ in range(it):
        w = op(v)
        l2 = nrm(w)
        if l2 < 1e-12:
            return 0.0
        v = w / l2
        if abs(l2 - l) < 1e-9:
            break
        l = l2
    return l2
