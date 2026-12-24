# small prime-field tools; labels phi in V_d^* as tensors over monomials
import numpy as np, itertools, random


def rowpiv(M, p):
    "rows not in the span of earlier rows; for the others q = e_w - sum_{x<w} with q^T M = 0"
    n = M.shape[0]
    basis = []
    piv = []
    qs = {}
    for w in range(n):
        r = M[w].copy() % p
        q = np.zeros(n, dtype=np.int64)
        q[w] = 1
        for c, br, bq in basis:
            if r[c]:
                f = int(r[c])
                r = (r - f * br) % p
                q = (q - f * bq) % p
        nz = np.flatnonzero(r)
        if len(nz):
            c = nz[0]
            i = pow(int(r[c]), -1, p)
            basis.append((c, r * i % p, q * i % p))
            piv.append(w)
        else:
            qs[w] = q
    return piv, qs


def lastdep(M, p):
    "q with q[-1]=1, q^T M=0, or None"
    piv, qs = rowpiv(M, p)
    return qs.get(M.shape[0] - 1)


def inspan(rows, v, p):
    return lastdep(np.vstack(list(rows) + [v]), p) is not None


def pmul(a, b, p):
    return np.convolve(a, b) % p


def pad(a, n):
    return np.concatenate([a, np.zeros(n - len(a), dtype=np.int64)])


class Model:
    def __init__(s, p, m, d):
        s.p, s.m, s.d = p, m, d
        s.N = 2**m
        eq = [np.array([1, p - 1]), np.array([0, 1])]
        s.cube = list(itertools.product((0, 1), repeat=m))
        s.E = np.array([pad(e, d + 1) for e in eq])
        b = d - 1
        bas = list(eq) + [pmul(np.array([0, 1, p - 1]), np.array([0] * i + [1]), p) for i in range(b - 1)]
        s.P = np.array([[pad(pmul(e, n, p), d + 1) for n in bas] for e in eq])
        s.nb = len(bas)
        idx = list(itertools.product(range(s.nb), repeat=m))
        s.off = np.array([i for i, n in enumerate(idx) if max(n) > 1], dtype=int)
        s.on = np.array([idx.index(w) for w in s.cube])

    def ev(s, z):
        t = np.ones((), dtype=np.int64)
        for x in z:
            t = np.multiply.outer(t, np.array([pow(x, i, s.p) for i in range(s.d + 1)])) % s.p
        return t

    def v(s, z):
        t = np.ones((), dtype=np.int64)
        for x in z:
            t = np.multiply.outer(t, np.array([(1 - x) % s.p, x % s.p])) % s.p
        return t.reshape(-1)

    def con(s, phi, P):
        t = phi
        k = P.ndim - 1
        for _ in range(s.m):
            t = np.tensordot(t, P, axes=([0], [k])) % s.p
        perm = [j * k + i for i in range(k) for j in range(s.m)]
        return t.transpose(perm).reshape([P.shape[i] ** s.m for i in range(k)])

    def loc(s, phi, extra=(), rnd=None):
        "B (with columns v_z, z in extra, appended) and psi off B; rnd: also draw other admissible q and count mismatches"
        p = s.p
        F = s.con(phi, s.P)
        X = np.array([s.v(z) for z in extra], dtype=np.int64).reshape(len(extra), s.N).T
        psi = {}
        bad = 0
        piv, qs = rowpiv(np.hstack([F[:, s.off], X]), p)
        B = set(piv)
        for w, q in qs.items():
            psi[w] = int(q @ F[:, s.on[w]] % p)
            if rnd:
                q2 = q.copy()
                for x, r in qs.items():
                    if x != w:
                        q2 = (q2 + rnd.randrange(p) * r) % p
                assert q2[w] == 1
                bad += int(q2 @ F[:, s.on[w]] % p) != psi[w]
        return B, psi, bad

    def full(s, phi):
        B, psi, _ = s.loc(phi)
        raw = s.con(phi, s.E)
        return B, np.array([psi[w] if w in psi else int(raw[w]) for w in range(s.N)])

    def R(s, J):
        rows = [s.v(z) for z in J]
        I = np.eye(s.N, dtype=np.int64)
        return {w for w in range(s.N) if inspan(rows, I[w], s.p)}

    def iscube(s, z):
        return all(x in (0, 1) for x in z)

    def point(s, r, mode, ctx):
        p, m = s.p, s.m
        if mode == 'rand':
            return tuple(r.randrange(p) for _ in range(m))
        if mode == 'cube':
            return r.choice(s.cube)
        if mode == 'edge':
            z = list(r.choice(s.cube))
            z[r.randrange(m)] = r.randrange(2, p)
            return tuple(z)
        if mode == 'line':
            z = list(ctx[0])
            z[ctx[1]] = r.randrange(p)
            return tuple(z)
        if mode == 'grid':
            return tuple(r.choice(ctx[2][i]) for i in range(m))


def nullspace(A, p):
    "left kernel of A"
    piv, qs = rowpiv(A, p)
    return list(qs.values())
