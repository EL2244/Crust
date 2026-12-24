# second locator, relative to a set S of called points, on value tables. F_p, formal individual degree d
import numpy as np
from itertools import product


def rref(M, p):
    M = [list(map(int, r)) for r in M]
    piv = []
    k = 0
    for c in range(len(M[0]) if M else 0):
        r = next((i for i in range(k, len(M)) if M[i][c] % p), None)
        if r is None:
            continue
        M[k], M[r] = M[r], M[k]
        iv = pow(M[k][c], -1, p)
        M[k] = [x * iv % p for x in M[k]]
        for i in range(len(M)):
            if i != k and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[k])]
        piv.append(c)
        k += 1
        if k == len(M):
            break
    return M[:k], piv


def null(M, n, p):
    R, piv = rref(M, p)
    o = []
    for f in range(n):
        if f not in piv:
            x = [0] * n
            x[f] = 1
            for i, c in enumerate(piv):
                x[c] = -R[i][f] % p
            o.append(x)
    return o


class Alg:
    def __init__(s, p, m, d, pts=None):
        s.p, s.m, s.d = p, m, d
        s.C = list(product((0, 1), repeat=m))
        s.nC = len(s.C)
        s.P = s.C + [z for z in (pts or product(range(p), repeat=m)) if z not in s.C]
        s.ix = {z: i for i, z in enumerate(s.P)}
        b = lambda i, x: (1 - x) % p if i == 0 else x if i == 1 else pow(x, i - 1, p) * (1 - x) % p
        val = lambda ix: [int(np.prod([b(i, x) for i, x in zip(ix, z)], dtype=object)) % p for z in s.P]
        s.EQ = np.array([val(w) for w in s.C])
        red = lambda D, k: np.array(
            rref([val(ix) for ix in product(range(D + 1), repeat=m) if max(ix) >= k], p)[0]
        ).reshape(-1, len(s.P))
        s.WN = red(d - 1, 2)
        s.V = red(d, 0)
        s._w = {}
        s._r = {}

    def WS(s, S):
        S = frozenset(z for z in S if z >= s.nC)
        if S not in s._w:
            K = null(s.WN[:, sorted(S)].T, len(s.WN), s.p) if S else np.eye(len(s.WN), dtype=int)
            s._w[S] = (np.array(K, dtype=np.int64).reshape(-1, len(s.WN)) @ s.WN) % s.p
        return s._w[S]

    def van(s, S):
        S = frozenset(S)
        if S not in s._r:
            I = null(s.EQ[:, sorted(S)].T, s.nC, s.p) if S else [list(r) for r in np.eye(s.nC, dtype=int)]
            s._r[S] = (I, {w for w in range(s.nC) if all(x[w] == 0 for x in I)})
        return s._r[S]

    def R(s, S):
        return s.van(S)[1]

    def U(s, a, S):
        return rref((s.WS(S) * a % s.p) @ s.EQ.T % s.p, s.p)

    def pick(s, I, w, g):
        while 1:
            x = (g.integers(s.p, size=len(I)) @ np.array(I)) % s.p if g else np.array(next(y for y in I if y[w]))
            if x[w]:
                return x * pow(int(x[w]), -1, s.p) % s.p

    def loc(s, a, S, g=None):  # B(U_S), psi^S on points outside B and R(S)
        U, B = s.U(a, S)
        I = null(U, s.nC, s.p) if U else [list(r) for r in np.eye(s.nC, dtype=int)]
        IS, R = s.van(S)
        ps = {}
        for w in range(s.nC):
            if w not in B and w not in R:
                ps[w] = int(
                    (a * ((s.pick(I, w, g) @ s.EQ) % s.p) * ((s.pick(IS, w, g) @ s.EQ) % s.p) % s.p * s.EQ[w]).sum()
                    % s.p
                )
        return U, set(B), ps

    def Bp(s, U, J):
        return set(rref(U + [list(s.EQ[:, z]) for z in J if z >= s.nC], s.p)[1]) | {z for z in J if z < s.nC}
