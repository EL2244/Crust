# Second locator on labels: invariance under called points, monotonicity, cube shifts (L0), cosets of a step (L1),
# unlocated points (L2), cell count. d = 5 is the claim, d = 4, 3 are controls.
import sys
from tables import *
from collections import Counter


def run(p, m, d, it, seed):
    A = Alg(p, m, d)
    g = np.random.default_rng(seed)
    c = Counter()
    n = len(A.P)

    def pts(k, base, ax):
        o = []
        for _ in range(k):
            z = list(base)
            r = g.random()
            if r < 0.55:
                z[ax] = int(g.integers(p))
            elif r < 0.75:
                t = int(g.integers(p))
                z = [(x + t * (1 - 2 * x)) % p for x in base]
            elif r < 0.9:
                z = [int(g.integers(p)) if g.random() < 0.5 else int(g.integers(2)) for _ in z]
            else:
                z = [int(g.integers(2)) for _ in z]
            o.append(A.ix[tuple(z)])
        return o

    def E(J):
        e = np.zeros(n, dtype=np.int64)
        for z in J:
            e[z] = g.integers(p)
        return e

    for _ in range(it):
        base = [int(g.integers(2)) for _ in range(m)]
        ax = int(g.integers(m))
        Q = pts(int(g.integers(0, 6)), base, ax)
        S = pts(int(g.integers(0, 3)), base, ax)
        J = pts(int(g.integers(1, 3)), base, ax)
        S2 = S + pts(1, base, ax)
        a = (E(Q) + E(S)) % p
        U, B, ps = A.loc(a, S)
        c['trials'] += 1
        c['psi defined'] += len(ps)
        c['q-dep'] += A.loc(a, S, g)[2] != ps
        U1, B1, p1 = A.loc((a + E(S)) % p, S, g)
        c['E_S moves U'] += U1 != U
        c['E_S moves psi'] += p1 != ps
        b = np.zeros(n, dtype=np.int64)
        b[: A.nC] = g.integers(p, size=A.nC)
        U1, B1, p1 = A.loc((a + b) % p, S, g)
        c['L0'] += U1 != U or any((p1[w] - ps[w] - b[w]) % p for w in ps)
        U2, B2, p2 = A.loc(a, S2, g)
        c['U rises'] += len(rref(U + U2, p)[0]) > len(U) or not B2 <= B
        c['left'] += len(B - B2)
        c['psi^S != psi^S2'] += any(w not in p2 or p2[w] != ps[w] for w in ps if w not in A.R(S2))
        U0, B0, p0 = A.loc(a, [], g)
        c['psi^S != psi'] += any(ps.get(w) != p0[w] for w in p0 if w not in A.R(S))
        c['N^S count > n'] += A.nC - sum(v == 0 for v in ps.values()) > len(set(Q)) + len(set(S))
        Bp = A.Bp(U, J)
        RJ = A.R(J)
        for _ in range(4):
            U1, B1, p1 = A.loc((a + E(J)) % p, S, g)
            c['coset pairs'] += 1
            c['L1 B+'] += not B1 <= Bp or len(Bp - B1) > len(set(J)) or A.Bp(U1, J) != Bp
            c['L1 psi'] += any(p1[w] != ps[w] for w in ps if w not in Bp)
            t = [w for w in ps if w in p1 and w not in RJ]
            c['L2 tested in B+'] += sum(w in Bp for w in t)
            c['L2'] += any(p1[w] != ps[w] for w in t)
    print(p, m, d, dict(c), flush=True)


for p, m, it in ((7, 1, 6000), (11, 1, 4000), (7, 2, 2500), (5, 3, 500)):
    for d in (5, 4, 3):
        run(p, m, d, it, d)
