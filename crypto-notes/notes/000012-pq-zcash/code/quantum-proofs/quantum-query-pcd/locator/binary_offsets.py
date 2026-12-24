# Offsets psi in the binary total-degree model, bit planes of points over GF(4), GF(8), GF(16), n = 2 outputs.
# usage: m a aJ D walks; D >= m+2a+aJ is the claim, smaller D a control
import sys
from labels import *

FIELDS = {'gf4': 0b111, 'gf8': 0b1011, 'gf16': 0b10011}


def mul(a, b, P):
    k = P.bit_length() - 1
    o = 0
    while b:
        if b & 1:
            o ^= a
        b >>= 1
        a <<= 1
        if a >> k & 1:
            a ^= P
    return o


def pm(f, g):
    o = set()
    for x in f:
        for y in g:
            o ^= {tuple(i + j for i, j in zip(x, y))}
    return o


class Bin:
    def __init__(s, m, a, aJ, D):
        s.m, s.a, s.aJ, s.D = m, a, aJ, D
        s.cube = list(itertools.product((0, 1), repeat=m))
        s.N = 2**m
        s.mon = [e for e in itertools.product(range(D + 1), repeat=m) if sum(e) <= D]
        ix = {e: i for i, e in enumerate(s.mon)}
        s.A = [e for e in s.cube if sum(e) <= a]
        s.AJ = [ix[e] for e in s.cube if sum(e) <= aJ]
        s.Ai = [ix[e] for e in s.A]
        u = lambda i, k: tuple(k if j == i else 0 for j in range(m))

        def prod(fs):
            o = {(0,) * m}
            for f in fs:
                o = pm(o, f)
            return o

        bas = lambda i, k: {u(i, k)} if k < 2 else {u(i, k), u(i, k - 1)}
        Nb = [prod([bas(i, k) for i, k in enumerate(e)]) for e in s.mon if sum(e) <= D - a and max(e) > 1]
        eq = [prod([{u(i, 1)} if x else {u(i, 0), u(i, 1)} for i, x in enumerate(w)]) for w in s.cube]

        def mat(L):
            W = np.zeros((len(s.A), len(L), len(s.mon)), dtype=np.int64)
            for i, q in enumerate(s.A):
                for j, n in enumerate(L):
                    for x in pm({q}, n):
                        W[i, j, ix[x]] = 1
            return W

        s.WN = mat(Nb)
        s.WE = mat(eq)
        s.cev = np.array([s.E((0b10, w))[0] for w in s.cube])

    def E(s, z):
        P, x = z
        k = P.bit_length() - 1
        pw = []
        for c in x:
            l = [1]
            for _ in range(s.D):
                l.append(mul(l[-1], c, P) if k > 1 else l[-1] & c)
            pw.append(l)
        val = []
        for e in s.mon:
            v = 1
            for i, j in enumerate(e):
                v = mul(v, pw[i][j], P) if k > 1 else v & pw[i][j]
            val.append(v)
        val = np.array(val)
        return np.array([(val >> i) & 1 for i in range(k)], dtype=np.int64)

    def loc(s, phi, extra=None, rnd=None):
        M = np.hstack([s.WN @ f % 2 for f in phi] + ([extra[:, s.Ai].T] if extra is not None else []))
        piv, qs = rowpiv(M, 2)
        I = list(qs.values())
        F = [s.WE @ f % 2 for f in phi]
        psi = {}
        bad = 0
        for w in range(s.N):
            g = [q for q in I if q @ s.cev[w, s.Ai] % 2]
            if not g:
                continue
            psi[w] = tuple(int(g[0] @ x[:, w] % 2) for x in F)
            if rnd:
                q = sum(rnd.randrange(2) * y for y in I) % 2
                if not q @ s.cev[w, s.Ai] % 2:
                    q = (q + g[0]) % 2
                bad += tuple(int(q @ x[:, w] % 2) for x in F) != psi[w]
        key = tuple(sorted(tuple(q) for q in I))
        return len(piv), psi, bad, key

    def R(s, EJ):
        return {w for w in range(s.N) if inspan(EJ[:, s.AJ], s.cev[w, s.AJ], 2)}

    def point(s, r, mode, ctx):
        P = FIELDS[r.choice(ctx[0])]
        q = 1 << (P.bit_length() - 1)
        if mode == 'rand':
            return P, tuple(r.randrange(q) for _ in range(s.m))
        if mode == 'cube':
            return 0b10, r.choice(s.cube)
        if mode == 'edge':
            z = list(r.choice(s.cube))
            z[r.randrange(s.m)] = r.randrange(q)
            return P, tuple(z)
        if mode == 'line':  # a boolean line w + t*dir
            t = r.randrange(q)
            return P, tuple(x ^ (t if y else 0) for x, y in zip(ctx[1], ctx[2]))
        if mode == 'face':  # hyperplane x_i = b
            z = [r.randrange(q) for _ in range(s.m)]
            z[ctx[3]] = ctx[4]
            return P, tuple(z)


def run(m, a, aJ, D, trials):
    s = Bin(m, a, aJ, D)
    r = random.Random(3)
    n = 2
    cache = {}

    def E(z):
        if z not in cache:
            cache[z] = s.E(z)
        return cache[z]

    rc = lambda X: np.array([r.randrange(2) for _ in range(len(X))]) @ X % 2
    st = dict(steps=0, wd=0, L0=0, coset=0, dim=0, L1n=0, L1bad=0, L2n=0, L2bad=0, L2kn=0, L2kbad=0)
    for trial in range(trials):
        ctx = (
            r.choice([['gf4'], ['gf4', 'gf8'], list(FIELDS)]),
            r.choice(s.cube),
            r.choice(s.cube[1:]),
            r.randrange(m),
            r.randrange(2),
        )
        mo = r.choice(
            [['rand'], ['edge', 'cube'], ['line'], ['line', 'cube'], ['face'], ['rand', 'edge', 'line', 'face', 'cube']]
        )
        phi = np.zeros((n, len(s.mon)), dtype=np.int64)
        hist = []
        for j in range(r.randrange(2, 9)):
            if hist and r.random() < 0.3:
                z, e = r.choice(hist)
            else:
                z = s.point(r, r.choice(mo), ctx)
                e = np.array([rc(E(z)) for _ in range(n)])
            hist.append((z, e))
            p2 = (phi + e) % 2
            d1, ps, _, k1 = s.loc(phi)
            d2, ps2, bad, k2 = s.loc(p2, rnd=r)
            dp, pp, _, kp = s.loc(phi, E(z))
            dp2, _, _, kp2 = s.loc(p2, E(z))
            st['steps'] += 1
            st['wd'] += bad
            st['coset'] += kp != kp2
            st['dim'] += dp - min(d1, d2) > len(E(z))
            for w in pp:
                st['L1n'] += 1
                st['L1bad'] += w not in ps or w not in ps2 or ps[w] != ps2[w]
            b = np.array([[r.randrange(2) for _ in s.cube] for _ in range(n)])
            _, p3, _, k3 = s.loc((p2 + b @ s.cev) % 2)
            st['L0'] += k3 != k2 or any(tuple((np.array(ps2[w]) + b[:, w]) % 2) != p3[w] for w in ps2)
            phi = p2
            EJ = np.vstack(
                [E(s.point(r, r.choice(['face', 'face', 'line', 'edge']), ctx)) for _ in range(r.randrange(1, 5))]
            )
            RJ = s.R(EJ)
            _, p4, _, _ = s.loc((phi + np.array([rc(EJ) for _ in range(n)])) % 2)
            for w in ps2:
                if w in p4 and w not in RJ:
                    st['L2n'] += 1
                    st['L2bad'] += p4[w] != ps2[w]
        for _ in range(6):
            g = lambda k, md: np.vstack([E(s.point(r, r.choice(md), ctx)) for _ in range(k)])
            S = g(r.randrange(1, 7), ['line', 'edge', 'rand'])
            S2 = g(r.randrange(1, 7), ['line', 'edge', 'rand'])
            EJ = g(r.randrange(1, 12), r.choice([['face'], ['face'], ['line']]))
            RJ = s.R(EJ)
            if len(RJ) == s.N:
                continue
            A = np.vstack([S, EJ, S2, s.cev])
            K = nullspace(A, 2)
            if not K:
                continue
            ks = [rc(np.array(K)) for _ in range(n)]
            if r.random() < 0.5:
                ks[1] = ks[0] * r.randrange(2)
            f1 = np.array([k[: len(S)] @ S % 2 for k in ks])
            f2 = np.array([k[: len(S) + len(EJ)] @ A[: len(S) + len(EJ)] % 2 for k in ks])
            if not ((f1 + f2) % 2).any():
                continue
            _, p1, _, _ = s.loc(f1)
            _, p4, _, _ = s.loc(f2)
            for w in p1:
                if w in p4 and w not in RJ:
                    st['L2kn'] += 1
                    st['L2kbad'] += p1[w] != p4[w]
    print('bin m', m, 'a', a, 'aJ', aJ, 'D', D, 'need', m + 2 * a + aJ, {k: int(v) for k, v in st.items()}, flush=True)


if __name__ == '__main__':
    run(*map(int, sys.argv[1:5]), int(sys.argv[5]))
