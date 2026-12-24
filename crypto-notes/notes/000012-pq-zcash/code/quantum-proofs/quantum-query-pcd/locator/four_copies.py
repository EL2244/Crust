# Locator at d = 1 by four copies, H(w) = f(w,w,w,w), two spaces I(c), iota = 2. Control: one space only.
import numpy as np, random, itertools
from labels import rowpiv, inspan


def run(p, m, walks, steps, seed):
    r = random.Random(seed)
    N = 2**m
    I = np.eye(N, dtype=np.int64)

    def v(z):
        t = np.ones((), dtype=np.int64)
        for x in z:
            t = np.multiply.outer(t, np.array([(1 - x) % p, x % p])) % p
        return t.reshape(-1)

    ev = lambda P: np.einsum('a,b,c,d->abcd', *[v(z) for z in P]) % p
    off = [i for i, (a, b, c) in enumerate(itertools.product(range(N), repeat=3)) if not a == b == c]

    def loc(phi, J=(), one=False):
        B = set()
        Q = []
        for s in (0, 1):
            M = np.moveaxis(phi, s, 0).reshape(N, -1)[:, off]
            if J:
                M = np.hstack([M, np.array([v(P[s]) for P in J]).T])
            piv, qs = rowpiv(M, p)
            Q.append(qs)
            if s == 0 or not one:
                B |= set(piv)
        psi = {}
        bad = 0
        for w in range(N):
            if w in B:
                continue
            q = Q[0][w].copy()
            psi[w] = int(q @ phi[:, w, w, w] % p)
            for x, u in Q[0].items():
                if x != w:
                    q = (q + r.randrange(p) * u) % p
            bad += int(q @ phi[:, w, w, w] % p) != psi[w]
        return B, psi, bad

    cube = list(itertools.product((0, 1), repeat=m))

    def pt():
        k = r.randrange(4)
        w = r.choice(cube)
        if k == 0:
            return tuple(tuple(r.randrange(p) for _ in range(m)) for _ in range(4))
        if k == 1:
            return tuple(r.choice(cube) for _ in range(4))
        P = [list(w) for _ in range(4)]
        for _ in range(k - 1):
            P[r.randrange(4)][r.randrange(m)] = r.randrange(p)
        return tuple(map(tuple, P))

    dg = lambda P: P[0] == P[1] == P[2] == P[3] and P[0] in cube
    st = {k: [0, 0] for k in ('wd', 'L1', 'jump', 'L2', 'n')}
    for one in (0, 1):
        for _ in range(walks):
            phi = np.zeros((N,) * 4, dtype=np.int64)
            H = []
            for _ in range(steps):
                P = r.choice(H) if H and r.random() < 0.3 else pt()
                H.append(P)
                a = r.randrange(1, p)
                B, ps, b = loc(phi, (), one)
                ph2 = (phi + a * ev(P)) % p
                B2, ps2, _ = loc(ph2, (), one)
                Bp = (B | {cube.index(P[0])}) if dg(P) else loc(phi, [P], one)[0]
                st['wd'][one] += b
                st['jump'][one] = max(st['jump'][one], len(Bp - B), len(Bp - B2))
                st['L1'][one] += not (B <= Bp and B2 <= Bp) or any(ps[w] != ps2[w] for w in range(N) if w not in Bp)
                J = [r.choice(H) if r.random() < 0.6 else pt() for _ in range(r.randint(1, 3))]
                e = sum(r.randrange(p) * ev(x) for x in J) % p
                B3, ps3, _ = loc((ph2 + e) % p, (), one)
                R = {cube.index(x[0]) for x in J if dg(x)} | {
                    w
                    for w in range(N)
                    if any(not dg(x) for x in J) and inspan([v(x[2]) for x in J if not dg(x)], I[w], p)
                }
                for w in range(N):
                    if w not in R and w in ps2 and w in ps3:
                        st['n'][one] += 1
                        st['L2'][one] += ps2[w] != ps3[w]
                phi = ph2
    print(p, m, {k: tuple(x) for k, x in st.items()}, '(two spaces, control)', flush=True)


for p, m, w, s in ((3, 2, 400, 3), (5, 2, 400, 3), (3, 3, 60, 4), (7, 3, 60, 4)):
    run(p, m, w, s, 1)
