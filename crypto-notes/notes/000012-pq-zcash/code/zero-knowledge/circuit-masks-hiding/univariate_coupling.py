# Model test of witness indistinguishability for the masked univariate protocol.
# Exact check: at fed good challenges, the map coins -> view; we couple two witnesses by solving the four stages
# black-box (each stage is affine in its own coins) and compare whole views. F = F_p, E = F_p[s]/(s^2 - nr), D = 2.
import random, sys

p = 769
D = 2
nr = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)


class E:
    __slots__ = ('a', 'b')

    def __init__(s, a=0, b=0):
        s.a = a % p
        s.b = b % p

    def __add__(s, o):
        o = c(o)
        return E(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return E(-s.a, -s.b)

    def __sub__(s, o):
        o = c(o)
        return E(s.a - o.a, s.b - o.b)

    def __rsub__(s, o):
        return c(o) - s

    def __mul__(s, o):
        o = c(o)
        return E(s.a * o.a + nr * s.b * o.b, s.a * o.b + s.b * o.a)

    __rmul__ = __mul__

    def inv(s):
        n = pow((s.a * s.a - nr * s.b * s.b) % p, p - 2, p)
        assert (s.a, s.b) != (0, 0)
        return E(s.a * n, -s.b * n)

    def __pow__(s, k):
        r = E(1)
        x = s
        while k:
            if k & 1:
                r = r * x
            x = x * x
            k >>= 1
        return r

    def __eq__(s, o):
        o = c(o)
        return s.a == o.a and s.b == o.b

    def __hash__(s):
        return hash((s.a, s.b))

    def conj(s):
        return E(s.a, -s.b)


def c(o):
    return o if isinstance(o, E) else E(o)


gen = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in (2, 3)))
import numpy as np


def interp(vals, g):  # ints on <g> -> coefficients
    N = len(vals)
    gi = pow(g, p - 2, p)
    M = interp.c.get((N, g))
    if M is None:
        M = np.array([[pow(gi, i * j, p) for j in range(N)] for i in range(N)], dtype=np.int64) * pow(N, p - 2, p) % p
        interp.c[(N, g)] = M
    return M.dot(np.array(vals, dtype=np.int64)) % p


interp.c = {}


def pm(a, b):
    return np.convolve(a, b) % p


def pad(a, n):
    return np.concatenate([a, np.zeros(max(0, n - len(a)), dtype=np.int64)])


def pa(a, b, k=1):
    n = max(len(a), len(b))
    return (pad(a, n) + k * pad(b, n)) % p


# E-polys = pair of base polys
def em(A, B):
    return (pa(pm(A[0], B[0]), pm(A[1], B[1]), nr), pa(pm(A[0], B[1]), pm(A[1], B[0])))


def ea(A, B, k=1):
    return (pa(A[0], B[0], k), pa(A[1], B[1], k))


def es(e, A):
    return em((np.array([e.a]), np.array([e.b])), A)


def eb(f):
    return (f, np.zeros(1, dtype=np.int64))


def ec(e):
    return (np.array([e.a]), np.array([e.b]))


def ev(f, x):
    r = E(0)
    for k in reversed(f.tolist()):
        r = r * x + k
    return r


def shift(f, g):
    return f * np.array([pow(g, i, p) for i in range(len(f))]) % p


def divZ(f, N):  # exact division by X^N-1
    f = f.copy()
    q = np.zeros(max(1, len(f) - N), dtype=np.int64)
    for i in range(len(f) - 1, N - 1, -1):
        q[i - N] = f[i]
        f[i - N] = (f[i - N] + f[i]) % p
        f[i] = 0
    assert not f.any(), 'not valid'
    return q


class Tab:
    def __init__(s, N, t, d, half, da=0, db=0, hasU=True):
        s.N = N
        s.g = pow(gen, (p - 1) // N, p)
        s.d = d
        s.nA = 2 * t + 5 * D + da
        s.nB = 2 * t + 5 * D + 1 + db
        s.l = t + 3 * D
        s.A = list(range(N - s.nA - s.nB, N - s.nB))
        s.B = list(range(N - s.nB, N))
        s.real = list(range(0, N - s.nA - s.nB - 1))
        s.h0 = N // 2 if half else 0
        assert (D * (d - 1) + 1) * s.l <= N - s.h0
        s.hasU = hasU
        s.k = 2


# circuit of a table: columns x,y,z,n (data), tag0,tag1; constraints gate*(x*y-z), gate*(n(gX)-x) ; group1 sends
# (addr,x) on bus0, group2 receives (addr',y) on bus0
def witness(tabs, rng):
    ports = [(i, r) for i, T in enumerate(tabs) for r in T.real]
    perm = ports[:]
    random.Random(7).shuffle(perm)  # public wiring
    X = {q: rng.randrange(p) for q in ports}
    W = []
    adr = {q: k + 1 for k, q in enumerate(ports)}
    for i, T in enumerate(tabs):
        cols = [[0] * T.N for _ in range(4)]
        a1 = [0] * T.N
        a2 = [0] * T.N
        for r in T.real:
            src = perm[ports.index((i, r))]
            cols[0][r] = X[(i, r)]
            cols[1][r] = X[src]
            cols[2][r] = cols[0][r] * cols[1][r] % p
            cols[3][r + 1] = cols[0][r]
            a1[r] = adr[(i, r)]
            a2[r] = adr[src]
        W.append((cols, a1, a2))
    return W


def ncoins(tabs):
    nb = sum(T.k * len(T.B) for T in tabs) * D - D
    return [nb, sum(6 * len(T.A) for T in tabs), sum(T.N - T.h0 for T in tabs), sum(D * T.N for T in tabs if T.hasU)]


def view(tabs, W, tau, co, ch, extra):
    lam, beta, alpha, z, gam, Q = ch
    Wd = 4
    ab = lam + beta**Wd
    cb = list(co[0])
    tot = [sum(cb[j::D]) % p for j in range(D)]
    cb += [(-x) % p for x in tot]
    ib = iter(cb)
    ia = iter(co[1])
    im = iter(co[2])
    iu = iter(co[3])
    st = [[], [], [], []]
    final = []
    cls = {}
    for i, T in enumerate(tabs):
        N, g = T.N, T.g
        cols = [x[:] for x in W[i][0]] + [[0] * N, [0] * N]
        a1, a2 = W[i][1], W[i][2]
        gate = [1 if r in set(T.real) else 0 for r in range(N)]
        selB = [1 if r in set(T.B) else 0 for r in range(N)]
        for r in T.real:
            cols[4][r], cols[5][r] = tau
        for cc in range(T.k):
            for r in T.B:
                for j in range(D):
                    cols[cc * D + j][r] = next(ib)
        for col in cols:
            for r in T.A:
                col[r] = next(ia)
        # tuple v=(tag0,tag1,value,addr); reserved (j,0,0,0)
        phi = [[E(0)] * N for _ in range(2)]
        for r in range(N):
            for cc, (sg, vc, ad) in enumerate(((1, 0, a1), (-1, 1, a2))):
                f = E(0)
                if gate[r]:
                    f = f + sg * (ab - cols[4][r] - beta * cols[5][r] - beta**2 * cols[vc][r] - beta**3 * ad[r]).inv()
                if selB[r]:
                    for j in range(D):
                        f = f + cols[cc * D + j][r] * (ab - j).inv()
                phi[cc][r] = f
        psi = [E(0)]
        for r in range(N):
            psi.append(psi[-1] + phi[0][r] + phi[1][r])
        th = psi.pop()
        I = lambda v: interp(v, g)
        IE = lambda v: (I([e.a for e in v]), I([e.b for e in v]))
        C = [I(x) for x in cols]
        G = I(gate)
        SB = I(selB)
        A = [I(a1), I(a2)]
        Ph = [IE(x) for x in phi]
        Ps = IE(psi)
        mu = np.array([next(im) for _ in range(N - T.h0)], dtype=np.int64)
        mono = lambda k: np.array([0] * k + [1], dtype=np.int64)
        Z0 = pa(mono(T.h0), np.array([1]), -1) if T.h0 else np.array([1])
        Z1 = pa(mono(T.h0), np.array([1])) if T.h0 else pa(mono(N), np.array([1]), -1)
        fs = pad(pm(Z0, mu), N)
        U = [np.array([next(iu) for _ in range(N)], dtype=np.int64) for _ in range(D)] if T.hasU else []
        cons = [eb(pm(G, pa(pm(C[0], C[1]), C[2], -1))), eb(pm(G, pa(shift(C[3], g), C[0], -1)))]
        if T.d > 2:
            cons.append(eb(pm(pm(C[0], C[3]), pm(G, pa(pm(C[0], C[1]), C[2], -1)))))
        jj = 1
        for e in range(1, T.d):
            for _ in range(D):
                cons.append(eb(pm(pm(Z1, mono(e * N - jj * T.l)), fs)))
                jj += 1
        for cc, (sg, vc) in enumerate(((1, 0), (-1, 1))):
            den = ea(
                ea(ea(ea(ec(ab), eb(C[4]), -1), es(beta, eb(C[5])), -1), es(beta**2, eb(C[vc])), -1),
                es(beta**3, eb(A[cc])),
                -1,
            )
            m = ec(E(0))
            for j in range(D):
                m = ea(m, es((ab - j).inv(), eb(pm(SB, C[cc * D + j]))))
            cons.append(es((ab - 0) * (ab - 1), ea(em(den, ea(Ph[cc], m, -1)), eb(G), -sg)))
        L0 = I([1] + [0] * (N - 1))
        L1 = I([0] * (N - 1) + [1])
        tr = np.array([(-pow(g, p - 2, p)) % p, 1])
        sm = ea(Ph[0], Ph[1])
        cons += [
            em(eb(L0), Ps),
            em(eb(tr), ea(ea((shift(Ps[0], g), shift(Ps[1], g)), Ps, -1), sm, -1)),
            em(eb(L1), ea(ea(ec(th), Ps, -1), sm, -1)),
        ]
        Gm = ec(E(0))
        for x in cons:
            Gm = ea(es(alpha, Gm), x)
        n = max(len(Gm[0]), len(Gm[1]))
        q = [pad(divZ(pad(x, n), N), T.d * N) for x in Gm]
        assert not q[0][T.d * N :].any() and not q[1][T.d * N :].any()
        om = [pow(gen, N, p) * pow(gen, (p - 1) // T.d * j, p) % p for j in range(T.d)]
        ch_ = [[sum(pow(o, e, p) * x[e * N : (e + 1) * N] for e in range(T.d)) % p for x in q] for o in om]
        main = C[:3] + U + C[3:] + [fs]
        perm = [Ps[0], Ps[1], Ph[0][0], Ph[0][1], Ph[1][0], Ph[1][1]]
        cls.setdefault(N, dict(m=[], q=[], p=[]))
        cls[N]['m'].append(main)
        cls[N]['q'] += ch_
        cls[N]['p'].append(perm)
        w = 9
        kap = gam**w
        zs = z * (g + kap) * (1 + kap).inv()
        S = [z, g * z] + [E(x) for x in Q[N]]
        S1 = S + ([zs] if extra else [])
        S2 = S1 + [g * x for x in S1]
        fl = lambda fs_, pts: [v for f in fs_ for x in pts for e in [ev(f, x)] for v in (e.a, e.b)]
        st[0] += [th.a, th.b] + fl(perm[2:], S1) + fl(perm[:2], S2)
        st[1] += fl(C, S2)
        st[2] += fl([fs] + [x for y in ch_ for x in y], S1)
        st[3] += fl(U, S)
        final += [th.a, th.b] + fl(main + perm, S) + fl([x for y in ch_ for x in y], [z] + S[2:])
    for N, m in cls.items():
        g = pow(gen, (p - 1) // N, p)
        P = [E(0)] * (N - 1)
        pw = E(1)
        for mats, pts in ((m['m'], [z, g * z]), (m['q'], [z]), (m['p'], [z, g * z])):
            for mat in mats:
                for x in pts:
                    acc = [E(0)] * N
                    for f in mat:
                        fl_ = f.tolist()
                        acc = [a + pw * k for a, k in zip(acc, fl_)]
                        pw = pw * gam
                    r = E(0)
                    for k in range(N - 1, 0, -1):
                        r = r * x + acc[k]
                        P[k - 1] = P[k - 1] + r
        st[3] += [v for e in P for v in (e.a, e.b)]
        final += [v for e in P for v in (e.a, e.b)]
    return st, final


def solve(M, b):
    M = np.concatenate([M, b[:, None]], 1) % p
    r = 0
    piv = []
    for cidx in range(M.shape[1] - 1):
        nz = np.nonzero(M[r:, cidx])[0]
        if len(nz) == 0:
            continue
        k = nz[0] + r
        M[[r, k]] = M[[k, r]]
        M[r] = M[r] * pow(int(M[r, cidx]), p - 2, p) % p
        o = np.nonzero(M[:, cidx])[0]
        o = o[o != r]
        M[o] = (M[o] - np.outer(M[o, cidx], M[r])) % p
        piv.append(cidx)
        r += 1
        if r == M.shape[0]:
            break
    if M[r:, -1].any():
        return None, r
    x = np.zeros(M.shape[1] - 1, dtype=np.int64)
    for i, cidx in enumerate(piv):
        x[cidx] = M[i, -1]
    return x, r


def run(name, tabs, t, seed, zF=False, extra=True):
    rng = random.Random(seed)
    R = lambda: E(rng.randrange(p), rng.randrange(1, p))
    while True:
        lam, beta, alpha, gam = R(), R(), R(), R()
        z = E(pow(gen, rng.randrange(p) * 3 + 2, p)) if zF else R()
        Q = {}
        for T in tabs:
            k = pow(gen, (p - 1) // (2 * T.N), p)
            Q[T.N] = sorted({gen * pow(k, rng.randrange(2 * T.N), p) % p for _ in range(t)})
        ok = (lam + beta**4).b != 0 and not (gam**9 == E(-1))
        if ok:
            for T in tabs:
                kap = gam**9
                zs = z * (T.g + kap) * (1 + kap).inv()
                ok = ok and zs.b != 0 and zs not in (z, z.conj(), T.g * z, (T.g * z).conj())
        if ok:
            break
    ch = (lam, beta, alpha, z, gam, Q)
    n = ncoins(tabs)
    W0, W1 = witness(tabs, rng), witness(tabs, rng)
    t0, t1 = [(rng.randrange(p), rng.randrange(p)) for _ in range(2)]
    c0 = [[rng.randrange(p) for _ in range(k)] for k in n]
    c1 = [[rng.randrange(p) for _ in range(k)] for k in n]
    s0, f0 = view(tabs, W0, t0, c0, ch, extra)
    out = []
    for s in range(4):
        base = np.array(view(tabs, W1, t1, c1, ch, extra)[0][s])
        cols = []
        for k in range(n[s]):
            c1[s][k] = (c1[s][k] + 1) % p
            cols.append((np.array(view(tabs, W1, t1, c1, ch, extra)[0][s]) - base) % p)
            c1[s][k] = (c1[s][k] - 1) % p
        x, r = solve(np.array(cols).T, (np.array(s0[s]) - base) % p)
        out.append(r)
        if x is None:
            print(name, seed, 'stage', s + 1, 'UNSOLVABLE ranks', out, flush=True)
            return
        c1[s] = [(a + int(b)) % p for a, b in zip(c1[s], x)]
    print(
        name,
        seed,
        'equal views',
        view(tabs, W1, t1, c1, ch, extra)[1] == f0,
        'words',
        len(f0),
        'ranks',
        out,
        flush=True,
    )


cases = {
    'one d2 half': lambda s: run('one d2 half', [Tab(64, 2, 2, True)], 2, s),
    'one d4': lambda s: run('one d4', [Tab(64, 2, 4, False)], 2, s),
    'two tables one class': lambda s: run(
        'two tables one class', [Tab(64, 1, 2, True), Tab(64, 1, 2, False, hasU=False)], 1, s
    ),
    'two classes': lambda s: run('two classes', [Tab(64, 1, 2, True), Tab(32, 1, 2, False)], 1, s),
    'z in F': lambda s: run('z in F', [Tab(64, 2, 2, True)], 2, s, zF=True),
    'A-1': lambda s: run('A-1', [Tab(64, 2, 2, True, da=-1)], 2, s),
    'B-1': lambda s: run('B-1', [Tab(64, 2, 2, True, db=-1)], 2, s),
    'no z*': lambda s: run('no z*', [Tab(64, 2, 2, True)], 2, s, extra=False),
}
if len(sys.argv) > 2:
    cases[sys.argv[1]](int(sys.argv[2]))
else:
    for case in cases.values():
        for seed in (1, 2, 3):
            case(seed)
