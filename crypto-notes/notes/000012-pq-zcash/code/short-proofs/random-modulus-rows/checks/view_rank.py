# whole-view rank toy (claim, answer, response, all openings): K=GF(2^16) for 2^128, B=GF(16), mu=2, sigma=X^2+X
import random
from mask_rank import *
from collections import Counter


def run(mode, t=4, tp=2, s=5, k0=20):
    W = Tw(4)
    e = 4
    k = 2 * k0
    R = lambda: random.randrange(65536)
    sg = [0, 1, 1]
    trB = lambda y: y ^ pw(y, 2) ^ pw(y, 4) ^ pw(y, 8)
    g = W.B[2]
    eu = [pw(g, i) for i in range(4)]
    ed = [next(y for y in W.B if all(trB(mul(y, eu[j])) == int(j == i) for j in range(4))) for i in range(4)]
    while 1:
        th = R()
        if pw(th, 256) != th:
            break
    piv = {}
    for i in range(17):
        y, c = pw(th, i), 1 << i
        while y and y.bit_length() in piv:
            a, b = piv[y.bit_length()]
            y ^= a
            c ^= b
        if y:
            piv[y.bit_length()] = (y, c)
        else:
            mth = c

    def lift(y):
        c = 0
        while y:
            a, b = piv[y.bit_length()]
            y ^= a
            c ^= b
        return c

    Y = [[1]]
    for i in range(k0 + 1):
        Y.append(pmul(Y[-1], sg))

    def ofY(c):
        r = []
        for i in range(17):
            if c >> i & 1:
                r = padd(r, Y[i])
        return r

    m = ofY(mth)
    reps = {}
    for x in W.B:
        reps.setdefault(ev(sg, x), []).append(x)
    cl = random.sample(list(reps), t + 1)
    T = [random.choice(reps[c]) for c in cl[:t]]
    x0 = {'gcdfar': reps[cl[t]][0], 'gcdtwin': T[0] ^ 1, 'gcdT': T[0]}.get(mode)
    while 1:
        M = [R() for _ in range(s)] + [1]
        p0 = [R() for _ in range(s)]
        if x0 is not None:
            p0 = padd(pmul([x0, 1], [R() for _ in range(s - 1)] + [W.d[0]]), [mul(W.d[0], u) for u in M])[:s]
        Pi = padd([mul(W.d[0], u) for u in M], p0)
        G = []
        for l in range(e):
            G = pgcd(G, [W.tau(mul(W.k[l], u)) for u in Pi])
        if all(ev(M, y) for y in W.B) and len(G) == 1 + (x0 is not None):
            break
    al = [R() for _ in range(s)]
    cn = R() or 1
    # rows 0..3 masks; 4,5 cells; 6..9 wide (N_1..N_15 in phase 1); 10 f'
    gam = {}
    coin = []
    for i in (4, 5):
        for u in range(4):
            for p in (0, 1):
                gam[i, u, p] = R()
                coin += [(i, u, p, I) for I in range(tp)]
    for b in range(1, 16):
        i, u = 6 + (b - 1) // 4, (b - 1) % 4
        gam[i, u, 1] = mul(cn, 1 << b)
        coin += [(i, u, 1, I) for I in range(k0)]
    gam[10, 0, 1] = cn
    for i in range(6, 10):
        coin += [(i, u, 0, I) for u in range(4) for I in range(k0)]
    coin += [(10, u, p, I) for u in range(4) for p in (0, 1) for I in range(k0)]
    nm = {'masks3': 3, 'masks1': 1}.get(mode, 4)
    coin += [(i, u, p, I) for i in range(nm) for u in range(4) for p in (0, 1) for I in range(k0)]
    Rp = {}
    ps = {}
    rem = {}
    for i in range(11):
        r = []
        for (j, u, p), y in gam.items():
            if j == i:
                r = padd(r, [mul(ed[u], w) for w in pmul([[1, 1], [1]][p], ofY(lift(y)))])
        if i == 0:
            r = m
        if i == 4:
            c = random.choice(W.B)
            r = padd(r, [mul(c, w) for w in m])
        Rp[i] = r
        a, l = divmod(i, 4)
        ps[i] = [mul(W.k[l], w) for w in ([1] if a == 0 else [pw(w, a) for w in al])]
        rem[i] = pdm(pmul(ps[i], p0), M)[1]

    def view(i, u, p, I):
        f = [mul(eu[u], w) for w in [0] * p + Y[I]]
        v = [0] * k0
        v[I] = gam.get((i, u, p), 0)
        z = padd(pmul(Rp[i], f), pmul(m, [W.tau(w) for w in pdm(pmul(rem[i], f) + [0], M)[0]]))
        z = trim(z)
        assert len(z) <= k + 32
        o = [0] * (11 * t)
        o[i * t : i * t + t] = [ev(f, x) for x in T]
        return pack(v + pdm(pmul(ps[i], f) + [0] * s, M)[1] + (z + [0] * (k + 32))[: k + 32] + o)

    V = [view(*c) for c in coin]
    r0 = rank(V)
    r1 = rank(V + [view(i, u, p, I) for i in (4, 5) for u in range(4) for p in (0, 1) for I in range(tp, k0)])
    # missing bits, bits that witness rows move off the coins' span
    return 16 * k0 + 16 * s + 4 * (k + 32) + 44 * t - 16 - 4 * t - r0, r1 - r0


random.seed(3)
for mode, n, kw in (
    ('plain', 24, {}),
    ('gcdfar', 8, {}),
    ('gcdtwin', 8, {}),
    ('gcdT', 8, {}),
    ('masks3', 4, {}),
    ('masks1', 4, {}),
    ('plain', 4, dict(tp=1)),
    ('plain', 4, dict(k0=19)),
    ('plain', 6, dict(s=18)),
):
    print(mode, kw, '(missing, leaked):', dict(Counter(run(mode, **kw) for _ in range(n))), flush=True)
