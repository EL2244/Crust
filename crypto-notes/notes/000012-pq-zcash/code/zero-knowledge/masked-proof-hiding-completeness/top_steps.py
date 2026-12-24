# Steps 1-8 of the masked block proof, up to e_0; K=GF(2^16), E=GF(2^4), 4 layers, 2 clients, 8 wallet proofs.
# Completeness, controls, words moved by single mask flips.
import numpy as np, random

EX = np.zeros(131072, np.int64)
LG = np.zeros(65536, np.int64)
x = 1
for i in range(65535):
    EX[i] = EX[i + 65535] = x
    LG[x] = i
    x <<= 1
    if x >> 16:
        x ^= 0x1100B


def mu(a, b):
    a = np.asarray(a)
    b = np.asarray(b)
    return np.where((a == 0) | (b == 0), 0, EX[LG[a] + LG[b]])


m1 = lambda *a: int(a[0]) if len(a) == 1 else int(mu(a[0], m1(*a[1:])))
xs = lambda a, ax=None: (
    np.bitwise_xor.reduce(np.asarray(a), axis=ax)
    if ax is not None
    else int(np.bitwise_xor.reduce(np.asarray(a).ravel()))
)


def eq(r):
    o = np.array([1])
    for c in r:
        t = mu(o, c)
        o = np.stack([o ^ t, t], 1).ravel()
    return o


fold = lambda T, c: T[: len(T) // 2] ^ mu(c, T[: len(T) // 2] ^ T[len(T) // 2 :])


def poly(ts, w=None):
    c = [np.ones(len(ts[0]) // 2, np.int64) if w is None else w]
    for T in ts:
        h = len(T) // 2
        a, d = T[:h], T[:h] ^ T[h:]
        c = [(mu(c[i], a) if i < len(c) else 0) ^ (mu(c[i - 1], d) if i else 0) for i in range(len(c) + 1)]
    return [xs(y) for y in c] + [0] * 4


TH = [int(EX[4369 * l]) for l in range(4)]
R = random.Random(5)
# gates: per layer 8 positions, forms = (mask on 32 call bits, mask on 8 lower wires, const); outputs in bits 16..23
# (layer 3), 13..15 (position 7 of layers 0..2)
G = [
    [
        [
            (
                R.getrandbits(13)
                | (R.getrandbits(8) << 24 if l % 3 == 0 else 0)
                | ((1 << 16 + i if l == 3 else (1 << 13 + l if i == 7 else 0)) if t == 2 else 0),
                R.getrandbits(7) if l else 0,
                R.getrandbits(1),
            )
            for i in range(8)
        ]
        for t in range(3)
    ]
    for l in range(4)
]
bits = lambda v, n: np.array([v >> i & 1 for i in range(n)])
NS, NP = 170, 9
MU = 9  # units: 0 low, 1-6 calls, 7-8 hints, 9 mask
UN = [1, 3, 5, 7, 8]


def layers(W, pres):
    T = np.zeros((len(W), 8), np.int64)
    o = []
    for l in range(4):
        f = [np.stack([(W @ bits(a, 32) + T @ bits(b, 8) + c * pres) & 1 for a, b, c in G[l][t]], 1) for t in range(3)]
        T = f[0] & f[1] ^ f[2]
        o.append(f + [T])
    return o


word = lambda u, b: [(u, b, i, 1 << i) for i in range(16)]
bit = lambda u, b, i: [(u, b, i, 1)]
ONE = [(6, 0, 0, 1)]
FM = [{}, {}, {}, {}]
runs = [[16, 17], [18]] + [[32 + j] for j in range(NP + 1)] + [[260, 261]]
for i in range(4):
    for t in range(2 if i & 1 else 4):
        FM[0][4 * i + t] = bit(3, 0, i)
        FM[1][4 * i + t] = word(3, 8 + 4 * i + t)
    if i % 2 == 0:
        FM[3][4 * i] = bit(3, 1, i + 1)
        FM[3][4 * i + 1] = bit(3, 1, i)
        FM[3][4 * i + 3] = bit(3, 0, i)
for s, (a, b) in {16: (40, 41), 17: (42, 43), 260: (44, 45), 261: (41, 44)}.items():
    FM[0][s] = word(3, a) + ONE
    FM[1][s] = word(3, b) + bit(0, 9, 3)
FM[2][17] = word(3, 50)
FM[2][261] = word(3, 51)
FM[2][18] = word(3, 52) + word(1, 7) + ONE
for j in range(NP + 1):
    for t in range(3):
        FM[t][32 + j] = word(4, 3 * j + t)
        if j < NP:
            FM[3][256 + 3 * j + t] = word(4, 3 * j + t)
for j in range(NS):
    FM[3][256 + 3 * NP + j] = word(4, 30 + j)


def run(inp, mk, coin, mut='', zero=False):
    lst, tab, wallets, seed = inp
    q = np.random.RandomState(seed)
    F = np.zeros((16, 2, 256, 16), np.int64)
    put = lambda u, k, b, v: F.__setitem__((UN[u], k, b), bits(int(v), 16))
    F[0] = mk['low']
    F[MU, 0] = mk['seg']
    pi = mk['pi']
    mw = list(mk['w'])
    for j in range(NP + 1):
        mw[3 * j + 2] = m1(mw[3 * j], mw[3 * j + 1])
    # call = (inner, tile, client)
    cw = (
        lambda: np.concatenate([np.concatenate([F[1:7:2], F[2:7:2]], 3), np.zeros((1, 2, 256, 32), np.int64)])
        .transpose(2, 0, 1, 3)
        .reshape(-1, 32)
    )
    pres = np.tile(np.array([1] * 6 + [0] * 2), 256)
    ev = lambda f, k: xs([c if u == 6 else c * F[UN[u], k, b, i] for u, b, i, c in f]) if f else 0
    if not zero:
        F[1:8] = q.randint(0, 2, F[1:8].shape)
        for l in range(4):
            T = layers(cw(), pres)[l][3].reshape(256, 4, 2, 8).transpose(1, 2, 0, 3)[:3]
            if l < 3:
                F[1:7:2, :, :, 13 + l] ^= T[..., 7]
            else:
                F[2:7:2, :, :, :8] ^= T
        for k in range(2):
            S = wallets[4 * k : 4 * k + 4]
            put(3, k, 0, sum(s[0] << i for i, s in enumerate(S)))
            put(3, k, 1, S[0][3] | S[2][3] << 2)
            for i, s in enumerate(S):
                for t, v in enumerate(s[1] + s[2]):
                    put(3, k, 8 + 4 * i + t, v)
            for r, w in zip(runs[:2] + runs[-1:], (50, 52, 51)):
                put(3, k, w, 0)
                put(3, k, w, xs([m1(ev(FM[0].get(s), k), ev(FM[1].get(s), k)) ^ ev(FM[2].get(s), k) for s in r]))
    for k in range(2):
        for j, v in enumerate(mw):
            put(4, k, j, v)
    SL = [np.array([[ev(FM[t].get(s), k) for s in range(512)] for k in range(2)]).ravel() for t in range(4)]
    C = iter(coin)
    co = lambda n=0: [next(C) for _ in range(n)] if n else next(C)
    out = []
    st = dict(pl=1, a=0, b=0, p=0, cat='s1')
    res = []

    class V:
        def __init__(s, p=0, d=None):
            s.p = p
            s.d = dict(d or {})

        def ad(s, k, o):
            s.p ^= m1(k, o.p)
            for i, c in o.d.items():
                s.d[i] = s.d.get(i, 0) ^ m1(k, c)
            return s

        def sc(s, k):
            return V().ad(k, s)

    PB = (MU * 2) * 128

    def snd(t, clear=None):
        if clear:
            out.append((clear, t))
            return V(t)
        if st['pl'] == 1:
            i = st['a']
            st['a'] += 1
            y = t ^ mw[30 + i]
            i = 3 * NP + i
        else:
            i = st['b']
            st['b'] += 1
            y = t ^ int(pi[PB + i])
            i += 1000
        out.append((st['cat'], y))
        return V(y, {i: 1})

    def pair(a, b, v):
        j = 3 * st['p']
        st['p'] += 1
        a ^= mw[j]
        b ^= mw[j + 1]
        out.extend([(st['cat'], a), (st['cat'], b)])
        v.ad(1, V(m1(a, b), {j: b, j + 1: a, j + 2: 1}))
        return V(a, {j: 1}), V(b, {j + 1: 1})

    def sumr(v, terms, n, deg=2):
        r = []
        for _ in range(n):
            h = xs([poly(t)[:4] for t in terms], 0)
            w = [snd(int(h[i])) for i in [0] + list(range(2, deg + 1))]
            x = co()
            r.append(x)
            v = v.sc(x).ad(1, w[0])
            y = x
            for z in w[1:]:
                y = m1(y, x)
                v.ad(x ^ y, z)
            terms = [[fold(T, x) for T in t] for t in terms]
        return v, terms, r

    def eqr(v, terms, r):
        o = []
        for i, e in enumerate(r):
            h = xs([poly(t, eq(r[i + 1 :]))[:3] for t in terms], 0)
            a, b = snd(int(h[1])), snd(int(h[2]))
            x = co()
            o.append(x)
            v.ad(e ^ x, a).ad(e ^ m1(x, x), b)
            terms = [[fold(T, x) for T in t] for t in terms]
        return terms, o

    def tree(v, leaves, r, j0, j1):
        Y = {j1: leaves}
        for j in range(j1 - 1, j0 - 1, -1):
            Y[j] = mu(Y[j + 1][0::2], Y[j + 1][1::2])
        for j in range(j0, j1):
            t, r = eqr(v, [[Y[j + 1][0::2], Y[j + 1][1::2]]], r)
            a, b = pair(int(t[0][0][0]), int(t[0][1][0]), v)
            res.append(v)
            c = co()
            r = r + [c]
            v = a.sc(c ^ 1).ad(c, b)
        return v, r

    W = cw()
    Ls = layers(W, pres)
    r = co(14)
    v = V()
    cl = {}
    tv = {}
    U = {}
    Wb = {}
    wt = {}
    for l in (3, 2, 1, 0):
        A, B, Cc, _ = [y.ravel() for y in Ls[l]]
        t, o = eqr(v, [[A, B], [Cc]], r)
        a, b = pair(int(t[0][0][0]), int(t[0][1][0]), v)
        d = snd(int(t[1][0][0]))
        res.append(v.ad(1, d))
        x = co()
        v = d.sc(1).ad(x, a).ad(m1(x, x), b)
        rho, e = o[:11], eq(o[11:])
        ec = eq(rho)
        u = np.zeros(32, np.int64)
        u2 = np.zeros(8, np.int64)
        for t, k in enumerate((x, m1(x, x), 1)):
            for i, (a, b, c) in enumerate(G[l][t]):
                y = m1(k, e[i])
                u ^= y * bits(a, 32)
                u2 ^= y * bits(b, 8)
                v.p ^= m1(y * c, xs(ec * pres))
        if l:
            u2[7] ^= m1(x, x, x, e[7])
            T = xs(ec[:, None] * Ls[l - 1][3], 0)
            a = snd(xs(mu(u2, T)))
            v.ad(1, a)
            w, t, o2 = sumr(a, [[u2, T]], 3)
            nv = snd(int(t[0][1][0]))
            res.append(w.ad(int(t[0][0][0]), nv))
        wb = xs(ec[:, None] * W, 0)
        ls = [0]
        if l % 3 == 0:
            v, t, ls = sumr(v, [[u, wb]], 1)
            u, wb = t[0]
        cl[2 + l] = v
        U[2 + l] = u[:16]
        Wb[2 + l] = wb[:16]
        tv[2 + l] = xs(mu(u[:16], wb[:16]))
        w = np.zeros((16, 2, 256), np.int64)
        w[1:7] = mu(ec.reshape(256, 4, 2).transpose(1, 2, 0)[:3, None], eq(ls)[None, :, None, None]).reshape(6, 2, 256)
        wt[2 + l] = w
        if l:
            v = nv.sc(1)
            r = rho + o2
    st['cat'] = 's3'
    g0, g1, th = co(3)
    sr = lambda p: p[0] ^ m1(th, p[1])
    v = V(m1(1, *([g0, g1] * ((8 - len(lst)) // 2)), *[(g0, g1)[i & 1] ^ sr(p) for i, p in enumerate(lst)]))
    ab = (mu(SL[0], SL[1]) ^ SL[2]).reshape(2, 512)[:, :16].reshape(8, 4)
    D = SL[3].reshape(2, 512)[:, :16].reshape(8, 4)
    v, r = tree(v, np.array([(g0, g1)[i & 1] ^ sr(ab[i, :2]) for i in range(8)]), [], 0, 3)
    v.p ^= g0 ^ m1(r[2], g0 ^ g1)
    vF = v
    st['cat'] = 's4'
    Ts = np.array([sr(p) for p in (tab + [tab[0]] * 4)[:4]])
    M = np.zeros(4, np.int64)
    er = eq(r)
    for i in range(0, 8, 2):
        M[2 * D[i, 0] + D[i, 1]] ^= er[i] * D[i, 3]
    y = snd(xs(mu(Ts, M)))
    v, t, ro = sumr(y, [[Ts, M]], 2)
    a = snd(int(t[0][1][0]))
    res.append(v.ad(int(t[0][0][0]), a))
    cs = np.array([1 ^ ro[0], 1 ^ ro[1], 1, 0])
    v, r2 = tree(a.sc(1), (D ^ cs).ravel(), r, 3, 5)
    v.p ^= xs(mu(cs, eq(r2[3:])))
    vI = v
    st['pl'] = 2
    st['cat'] = 's5'
    for k in range(2, 6):
        a = snd(tv[k])
        res.append(cl[k].ad(1, a))
        cl[k] = a
    rp, rpp, ta = co(9), co(1), co()
    v = V()
    p = 1
    ps = []
    for e in res + [vF, y, vI]:
        p = m1(p, ta)
        ps.append(p)
        v.ad(p, e)
    w = np.zeros((2, 512), np.int64)
    w2 = w.copy()
    e1, e2 = eq(rp), eq(rpp)
    res = []
    for rn in runs:
        w[:, rn] = mu(e2, xs(e1[rn]))[:, None]
    w[:, :16] = mu(er[:, None], np.array([ps[-3], m1(ps[-3], th), ps[-2], m1(ps[-2], th)])[None]).reshape(2, 16)
    w2[:, :16] = mu(ps[-1], eq(r2)).reshape(2, 16)
    for i in [i for i in v.d if i < 1000]:
        w2[:, 256 + i] = mu(e2, v.d.pop(i))
    st['cat'] = 's6'
    v, t, o = sumr(v, [[w.ravel(), SL[0], SL[1]], [w.ravel(), SL[2]], [w2.ravel(), SL[3]]], 10, 3)
    a, b = snd(int(t[0][1][0]), 'ab'), snd(int(t[0][2][0]), 'ab')
    c, d = snd(int(t[1][1][0])), snd(int(t[2][1][0]))
    wv = int(t[0][0][0])
    v.p ^= m1(wv, a.p, b.p)
    res.append(v.ad(wv, c).ad(int(t[2][0][0]), d))
    e4 = eq(co(2))
    v = V()
    en, ek = eq(o[1:]), eq(o[:1])
    u = np.zeros((256, 8, 16), np.int64)
    wb = u.copy()
    un = UN + ([MU] if mut == 'nocut' else [])
    for t, z in enumerate((a, b, c, d)):
        v.ad(e4[t], z)
        for s, f in FM[t].items():
            for uu, bb, i, cf in f:
                u[bb, uu, i] ^= m1(e4[t], en[s], cf)
    for j, z in enumerate(un):
        wb[:, j] = xs(ek[:, None, None] * F[z], 0)
    wb[0, 6, 0] = 1
    v, t, rc = sumr(v, [[u.ravel(), wb.ravel()]], 11)
    U[0], Wb[0] = t[0]
    ei, eu = eq(rc[:8]), eq(rc[8:])
    w = np.zeros((16, 2, 256), np.int64)
    for j, z in enumerate(un):
        w[z] = mu(mu(eu[j], ek)[:, None], ei[None])
    wt[0] = w
    w = 0 * w
    w[MU, 0, 192:] = ei[192:]
    wt[1] = w
    U[1] = 0 * U[0]
    Wb[1] = xs(ei[192:, None] * F[MU, 0, 192:], 0)
    st['cat'] = 's7'
    z = co()
    p = 1
    for k in range(1, 6):
        p = m1(p, z)
        U[k] = mu(p, U[k])
        if k > 1:
            v.ad(p, cl[k])
    v, t, xi = sumr(v, [[U[k], Wb[k]] for k in range(6)], 4)
    sh = m1(ei[0], eu[6], eq(xi)[0])
    ak = [snd(int(t[k][1][0]) ^ (sh if k == 0 and mut != 'constin' else 0)) for k in range(6)]
    for k in range(6):
        v.ad(int(t[k][0][0]), ak[k])
    if mut != 'constin':
        v.p ^= m1(int(t[0][0][0]), sh)
    res.append(v)
    z = co()
    p = 1
    v = V()
    X = 0
    for k in range(6):
        v.ad(p, ak[k])
        X = X ^ mu(p, wt[k])
        p = m1(p, z)
    if mut == 'constboth':
        v.p ^= sh
    X = mu(X.reshape(-1, 2).T[None], eq(xi[:2])[:, None, None]).reshape(8, -1)
    fb = F.reshape(-1, 2, 4, 4).transpose(2, 1, 0, 3).reshape(8, -1, 4)
    s = [xs(X * fb[..., l]) for l in range(4)]
    for y_ in s:
        snd(y_, 'S')
    v.p ^= xs(mu(eq(xi[2:]), s))
    res.append(v)
    sg = co(4)
    v = V()
    al = 0 * X
    s = np.array(s)
    for j in range(4):
        v.p ^= m1(sg[j], xs(mu(TH, s)))
        al ^= mu(sg[j], X)
        s = mu(s, s)
        X = mu(X, X)
    st['cat'] = 's8'
    v, t, zz = sumr(v, [[al.ravel(), xs(fb * np.array(TH), 2).ravel()]], 3)
    a1, ps_ = t[0]
    z = co()
    p = 1
    for e in res:
        p = m1(p, z)
        v.ad(p, e)
    e0 = xs(mu(a1, ps_))
    snd(e0, 'e0')
    ok = v.p == e0 ^ xs([m1(c, pi[PB + i - 1000]) for i, c in v.d.items()])
    return ok, out, (st['a'], st['p'], st['b'])


def masks(s):
    q = np.random.RandomState(s)
    pi = q.randint(0, 65536, 4096)
    return dict(
        low=q.randint(0, 2, (2, 256, 16)),
        seg=q.randint(0, 2, (256, 16)),
        pi=pi,
        w=[int(x) for x in q.randint(0, 65536, 30 + NS)],
    )


def inp(s, n, bad=''):
    r = random.Random(s)
    pr = lambda: [r.getrandbits(16), r.getrandbits(16)]
    tab = [pr() for _ in range(3)]
    lst = [pr() for _ in range(n)]
    S = [[0, pr(), pr() if i % 2 == 0 else [], r.getrandbits(2)] for i in range(8)]
    for t in range(2):
        for p, i in zip(lst[t::2], r.sample(range(t, 8, 2), n // 2)):
            S[i][0] = 1
            S[i][1] = p
            if t == 0:
                S[i][2] = (tab + [tab[0]])[S[i][3]] if bad != 'anchor' else pr()
    if bad == 'list':
        lst[1] = pr()
    return lst, tab, S, s


cn = lambda s, d=0: [
    (lambda x: x if not d or x % 4 else x >> 2 & 1)(random.Random(1000 * s + i).getrandbits(16)) for i in range(400)
]
if __name__ == '__main__':
    print(
        'complete',
        [run(inp(s, n), masks(s), cn(s, s % 2))[0] for s, n in enumerate((0, 2, 4, 6, 8, 4))],
        'counts',
        run(inp(1, 4), masks(1), cn(1))[2],
    )
    print(
        'controls (must fail): bad anchor, bad list, zero table, a_0 with constant, constant in both residuals',
        [
            run(inp(2, 4, b), masks(2), cn(2), m, z)[0]
            for b, m, z in (('anchor', '', 0), ('list', '', 0), ('', '', 1), ('', 'constin', 0), ('', 'constboth', 0))
        ],
    )
    for mut in ('', 'nocut'):
        for zero in (0, 1):
            base = run(inp(3, 4), masks(3), cn(3), mut, zero)
            print('mut', mut, 'zero', zero, 'complete', base[0])
            for nm, k, i in (
                ('single0', 'w', 30), ('single169', 'w', 199), ('pair4a', 'w', 12), ('ra', 'w', 27), ('rb', 'w', 28),
                ('low', 'low', (1, 5, 3)), ('f_pad', 'seg', (7, 2)), ('f_ring', 'seg', (200, 5)),
                ('pi_pad3', 'pi', 2304 + 3), ('pi_pad90', 'pi', 2304 + 90), ('pi_else', 'pi', 300),
            ):
                m = masks(3)
                m[k][i] ^= 1
                o = run(inp(3, 4), m, cn(3), mut, zero)[1]
                c = {}
                for (a, x), (_, y) in zip(base[1], o):
                    if x != y:
                        c[a] = c.get(a, 0) + 1
                print(' ', nm, c)
