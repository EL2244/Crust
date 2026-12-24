# Planted test of the rank lemma, the canonical-space claim, the extractor and the block fold. F=GF(16), char 2, R'
# non-reduced (k2=2) or not (k2=3).
import random, sys
from collections import Counter

E = [1] * 30
Lg = [0] * 16
for i in range(1, 30):
    x = E[i - 1] << 1
    E[i] = x ^ 19 if x & 16 else x
for i in range(15):
    Lg[E[i]] = i
mu = lambda a, b: E[Lg[a] + Lg[b]] if a and b else 0
iv = lambda a: E[15 - Lg[a]]


def tr(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def ad(a, b):
    if len(a) < len(b):
        a, b = b, a
    return tr([x ^ (b[i] if i < len(b) else 0) for i, x in enumerate(a)])


def ml(a, b):
    o = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                o[i + j] ^= mu(x, y)
    return tr(o)


def dm(a, b):
    a = list(a)
    q = [0] * max(len(a) - len(b) + 1, 0)
    c = iv(b[-1])
    for i in range(len(q) - 1, -1, -1):
        t = mu(a[i + len(b) - 1], c)
        q[i] = t
        for j, y in enumerate(b):
            a[i + j] ^= mu(t, y)
    return tr(q), tr(a)


def gcd(a, b):
    while b:
        a, b = b, dm(a, b)[1]
    return a


def inv(a, M):
    r0, r1, s0, s1 = M, dm(a, M)[1], [], [1]
    while r1:
        q, r = dm(r0, r1)
        r0, r1, s0, s1 = r1, r, s1, ad(s0, ml(q, s1))
    return dm(ml(s0, [iv(r0[0])]), M)[1] if len(r0) == 1 else None


def ev(a, x):
    o = 0
    for c in a[::-1]:
        o = mu(o, x) ^ c
    return o


rp = lambda n: tr([random.randrange(16) for _ in range(n)])


def irr(d):
    while 1:
        m = [random.randrange(16) for _ in range(d)] + [1]
        x = [0, 1]
        ok = 1
        for i in range(d // 2):
            for _ in range(4):
                x = dm(ml(x, x), m)[1]
            if len(gcd(m, ad(x, [0, 1]))) > 1:
                ok = 0
                break
        if ok:
            return m


pad = lambda a, n: a + [0] * (n - len(a))


def Z(S):
    o = [1]
    for x in S:
        o = ml(o, [x, 1])
    return o


def red(B, v, t=None):  # B: list of (pivot,vec,track)
    v = list(v)
    for p, w, u in B:
        c = v[p]
        if c:
            v = [a ^ mu(c, b) for a, b in zip(v, w)]
            if t is not None:
                t = [a ^ mu(c, b) for a, b in zip(t, u)]
    return v, t


def add(B, v, t=None):
    v, t = red(B, v, t)
    p = next((i for i, c in enumerate(v) if c), None)
    if p is None:
        return False
    c = iv(v[p])
    B.append((p, [mu(c, x) for x in v], t and [mu(c, x) for x in t]))
    return True


def sm(l):
    o = []
    for x in l:
        o = ad(o, x)
    return o


sp = lambda f, k: tr([f[i // k] if i % k == 0 else 0 for i in range(len(f) * k)])
cnt = Counter()


def one(k1, k2, D, D2, t, t0, r=2):
    k = k1 * k2
    d = k - 1
    a = d + t0
    xs = random.sample(range(16), a)
    M0 = irr(t)
    Mz = irr(D2)
    M1 = sp(Mz, k2)
    t1 = len(M1) - 1
    dA = t + t1

    def cand(s, pole):
        while 1:
            e = random.randint(0, s)
            p = pad(rp(e), e) + [1]
            if pole:
                p = next((f for f in (irr(D2) for _ in range(300)) if not dm(M1, f)[1]), p)
            g = [rp(k + s) for _ in range(r)]
            if all(ev(p, x) for x in xs) and len(p) - 1 <= s:
                return p, g
            pole = 0

    s = random.randrange(3)
    p, g = cand(s, random.random() < 0.15)
    u = random.randrange(3)
    two = random.random() < 0.2
    val = lambda p, g, x: [mu(ev(h, x), iv(ev(p, x))) for h in g]
    v = {x: val(p, g, x) if i >= u else [random.randrange(16) for _ in range(r)] for i, x in enumerate(xs)}
    phi = [rp(t) for _ in range(r)]
    B = [[rp(k1) for c in range(k2)] for i in range(r)]
    psi = [sm(ml([0] * (k2 - 1 - c) + [1], sp(dm(B[i][c], Mz)[1], k2)) for c in range(k2)) for i in range(r)]
    if two:  # junk in one direction killed by phi and psi: forces the split case
        phi[1] = []
        psi[1] = []
        B[1] = [[] for c in range(k2)]
        for x in xs[u : u + 2]:
            v[x][1] ^= random.randrange(1, 16)
    ip = lambda c, g, M: dm(sm(ml(x, y) for x, y in zip(c, g)), M)[1]
    y0 = dm(ml(ip(phi, g, M0), inv(p, M0)), M0)[1]
    pi = inv(p, M1)
    y1 = dm(ml(ip(psi, g, M1), pi), M1)[1] if pi else rp(t1)
    m = random.randrange(4)
    if m == 1:
        y1 = ad(y1, rp(t1))
    if m == 2:
        f = next((f for f in (irr(D2) for _ in range(300)) if not dm(M1, f)[1]), None)
        if f:
            y1 = ad(y1, ml(dm(M1, f)[0], rp(D2)))
    if m == 3 and random.random() < 0.2:
        y0 = ad(y0, rp(t))
    W = {
        x: pad(dm(ml(ad(ip(phi, [tr([c]) for c in v[x]], M0), y0), inv([x, 1], M0)), M0)[1], t)
        + pad(dm(ml(ad(ip(psi, [tr([c]) for c in v[x]], M1), y1), inv([x, 1], M1)), M1)[1], t1)
        for x in xs
    }
    random.shuffle(xs)
    B0 = xs[:d]
    I = []
    ker = []
    S0 = list(B0)
    for x in xs[d:]:
        S = B0 + [x]
        lam = [iv(ev(Z([z for z in S if z != y]), y)) if y in S else 0 for y in xs]
        w = [0] * dA
        for y, c in zip(xs, lam):
            w = [q ^ mu(c, z) for q, z in zip(w, W[y])]
        if add(I, w, lam):
            S0.append(x)
        else:
            ker.append((x, red(I, w, lam)[1]))
    rho = len(I)
    if rho >= t0:
        cnt['full'] += 1
        return
    pg = []
    for x, lam in ker:
        S = S0 + [x]
        q = {y: Z([z for z in S if z != y]) for y in S}
        c = dict(zip(xs, lam))
        assert c[x] and all(c[y] == 0 for y in xs if y not in S)
        P = sm(ml(tr([c[y]]), q[y]) for y in S)
        G = [sm(ml(tr([mu(c[y], v[y][i])]), q[y]) for y in S) for i in range(r)]
        assert len(P) - 1 <= rho and all(len(h) - 1 <= d + rho for h in G)
        pg.append((P, G))
    if len({tuple(tuple(dm(ml(h, inv(P, M0)), M0)[1]) for h in G) for P, G in pg}) > 1:
        cnt['split'] += 1
        return
    rs = set()
    for P, G in pg:
        h = P
        for y in G:
            h = gcd(h, y)
        h = ml(h, [dm(P, h)[0][-1]])
        P = dm(P, h)[0]
        G = [dm(y, h)[0] for y in G]
        rs.add(repr((P, G)))
    assert len(rs) == 1 and P[-1] == 1
    S_ = max([len(P) - 1] + [len(y) - 1 - d for y in G])
    U = [x for x in xs if any(mu(ev(P, x), v[x][i]) != ev(G[i], x) for i in range(r))]
    assert ip(phi, G, M0) == dm(ml(y0, P), M0)[1]
    De = ad(ip(psi, G, M1), dm(ml(y1, P), M1)[1])
    assert rho >= S_ + len(U) + (D2 if De else 0)
    N = []
    for M, c, y, Mo in ((M0, phi, y0, M1), (M1, psi, y1, M0)):
        # coefficient of X^j in M(X)/(X-root), as a polynomial in the root
        n = len(M) - 1
        fl = [tr(M[j + 1 :]) for j in range(n)]
        L = max(map(len, G + [P]))
        num = [ad(sm(ml(c[i], tr([pad(G[i], L)[j]])) for i in range(r)), ml(y, tr([pad(P, L)[j]]))) for j in range(L)]
        pr = [pad(dm(sm(ml(num[j], fl[e - j]) for j in range(L) if 0 <= e - j < n), M)[1], n) for e in range(L + n)]
        N += [ml(tr([z[b] for z in pr]), Mo) for b in range(n)]
    den = ml(P, ml(M0, M1))
    rows = []
    for j in range(dA):
        q, rm = dm(N[j], den)
        rows.append(pad(rm, len(den)) + pad(q, d + t0 + 2)[d:] + [ev(q, x) ^ W[x][j] for x in U])
    J = []
    for col in zip(*rows):
        add(J, col)
        assert not any(red(I, col)[0])
    assert len(J) == rho
    # block fold: top(y') nu(zeta) = sum B G (zeta), with nu the minimal annihilator of X^k2 mod p
    if not De:
        Bs = []
        T = [1]
        e = len(P) - 1
        nu = None
        for j in range(e + 1):
            w = pad(dm(T, P)[1], max(e, 1))
            un = [int(i == j) for i in range(e + 1)]
            if not add(Bs, w, un):
                nu = tr(red(Bs, w, un)[1])
                break
            T = ml(T, [0] * k2 + [1])
        co, rm = dm(sp(nu, k2), P)
        assert not rm
        Gc = [[tr(ml(y, co)[c::k2]) for c in range(k2)] for y in G]
        assert all(len(z) <= k1 + S_ for y in Gc for z in y)
        assert (
            dm(ml(tr(y1[k2 - 1 :: k2]), nu), Mz)[1]
            == dm(sm(ml(B[i][c], Gc[i][c]) for i in range(r) for c in range(k2)), Mz)[1]
        )
    cnt[
        'one',
        'k2',
        k2,
        's',
        S_,
        'u',
        len(U),
        'false y1',
        bool(De),
        'p unit',
        inv(P, M1) is not None,
        'tight',
        rho == S_ + len(U) + (D2 if De else 0),
    ] += 1


random.seed(1)
for i in range(int(sys.argv[1]) if len(sys.argv) > 1 else 20000):
    one(*random.choice([(3, 2, 3, 2, 7, 6), (2, 3, 2, 2, 7, 7), (3, 2, 3, 3, 8, 8), (2, 2, 2, 2, 6, 6)]))
for x in sorted(cnt.items(), key=str):
    print(x)
print('no assertion failed')
