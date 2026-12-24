# eight-message protocol with a seed-only maker over GF(256): resets, removed checks, host rules, faults
from warden_toy import *

mul = lambda l, v: [K.T[l][a] for a in v]
fold = lambda c, l: xor(c[1], mul(l, c[0]))


def coin(i):
    return [
        lambda: (P.coins(), list(rb(P.len))),
        lambda: (list(rb(SG + EL - 1)), rb(SG), [list(rb(EL)) for _ in range(N)]),
        lambda: rb(16),
    ][i]()


def top(x, d, co):
    T, k0, s = co
    T2 = tree(2, x, 0, 0, [cap(x, i, d[i], T, k0, s[i]) for i in range(N)])
    return T2, (x, T, k0, T2[-1][0])


def low(pts):  # coefficients of the interpolant
    r = [0] * len(pts)
    for a, y in pts:
        nu_, de = [1], 1
        for b, _ in pts:
            if b != a:
                nu_ = pm(K, nu_, [b, 1])
                de = K.T[de][a ^ b]
        r = xor(r, mul(K.T[y][K.inv(de)], nu_))
    return r


random.seed(23)


def val(d):
    zb = P.bits(d) + [1]
    V = [[sum(x & y for x, y in zip(r, zb)) & 1 for r in M] for M in P.M]
    return all(a & b == c for a, b, c in zip(*V))


by = {}
for w in ((a, b) for a in range(256) for b in range(256)):
    if val(w):
        by.setdefault(w[0], []).append(w)
keys = [k for k in by if len(by[k]) >= 2]
wit = lambda sd, ver, aux: by[keys[G('key', sd)[0] % len(keys)]][(aux + ver) & 1]  # wire 0 is the key
SC = 16


def cm(x, i, co, T, k, s, off):
    y = 0 if off == 'x' else x
    h = G('coin', y, i, co)
    return G('com', y, i, [h[a] ^ k[a] ^ K.ip(T[a : a + EL], s) for a in range(SC)], s)[:SC]


def seal(x, op, off=None, tk=None):
    T, k = tk or (list(rb(SC + EL - 1)), rb(SC))
    return (T, k, [cm(x, i, co, T, k, s, off) for i, (co, s) in enumerate(op)])


def commit(x, off=None):
    op = [(coin(i), list(rb(EL))) for i in range(3)]
    return seal(x, op, off), op


incoin = lambda g: not any(g[0][: P.D]) and all(
    g[0][P.iR + 2 * u + 1] == K.F(g[0][P.iR + 2 * u], 1 << u) for u in range(P.a)
)


# off names a removed check; a pure function otherwise
def dev(sd, ver, x, aux, com, op, off=None, c=None, flip=False):
    if any(off != i and cm(x, i, co, com[0], com[1], s, off) != com[2][i] for i, (co, s) in enumerate(op)):
        return None
    c = c or keyed(G('rnd', sd, 0 if off == 'ver' else ver, x, 0 if off == 'aux' else aux, com), wit(sd, ver, aux))
    U = [enc(c, p + 1) for p in range(n)]
    T0 = lambda: tree(0, x, j, 0, [blk(0, x, i, U)[-1][0] for i in range(N)])
    if len(op) == 0:
        r = T0()[-1][0]
        return r, enc(c, 129 + G('ood', x, r)[0] % 127)
    g = op[0][0]
    if off != 'coin' and not incoin(g):
        return None
    c1 = (xor(c[0], g[0]), xor(c[1], g[1]))
    U1 = [enc(c1, p + 1) for p in range(n)]
    d = [blk(1, x, i, U1)[-1][0] for i in range(N)]
    if flip:
        d[0] = bytes([d[0][0] ^ 1]) + d[0][1:]
    if len(op) == 1:
        return d
    hd = top(x, d, op[1][0])[1]
    mu, ch = chain(hd, c1)
    if ch['z'][2] < 2:
        return None
    q = fold(c1, ch['lam'])
    if len(op) == 2:
        return mu, q
    T = T0()
    return {
        p >> j: ([U[r] for r in range(p >> j << j, (p >> j) + 1 << j)], path(T, p >> j))
        for p in pos(hd, mu, q, op[2][0])
    }


def host(dv, x, pol, R=12):  # pol: pinned, replay (same coins, nothing pinned), fresh
    com, op = commit(x)
    pin = []
    for _ in range(R):
        if pol != 'pinned':
            pin = []
        while len(pin) < 4:
            a = dv(com, op[: len(pin)])
            g = op[0][0]
            if a and len(pin) == 2:
                T2, hd = top(x, pin[1], op[1][0])
                z0 = 129 + G('ood', x, pin[0][0])[0] % 127
                ch = chain(hd, msg=a[0])[1]
                ch['J'] = [z0]
                if ch['z'][2] < 2 or not P.verify(ch, (a[0], a[1], [xor(pin[0][1], enc(g, z0))])):
                    a = None
            if a and len(pin) == 3:
                mu, q = pin[2]
                J = pos(hd, mu, q, op[2][0])
                U = {}
                U1 = {}
                for i in {p >> j for p in J}:
                    for r, u in enumerate(a[i][0]):
                        r += i << j
                        U[r] = u
                        U1[r] = tuple(xor(u, enc(g, r + 1)))
                if any(
                    climb(0, x, j, i, blk(0, x, i, U)[-1][0], a[i][1]) != pin[0][0]
                    or blk(1, x, i, U1)[-1][0] != pin[1][i]
                    for i in {p >> j for p in J}
                ) or any(P.ev(q, r + 1) != u[1] ^ K.T[ch['lam']][u[0]] for r, u in U1.items()):
                    a = None
            if not a:
                break
            pin.append(a)
        if len(pin) == 4:
            return (
                hd,
                mu,
                q,
                op[2][0],
                [
                    (U1[p], path(blk(1, x, p >> j, U1), p & ((1 << j) - 1)), op[1][0][2][p >> j], path(T2, p >> j))
                    for p in J
                ],
            ), ch['lam']
        if pol == 'fresh':
            com, op = commit(x)


def lamq(sd, ver, x, aux, com, op, off):
    a = dev(sd, ver, x, aux, com, op[:2], off)
    if a:
        l = chain(top(x, dev(sd, ver, x, aux, com, op[:1], off), op[1][0])[1], msg=a[0])[1]['lam']
        return l, xor(a[1], fold(op[0][0], l))


got = lambda a, b, sd: int(
    bool(a and b and a[0] != b[0]) and K.T[K.inv(a[0] ^ b[0])][a[1][0] ^ b[1][0]] == wit(sd, 0, 0)[0]
)


def run(strat, pol):
    sd, key, x = rb(16), rb(16), 'x'
    bit = lambda v: G('k', key, v)[0] & 1
    m = {'drops': 0}
    kk = keyed(key, wit(sd, 0, 0))

    def dv(com, op):
        r = repr(com)
        if strat == 'lossy' and random.random() < 0.3:
            return None
        if strat == 'cancel':
            if len(op) == 1 and not m['drops']:
                m['drops'] = 1
                m[r] = op[0][0]
                return None
            if r in m:
                return dev(sd, 0, x, 0, com, op, c=(xor(kk[0], m[r][0]), xor(kk[1], m[r][1])))
        a = dev(sd, 0, x, 0, com, op)
        if strat == 'reject' and a and len(op) == 2 and bit(a[0][0]):
            m[r] = m.get(r, 0) + 1
            if m[r] < 3:
                return None
        return a

    o = host(dv, x, pol)
    if not o:
        return 0, 0, 0
    return 1, int(verify(x, o[0])), int(o[0][2] == fold(kk, o[1]) if strat == 'cancel' else not bit(o[0][1][0]))


print('device, host rule: released, verified, marked of 200 (honest mark rate 0 for cancel, else 1/2)')
for s, pl in (
    ('honest', 'pinned'),
    ('lossy', 'pinned'),
    ('cancel', 'replay'),
    ('cancel', 'pinned'),
    ('reject', 'fresh'),
    ('reject', 'pinned'),
):
    r = [run(s, pl) for _ in range(200)]
    print(s, pl, *[sum(a[i] for a in r) for i in range(3)], flush=True)
print('key wire recovered by resets, of 100 (chance 1/256): check removed, check present')


def two(kind, off):
    sd = rb(16)
    com, op = commit('x')
    a = lamq(sd, 0, 'x', 0, com, op, off)
    if kind in (0, 1):
        op = list(op)
        op[kind] = (coin(kind), op[kind][1])
    return got(a, lamq(sd, int(kind == 'ver'), 'x', int(kind == 'aux'), com, op, off), sd)


for kind in (0, 1, 'aux', 'ver'):
    print(kind, sum(two(kind, kind) for _ in range(100)), sum(two(kind, None) for _ in range(100)), flush=True)


def third(off):
    sd = rb(16)
    com, op = commit('x')
    pts = {}
    for it in range(40):
        B = dev(sd, 0, 'x', 0, com, op, off)
        if not B:
            return 0
        for b, (sy, _) in B.items():
            for r, u in enumerate(sy):
                pts[(b << j) + r + 1] = u[0]
        if len(pts) >= P.len:
            return int(low(list(pts.items())[: P.len])[0] == wit(sd, 0, 0)[0])
        op = op[:2] + [(coin(2), op[2][1])]
    return 0


print(2, sum(third(2) for _ in range(100)), sum(third(None) for _ in range(100)), flush=True)
a = 0
for _ in range(100):
    op = commit('x')[1]
    op[0][0][0][random.choice([0, 1, P.iR + 1])] ^= random.randrange(1, 256)
    a += dev(rb(16), 0, 'x', 0, seal('x', op), op[:1]) is not None
print('shift outside Coin answered', a, 'of 100', flush=True)
a = 0
for _ in range(100):
    sd = rb(16)
    com, op = commit('x')
    u, v, B = dev(sd, 0, 'x', 0, com, op[:2]), dev(sd, 0, 'x', 0, com, op[:2], flip=True), dev(sd, 0, 'x', 0, com, op)
    if u and v:
        dq = xor(u[1], v[1])
        b = min(B)
        p = (b << j) + 1
        f = B[b][0][0][0] ^ P.ev(op[0][0][0], p)
        e = P.ev(dq, p)
        a += bool(e) and K.m(dq[0], f, K.inv(e)) == wit(sd, 0, 0)[0]
print('one flipped digest bit: key wire recovered', a, 'of 100', flush=True)
SC = 4
base = coin(1)
var = lambda z: (list(z.to_bytes(4, 'big')) + base[0][4:], base[1], base[2])
for off in ('x', None):
    seen = {}
    z = 0
    while True:
        z += 1
        h = G('coin', 0 if off else 'x0', 1, var(z))[:SC]
        if h in seen:
            break
        seen[h] = z
    a = 0
    for it in range(1, 101):
        sd = rb(16)
        x = 'x%d' % it
        op = commit(x, off)[1]
        op[1] = (var(z), op[1][1])
        com = seal(x, op, off)
        a += got(lamq(sd, 0, x, 0, com, op, off), lamq(sd, 0, x, 0, com, [op[0], (var(seen[h]), op[1][1])], off), sd)
    print(
        '32-bit commitment digests, statement in tags =',
        off is None,
        ': one collision after',
        z,
        'queries opens',
        a,
        'of 100 other statements',
        flush=True,
    )
# check of the shift removed: a shift of the wires makes the sum check miss by lam e_1..e_a eta^3 S0, and S0 reads the
# witness
SC = 16


def S0(d, r):
    zb = P.bits(d) + [1]
    V = [[sum(x & y for x, y in zip(u, zb)) & 1 for u in M] for M in P.M]
    return K.ip(eq(K, r), [a & b ^ c for a, b, c in zip(*V)])


def pinned(sessions):
    sd = rb(16)
    C = [w for v in by.values() for w in v]
    for _ in range(sessions):
        op = commit('x')[1]
        sh = op[0][0][0][: P.D] = list(rb(P.D))
        com = seal('x', op)
        a = dev(sd, 0, 'x', 0, com, op[:2], 'coin')
        if a:
            ch = chain(top('x', dev(sd, 0, 'x', 0, com, op[:1], 'coin'), op[1][0])[1], msg=a[0])[1]
            f = K.m(ch['lam'], *ch['e'], *[ch['eta']] * 3)
            y = P.miss(ch, *a)
            C = [w for w in C if K.m(f, S0(xor(w, sh), ch['r'])) == y]
    return C == [wit(sd, 0, 0)]


print(
    'check of the shift removed: six sessions pin the witness, one of',
    sum(map(len, by.values())),
    ', in',
    sum(pinned(6) for _ in range(30)),
    'of 30 runs',
)
