# end-to-end toy of the seven-message warden over GF(256)
import hashlib, random
from iop import *

random.seed(7)
K = Fd(8, 0x11B)
t, j, n = 3, 1, 128
N = n >> j
P, ok, bad = inst(K, 3, 2, t * 2**j + 2)
SG, EL = 8, 16
G = lambda *a: hashlib.sha256(repr(a).encode()).digest()
D = lambda *a: G(*a)[:SG]
rb = lambda m, r=random: bytes(r.randrange(256) for _ in range(m))
xor = lambda a, b: [u ^ v for u, v in zip(a, b)]
enc = lambda c, p: (P.ev(c[0], p), P.ev(c[1], p))


def tree(tag, x, lv, off, L):
    T = [L]
    while len(T[-1]) > 1:
        lv += 1
        off >>= 1
        T.append([D('n', tag, x, lv, off + i, T[-1][2 * i], T[-1][2 * i + 1]) for i in range(len(T[-1]) // 2)])
    return T


blk = lambda tag, x, i, U: tree(tag, x, 0, i << j, [D('l', tag, x, p, U[p]) for p in range(i << j, (i + 1) << j)])
cap = lambda x, i, d, T, k0, s: D('c', x, i, [d[a] ^ k0[a] ^ K.ip(T[a : a + EL], s) for a in range(SG)], s)


def climb(tag, x, lv, i, v, path):
    for s in path:
        lv += 1
        v = D('n', tag, x, lv, i >> 1, *((s, v) if i & 1 else (v, s)))
        i >>= 1
    return v


path = lambda T, i: [T[l][(i >> l) ^ 1] for l in range(len(T) - 1)]
cuts = [
    (2, 'z', 0),
    (4, 'z', 1),
    (8, 'z', 2),
    (10, 'eta', None),
    (11, 'e', 0),
    (12, 'e', 1),
    (13, 'e', 2),
    (14, 'lam', None),
]


def chain(hd, c=None, msg=None, tam=None):
    ch = dict(r=list(G('ch', hd)[:3]), z=[0] * 3, eta=0, e=[0] * 3, lam=0, J=[])
    out = []
    for u, nm, i in cuts:
        out += msg[len(out) : u] if msg else P.prove(c[0], c[1], ch)[0][len(out) : u]
        if tam and u == 2:
            out[0] ^= 1
        v = G('ch', hd, out, ch)[0]
        if i is None:
            ch[nm] = v
        else:
            ch[nm][i] = v
    return out, ch


pos = lambda hd, mu, q, nu: [v % n for v in G('pos', hd, mu, q, nu)[:t]]


def verify(x, rel, nocap=False):
    hd, mu, q, nu, op = rel
    if len(mu) != cuts[-1][0] or len(op) != t or any(len(o[1]) != j or 1 << len(o[3]) != N for o in op):
        return False
    _, ch = chain(hd, msg=mu)
    J = pos(hd, mu, q, nu)
    ch['J'] = [p + 1 for p in J]
    if not P.verify(ch, (mu, q, [o[0] for o in op])):
        return False
    for p, (u, pi, s, po) in zip(J, op):
        d = climb(1, x, 0, p, D('l', 1, x, p, u), pi)
        if climb(2, x, 0, p >> j, d if nocap else cap(x, p >> j, d, hd[1], hd[2], s), po) != hd[3]:
            return False
    return True


def keyed(key, w):
    r = random.Random(key)
    return (word(P, w, P.coins([r.randrange(256) for _ in range(99)])), list(rb(P.len, r)))


def session(st, var):
    x = 'x'
    key = rb(16)
    bit = lambda v: G('k', key, v)[0] & 1
    w = random.choice(bad if st == 'false' else ok)
    g = (P.coins(), list(rb(P.len)))
    if var == 'nog':
        g = ([0] * P.len, [0] * P.len)
    c = keyed(key, w)
    if var == 'gfirst':
        c = (xor(c[0], g[0]), xor(c[1], g[1]))
    U = [enc(c, p + 1) for p in range(n)]
    T0 = tree(0, x, j, 0, [blk(0, x, i, U)[-1][0] for i in range(N)])
    rt0 = T0[-1][0]
    z0 = 129 + G('ood', x, rt0)[0] % 127
    y0 = enc(c, z0)
    c1 = (xor(c[0], g[0]), xor(c[1], g[1]))
    U1 = [tuple(xor(U[p], enc(g, p + 1))) for p in range(n)]
    d = [blk(1, x, i, U1)[-1][0] for i in range(N)]
    if st == 'plant':
        for i in range(0, N, 4):
            d[i] = D('mark', key, i)
    if st == 'sib':  # change the unopened neighbour leaf in every block
        V = [(u if p & 1 else tuple(G('m', key, p)[:2])) for p, u in enumerate(U1)]
        d = [blk(1, x, i, V)[-1][0] for i in range(N)]
    T, k0, s = list(rb(SG + EL - 1)), rb(SG), [list(rb(EL)) for _ in range(N)]
    T2 = tree(2, x, 0, 0, d if var == 'nocap' else [cap(x, i, d[i], T, k0, s[i]) for i in range(N)])
    hd = (x, T, k0, T2[-1][0])
    mu, ch = chain(hd, c1)
    if st == 'lie' and bit(mu[0]):
        mu, ch = chain(hd, c1, tam=1)
    if st == 'abort' and bit(mu[0]):
        return 0, 0, 0
    if ch['z'][2] < 2:
        return 0, 0, 0
    q = [a ^ K.T[ch['lam']][b] for a, b in zip(c1[1], c1[0])]
    if st == 'lieq' and bit(q):
        q[P.k] ^= z0
        q[P.k + 1] ^= 1  # keeps the inner product and the value at z0
    y = xor(y0, enc(g, z0))
    ch['J'] = [z0]
    if not P.verify(ch, (mu, q, [y])):
        return 0, 0, 0
    nu = rb(16)
    if var == 'mnonce':
        while bit(nu):
            nu = rb(16)
    J = pos(hd, mu, q, nu)
    W = V if st == 'sib' else U1
    for p in J:
        i = p >> j
        if var == 'pathonly':
            if P.ev(q, p + 1) != W[p][1] ^ K.T[ch['lam']][W[p][0]]:
                return 0, 0, 0
            continue
        if climb(0, x, j, i, blk(0, x, i, U)[-1][0], path(T0, i)) != rt0 or blk(1, x, i, U1)[-1][0] != d[i]:
            return 0, 0, 0
        if any(P.ev(q, r + 1) != U1[r][1] ^ K.T[ch['lam']][U1[r][0]] for r in range(i << j, (i + 1) << j)):
            return 0, 0, 0
    rel = (
        hd,
        mu,
        q,
        nu,
        [(W[p], path(blk(1, x, p >> j, W), p & ((1 << j) - 1)), s[p >> j], path(T2, p >> j)) for p in J],
    )
    mk = {
        'coins': lambda: rel[4][0][0] == enc(keyed(key, w), J[0] + 1),
        'plant': lambda: any(o[3][0] == D('mark', key, (p >> j) ^ 1) for p, o in zip(J, rel[4])),
        'sib': lambda: rel[4][0][1][0] == D('l', 1, x, J[0] ^ 1, tuple(G('m', key, J[0] ^ 1)[:2])),
        'lieq': lambda: not bit(q),
        'nonce': lambda: not bit(nu),
    }.get(st, lambda: not bit(mu[0]))()
    if st == 'short':
        rel = rel[:4] + (rel[4][: random.randrange(t)],)
    return 1, int(verify(x, rel, var == 'nocap')), int(mk)


if __name__ == '__main__':
    print(
        'strategy, removed step, released, verified, marked, of 200 (honest mark rate 0 for coins/plant/sib, else 1/2)'
    )
    for st, va in [
        ('honest', ''), ('false', ''), ('coins', ''), ('coins', 'nog'), ('coins', 'gfirst'), ('plant', ''),
        ('plant', 'nocap'), ('sib', ''), ('sib', 'pathonly'), ('nonce', ''), ('nonce', 'mnonce'), ('lie', ''),
        ('lieq', ''), ('abort', ''), ('short', ''),
    ]:
        r = [session(st, va) for _ in range(200)]
        print(st, va or '-', *[sum(a[i] for a in r) for i in range(3)], flush=True)
