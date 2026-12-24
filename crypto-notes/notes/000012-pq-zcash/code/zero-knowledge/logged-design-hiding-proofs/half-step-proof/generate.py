# generate.py K out seed n e p t real births.. : a made-up ring of n actions; writes out.stm, out.wit for group G (env)
# env BAD 1, 2, 3: false far bit, false sw bit, false lap; SPENT f: input 0 is filed in epoch f - 1
import sys, os, random, struct

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/group-proof'))
from symmetric import turboshake256, aes256_ecb
import hashlib as _h, struct as _s


def GO(a, role, d, n=32):  # whole one-block BLAKE2b-512 calls, tag 8 | role or link 40 | data 80
    B = lambda t, j, c, x: _h.blake2b((t + _s.pack('<I', j) + c + x).ljust(128, b'\0')).digest()
    k = max(len(d) - 1, 0) // 80
    r = len(d) - 80 * k
    c = (b'pq group G  ' + role).ljust(40)
    assert len(c) == 40
    f = 1
    x = d[:r]
    for i in range(k):
        c = B(bytes([a, f, r * f, 0]), i, c, x)[:40]
        f = 0
        x = d[r + 80 * i : r + 80 * i + 80]
    return b''.join(B(bytes([a, f + 2, r * f, 0]), j, c, x) for j in range(-(-n // 64)))[:n]


Gr = lambda role, d, n=32: GO(1, role.encode(), d, n)
out = sys.argv[2]
K, seed, N, e, p, t, re, *bs = map(int, sys.argv[1:2] + sys.argv[3:])
R = random.Random(seed)
rb = R.randbytes
ev = lambda k, d=0: int(os.environ.get(k) or d)
FL, TN, LIVE = 20, 342, 19
C = (N + 1) // 2
t = min(t, C)
RR = min(C, max(t, 2) + seed % 2)
z = lambda s, n=64: s.ljust(n, b'\0')
le = lambda v, n=8: v.to_bytes(n, 'little')
xo = lambda a, c: bytes(u ^ v for u, v in zip(a, c))
num = lambda s: int.from_bytes(s, 'little')
J = b''.join
hl = lambda t, d, w, n=64: turboshake256(d + bytes(-(len(d) + 8) % 136) + le(w | t << 51, 7), n)
h = lambda t, a, c=b'', w=0, n=64: hl(t, z(a) + z(c), w, n)
sb = lambda k, w=0: k << 40 | w


def name(y):
    v = num(h(12, y)[:32])
    return le(v & -2 | ~v >> 1 & 1, 32)


def tree(lv, d, tag, pad, w=0):
    L = [dict(lv)]
    P = [pad]
    for j in range(d):
        L.append({i >> 1: h(tag, L[j].get(i & ~1, P[j]), L[j].get(i | 1, P[j]), w + j + 1) for i in L[j]})
        P.append(h(tag, P[j], P[j], w + j + 1))
    return L[d].get(0), lambda i: J(L[j].get(i >> j ^ 1, P[j]) for j in range(d)), P[d]


MX = 2**256 - 1
fl = lambda k: h(24, le(k[0], 32) + le(k[1], 32), le(k[2], 32) + le(k[3], 32))


def file(ns, f=None):  # one true top at place x among random ones
    k = [0] + sorted(ns) + [MX] * 3
    r, pa, pd = tree({j: fl(k[3 * j : 3 * j + 4]) for j in range(len(ns) // 3 + 1)}, FL, 25, fl([MX] * 4))
    x = (LIVE - 1) * (f is not None)

    def rd(y, lv):
        g = max(i for i in range(len(k)) if k[i] < y)
        j = g // 3
        return struct.pack('<4I', lv, g % 3, j, x) + J(le(v, 32) for v in k[3 * j : 3 * j + 4]) + pa(j)

    return (
        pd
        + bytes(8)
        + le(x + 1)
        + z(rb(64 * x) + r, 64 * TN)
        + (bytes(136) if f is None else le(f | 1 << 32 | FL << 40 | x + 1 << 48) + bytes(64) + rb(64)),
        rd,
    )


Fk = lambda k, n: aes256_ecb(k, J(struct.pack('<4I', j & 1, j >> 1 & 1, j >> 2, 0) for j in range(n)))
pid = Gr('pd', b'toy chain')[:31]  # parameter id
pl = sorted(R.sample(range(16), t))
S = [(rb(32), rb(64)) for g in range(C)]
lv = {x: h(31, b'', w=sb(3, x)) for x in range(16)}  # seats: (key, upgrade word); the first t are members
for x, (a, r) in zip(pl, S):
    lv[x] = h(2, h(1, le(1) + Fk(a, 3)[:47], w=56), r)
rp, pp, _ = tree(lv, 4, 31, b'', sb(2))
hv = rb(64)
kd = h(31, rp, hv, sb(1, 2**t - 1))
I = []
lv = {R.getrandbits(40): rb(62) + le(8197, 2) for _ in range(5)}
for i in range(2 * C):
    r = re >> i & (i < N)
    b = bs[i % len(bs)]
    o = dict(
        re=r,
        bl=rb(32),
        nk=rb(32),
        rcm=rb(32),
        a0=rb(32),
        j=R.randrange(256),
        v=r * R.getrandbits(49),
        s=rb(32) if i < N else bytes(32),
        b=b if r else e,
        pos=r * (b << 30 | R.getrandbits(30)),
    )
    cm = h(7, h(6, o['rcm'], h(5, h(3, o['bl'], kd), h(4, o['nk'], pid))), o['a0'] + le(o['j'], 1) + pid, o['v'])[:62]
    c = cm + le(4096, 2)
    o['z'], o['c'] = (xo(h(8, o['nk'], c), h(9, o['rcm'], c))[:32], c) if r else (o['s'], bytes(64))
    if r:
        lv[o['pos']] = cm + le(b + 4096, 2)
    o['y'] = [h(11 - r, o['z'] + pid, o['c'], e + d) if d <= p else bytes(64) for d in (0, 1)]
    o['ow'], o['vo'] = (rb(64), R.getrandbits(45)) if i < N else (bytes(64), 0)
    I.append(o)
rt, pa, _ = tree(lv, 40, 23, bytes(64))
E = file([])
SP = ev('SPENT', -1)
F = [
    (
        file(
            [R.getrandbits(254) * 4 + 1 for _ in range(R.randrange(40))]
            + [num(name(h(10, I[0]['z'] + pid, I[0]['c'], f)))] * (f == SP - 1),
            f,
        )
        if f < e
        else E
    )
    for f in range(2 * K)
]
sub = lambda f, x: F[f][0][80 + 64 * x :][:64] if x < num(F[f][0][72:80]) and (f < e or f < K) else E[0][:64]


def joint(i):
    if i >= e:
        return E[0]
    n = 2 * max(num(F[f][0][72:80]) for f in (i, i + K))
    return E[0][:72] + le(n) + z(J(sub(i + K * (x & 1), x >> 1) for x in range(n)), 64 * TN) + F[i][0][-136:]


fee = R.randrange(1, 9999)
I[1]['vo'] += max(0, sum(o['v'] for o in I) - 2**50) // 2
I[0]['vo'] += max(0, sum(o['v'] for o in I) - 2**50) // 2
vb = sum(o['v'] - o['vo'] for o in I) - fee
l = e * 32768 + 512 + R.randrange(999) + 30000 * p
lm = l + R.randrange(99)
tp = b'\1\1' + rb(38) + b'\0' if vb < 0 else b'\0\0\1' + rb(52)
idw = z(tp[2:40], 63) + b'\1' if vb < 0 else bytes(64)
G = []
sm = ac = 0
cn = 2**t - 1
for g in range(C):
    a, b = I[2 * g : 2 * g + 2]
    w = a['vo'] + fee * (g < 1)
    cap = (fee + R.randrange(99)) * (g < 1)
    os_ = b'' if g else a['ow']
    sm = (sm + a['v'] + b['v'] - b['vo'] - w - vb * (g < 1)) % 2**64
    pe = 1 << pl[g] if g < t else 0
    ac |= pe
    cn >>= pe > 0
    D = h(14, h(14, h(15, h(15, os_, le(w) + le(cap) + le(lm)), idw, 1), a['c'], 1), b['c'], 2)
    th = rb(32) + le(sm) + le(ac | cn << 16)
    G.append(dict(nu=le(w) + le(cap) + le(lm), os=os_, D=D, th=th, pe=pe, B=h(13, th, h(14, D, kd, 3), N | g << 12)))
assert sm == 0
A = [name(x['B']) for x in G]
al = [h(31, hl(31, J(A), sb(4, C)), w=sb(4, 1 << 39 | g))[:32] for g in range(C)]
cm = [h(7, o['ow'], al[i // 2] + le(i % 2, 1) + pid, o['vo'])[:62] for i, o in enumerate(I)]
pt = [rb(R.randrange(300)) for i in range(N)]
fm = lambda d, k, n: hl(31, d, sb(0, k << 38 | n), 32)
ex, br = l + 50, b'a toy branch, 32 bytes of a name'
la = [fm(x, 0, len(x)) for x in pt]
d = z(pid, 32) + br + le(N | RR << 16, 4) + le(vb % 2**64) + fm(le(ex) + tp, 1, len(tp)) + J(A) + J(cm[1:N]) + J(la)
m = hl(16, d, len(d), 32)
core = (
    struct.pack('<3I32sqQH', N | RR << 16, l, ex, br, vb, fee, len(tp))
    + tp
    + J(A)
    + J(cm[1:N])
    + J(le(len(x), 4) + y for x, y in zip(pt, la))
    + cm[0]
    + J(name(o['y'][d]) for d in range(p + 1) for o in I[:N])
)
zid = b''
nr = Gr('nr', z(pid, 32))
for f in range(e):
    r = F[f][0]
    nr = Gr('nr', le(f, 4) + nr + Gr('rec', r[-136:] + r[80 : 80 + 64 * num(r[72:80])]))
W = lambda x, d: open(out + x, 'wb').write(d)
ty = rb(32)
for g, x in enumerate(G):
    q = I[2 * g : 2 * g + 2]
    y = G[g - 1]
    k, nu, ke = rb(32), rb(32), rb(32)
    vk = z(Fk(S[g][0], 3)[:47], 48) if g < RR else bytes(48)
    f0 = g < 1
    rx = y['th'] + y['D']
    st = (
        struct.pack('<6I3Q', 2, K, e, p, l, N | g << 12, fee * f0, max(vb, 0) * f0, max(-vb, 0) * f0)
        + z(pid, 32)
        + m
        + A[g]
        + idw
        + al[g]
        + A[g - 1]
        + ty
        + Gr('nx', core + rt + zid)
        + nr
        + J(name(o['y'][d]) if d <= p else bytes(32) for d in (0, 1) for o in q)
        + z(cm[2 * g])
        + z(cm[2 * g + 1])
        + rt
        + z(zid, 32)
        + z(le(RR))
    )
    w = (
        vk
        + S[g][1]
        + k
        + nu
        + x['th'][:32]
        + x['nu']
        + J(o['ow'] for o in q)
        + J(le(o['vo']) for o in q)
        + ke
        + x['th'][32:40]
        + rp
        + hv
        + (pp(pl[g]) if g < t else rb(256))
        + le(x['pe'])
        + le(2**t // 2 - 1)
        + rx
    )
    L0 = max(e - K, 0)
    far = int(min(o['b'] for o in q) < L0)
    sw_ = int(q[1]['b'] < q[0]['b']) if far else seed & 1
    far ^= ev('BAD') == 1
    sw_ ^= ev('BAD') == 2

    def rdc(c, i):
        o = q[c ^ sw_ ^ (c & far)]
        lap = int(i < L0 and not c & far)
        f = i + K * lap
        g_ = f ^ K * (ev('BAD') == 3 and i == c == 0)
        lv_ = int(f >= o['b'])
        r = (F[g_] if lv_ else E)[1](num(name(h(10, o['z'] + pid, o['c'], f))), lv_)
        return r[:12] + le(2 * num(r[12:16]) + g_ // K if lv_ and g_ < e else 0, 4) + r[16:]

    for c, o in enumerate(q):
        w += (
            struct.pack('<4I2Q', o['re'], o['j'], o['b'], far if c else sw_, o['v'], o['pos'])
            + o['bl']
            + o['nk']
            + o['rcm']
            + o['s']
            + o['a0']
            + bytes(32)
            + (pa(o['pos']) if o['re'] else bytes(2560))
            + J(rdc(c, i) for i in range(K))
        )
    if g == ev('G'):
        W('.stm', st + J(joint(i) for i in range(K)))
        W('.wit', w)
