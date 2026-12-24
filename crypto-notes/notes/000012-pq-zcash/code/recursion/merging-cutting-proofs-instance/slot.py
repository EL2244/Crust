# One slot at full size: Keccak-p[1600,12], tower field K=2^128, 196 gates, equations E0-E10 and phi, written only with
# gates and fixed U.
# Check calls no oracle, so the record's coefficients are drawn at random and a passing body is solved for.
import random, hashlib, sys
from math import ceil

R = random.Random(7)


# ---- tower field
def tm(a, b, l):
    if l == 0:
        return a & b
    h = 1 << (l - 1)
    m = (1 << h) - 1
    a0, a1, b0, b1 = a & m, a >> h, b & m, b >> h
    z0 = tm(a0, b0, l - 1)
    z2 = tm(a1, b1, l - 1)
    z1 = tm(a0 ^ a1, b0 ^ b1, l - 1) ^ z0 ^ z2
    g = (1 << (h >> 1)) if l > 1 else 1
    return (z0 ^ z2) | ((z1 ^ tm(z2, g, l - 1)) << h)


def mkB():
    t8 = [[tm(a, b, 3) for b in range(256)] for a in range(256)]

    def m16(a, b):
        a0, a1, b0, b1 = a & 255, a >> 8, b & 255, b >> 8
        z0 = t8[a0][b0]
        z2 = t8[a1][b1]
        z1 = t8[a0 ^ a1][b0 ^ b1] ^ z0 ^ z2
        return (z0 ^ z2) | ((z1 ^ t8[z2][16]) << 8)

    for g in range(258, 600):
        E = [1]
        x = g
        while x != 1:
            E.append(x)
            x = m16(x, g)
        if len(E) == 65535:
            break
    L = [0] * 65536
    for i, x in enumerate(E):
        L[x] = i
    return E + E, L


EX, LG = mkB()


def mB(a, b):
    return EX[LG[a] + LG[b]] if a and b else 0


def gx(a, l):  # times generator of level l (l=4: X_3 = 1<<8)
    if l == 4:
        return mB(a, 256)
    h = 1 << (l - 1)
    a0, a1 = a & ((1 << h) - 1), a >> h
    return a1 | ((a0 ^ gx(a1, l - 1)) << h)


def mt(a, b, l):
    if l == 4:
        return EX[LG[a] + LG[b]] if a and b else 0
    h = 1 << (l - 1)
    m = (1 << h) - 1
    a0, a1, b0, b1 = a & m, a >> h, b & m, b >> h
    z0 = mt(a0, b0, l - 1)
    z2 = mt(a1, b1, l - 1)
    z1 = mt(a0 ^ a1, b0 ^ b1, l - 1) ^ z0 ^ z2
    return (z0 ^ z2) | ((z1 ^ gx(z2, l - 1)) << h)


def sB(s, a):  # symbol times K element
    if not s:
        return 0
    l = LG[s]
    o = 0
    for i in range(0, 128, 16):
        x = (a >> i) & 65535
        if x:
            o |= EX[l + LG[x]] << i
    return o


def mul(a, b):
    if a < 65536:
        return sB(a, b)
    if b < 65536:
        return sB(b, a)
    return mt(a, b, 7)


def pw(a, e):
    r = 1
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


inv = lambda a: pw(a, 2**128 - 2)
rk = lambda: R.getrandbits(128)
assert all(mul(1 << (16 * i), 1 << j) == 1 << (16 * i + j) for i in range(8) for j in range(16))
assert all(mul(R.getrandbits(64), R.getrandbits(64)) < 2**64 for _ in range(50))
x = rk()
assert mul(x, inv(x)) == 1 and pw(x, 2**128) == x


def trB(s):
    t = 0
    for _ in range(16):
        t ^= s
        s = mB(s, s)
    return t


# ---- Keccak on lanes
M = 2**64 - 1
rot = lambda v, n: ((v << (n % 64)) | (v >> (64 - n % 64))) & M if n % 64 else v
RC = []
s = 1
for i in range(24):
    c = 0
    for j in range(7):
        if s & 1:
            c |= 1 << ((1 << j) - 1)
        s = ((s << 1) ^ ((s >> 7) * 0x71)) & 255
    RC.append(c)
OFF = [0] * 25
x, y = 1, 0
for t in range(24):
    OFF[x + 5 * y] = ((t + 1) * (t + 2) // 2) % 64
    x, y = y, (2 * x + 3 * y) % 5


class Bits:
    X = staticmethod(lambda a, b: a ^ b)
    rot = staticmethod(rot)
    A = staticmethod(lambda a, b: (a ^ M) & b)


class Wide:  # a lane is a list of 64 K elements
    X = staticmethod(lambda a, b: [p ^ q for p, q in zip(a, b)])
    rot = staticmethod(lambda v, n: v[-(n % 64) :] + v[: -(n % 64)] if n % 64 else v)
    A = staticmethod(lambda a, b: [mul(p ^ 1, q) for p, q in zip(a, b)])


def par(a, O):
    return [O.X(O.X(O.X(a[x], a[x + 5]), O.X(a[x + 10], a[x + 15])), a[x + 20]) for x in range(5)]


def Lin(a, O):
    C = par(a, O)
    D = [O.X(C[(x - 1) % 5], O.rot(C[(x + 1) % 5], 1)) for x in range(5)]
    b = [None] * 25
    for x in range(5):
        for y in range(5):
            b[y + 5 * ((2 * x + 3 * y) % 5)] = O.rot(O.X(a[x + 5 * y], D[x]), OFF[x + 5 * y])
    return b


def Linv(b, O):
    a = [O.rot(b[(i // 5) + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5)], 64 - OFF[i]) for i in range(25)]
    C0 = C = par(a, O)
    for e in (1, 2, 4, 8, 16, 32, 128):
        C = [O.X(C[x], O.X(C[(x - e) % 5], O.rot(C[(x + e) % 5], e))) for x in range(5)]
    return [O.X(a[i], O.X(C0[i % 5], C[i % 5])) for i in range(25)]


nx = lambda i, d: i - i % 5 + (i % 5 + d) % 5
chi = lambda a, O: [O.X(a[i], O.A(a[nx(i, 1)], a[nx(i, 2)])) for i in range(25)]
chinv = lambda b, O: [O.X(b[i], O.A(b[nx(i, 1)], O.X(b[nx(i, 2)], O.A(b[nx(i, 3)], b[nx(i, 4)])))) for i in range(25)]
ln = lambda v: [(v >> (64 * i)) & M for i in range(25)]
un = lambda a: sum(v << (64 * i) for i, v in enumerate(a))


def perm(v, n=12):
    a = ln(v)
    for i in range(24 - n, 24):
        a = chi(Lin(a, Bits), Bits)
        a[0] ^= RC[i]
    return un(a)


def sponge(m, D, n=12, out=64):
    m = bytearray(m) + bytes([D])
    m += bytes(-len(m) % 136)
    m[-1] ^= 0x80
    s = 0
    for i in range(0, len(m), 136):
        s = perm(s ^ int.from_bytes(m[i : i + 136], 'little'), n)
    return s.to_bytes(200, 'little')[:out]


assert sponge(b'abc' * 99, 6, 24, 32) == hashlib.sha3_256(b'abc' * 99).digest()
h = lambda m: sponge(m, 0x1F)  # TurboSHAKE256, 64 bytes


def rows_of(inp, sel=0):
    a = ln(inp)
    out = []
    for i in range(12):
        a = chi(Lin(a, Bits), Bits)
        if i % 3 == 0:
            out.append(un(a) | (1 << (1600 + i // 3)))
        a[0] ^= RC[12 + i]
    out[0] |= sel << 1620
    return out


GC = {}


def gates(r):  # the 196 gates on a bit row
    if r in GC:
        return GC[r]
    a = ln(r)
    bk = un(Linv(chinv(a, Bits), Bits))
    for t in range(3):
        if t:
            a = chi(Lin(a, Bits), Bits)
        for j in range(4):
            if r >> (1600 + j) & 1:
                a[0] ^= RC[12 + 3 * j + t]
    fw = un(a)
    sp = lambda v: [(v >> 16 * i) & 65535 for i in range(68)] + [
        (v >> (1088 + 128 * i)) & (2**128 - 1) for i in range(4)
    ]
    g = (
        [1]
        + sp(bk)
        + sp(fw)
        + [(r >> i) & (r >> 64 + i) & 1 for i in range(46)]
        + [(r >> 1620 & 1) * (((bk >> 128 * i) ^ (bk >> 512 + 128 * i)) & (2**128 - 1)) for i in range(4)]
        + [0]
    )
    GC[r] = g
    return g


def gatesK(v):  # the same polynomials on K^1621
    a = [v[64 * i : 64 * i + 64] for i in range(25)]
    bk = sum(Linv(chinv(a, Wide), Wide), [])
    for t in range(3):
        if t:
            a = chi(Lin(a, Wide), Wide)
        a = list(a)
        a[0] = list(a[0])
        for j in range(4):
            for z in range(64):
                if RC[12 + 3 * j + t] >> z & 1:
                    a[0][z] ^= v[1600 + j]
    fw = sum(a, [])

    def pk(l):
        o = 0
        for j, e in enumerate(l):
            o ^= mul(1 << j, e)
        return o

    sp = lambda u: [pk(u[16 * i : 16 * i + 16]) for i in range(68)] + [
        pk(u[1088 + 128 * i : 1216 + 128 * i]) for i in range(4)
    ]
    return (
        [1]
        + sp(bk)
        + sp(fw)
        + [mul(v[i], v[64 + i]) for i in range(46)]
        + [
            mul(v[1620], pk([p ^ q for p, q in zip(bk[128 * i : 128 * i + 128], bk[512 + 128 * i : 640 + 128 * i])]))
            for i in range(4)
        ]
        + [0]
    )


def dot(a, b):
    o = 0
    for p, q in zip(a, b):
        o ^= mul(p, q)
    return o


tag = lambda t: bytes([t, 0, 0, 0, 0, 0])


def enc(m, t, al):  # blocks of a string; al: 128 bytes a call
    if al:
        n = ceil(len(m) / 128)
        m = m + bytes(128 * n - len(m))
        b = b''.join(m[128 * i : 128 * i + 128] + bytes(8) for i in range(n))[:-8]
    else:
        n = ceil((len(m) + 8) / 136)
        b = m + bytes(136 * n - 8 - len(m))
    return b + tag(t)  # h appends 1f 80


def dec(b, ln_, al):
    return (b''.join(b[i : i + 128] for i in range(0, len(b), 136)) if al else b)[:ln_]


LEN = [2624, 14048, 12160, 16192, 64384, 3504]
AL = [1, 0, 0, 0, 0, 1]
K_ = lambda b, w=16: [int.from_bytes(b[i : i + w], 'little') for i in range(0, len(b), w)]
B_ = lambda l, w=16: b''.join(x.to_bytes(w, 'little') for x in l)
ho = lambda s, t: h(s + tag(t))[:62] + b'\x01\x00'
# ---- record (random coefficients) and a passing body
rec = dict(
    pos=[640 * i + R.randrange(640) for i in range(32)],
    xi=[rk() for _ in range(6)],
    th=rk(),
    psi=[[R.getrandbits(64) for _ in range(800)] for _ in range(32)],
    psh=[[R.getrandbits(16) for _ in range(800)] for _ in range(32)],
    U=[[rk() for _ in range(1621)] for _ in range(2)],
    U0=[[rk() for _ in range(4)] for _ in range(2)],
    a=[rk() for _ in range(64)],
)


def psum(n, d):  # power sums over the points 0..n-1 (in B)
    o = [0] * d
    for z in range(n):
        p = 1
        for i in range(d):
            o[i] ^= p
            p = mB(p, z)
    return o


S1 = psum(64, 316)
S2 = psum(102, 506)
SA = [0] * 64
for z in range(64):
    p = 1
    for i in range(64):
        SA[i] ^= sB(p, rec['a'][z])
        p = mB(p, z)


def pows(x, n):
    o = [1]
    for _ in range(n - 1):
        o.append(mul(o[-1], x))
    return o


xi = rec['xi']
P1w = pows(xi[1], 316)
P2w = pows(xi[2], 506)
P4w = pows(xi[4], 391)
TH = pows(rec['th'], 1752)
THr = [TH] + [pows(pw(rec['th'], 2 ** (128 - j)), 1752) for j in range(1, 16)]
ZP = [pows(p, 1756) for p in rec['pos']]


def iop(ms, cols):
    y = K_(ms[0][2560:])
    g = K_(ms[1], 8)
    m3 = K_(ms[2])
    m4 = K_(ms[3])
    m5 = K_(ms[4])
    gp = K_(ms[5], 2)
    e = {}
    for p in range(32):
        f = K_(cols[p], 2)
        e['6', p] = (dot(ZP[p], g) ^ dot(f, rec['psi'][p])) | ((dot(ZP[p], gp) ^ dot(f, rec['psh'][p])) << 64)
    rhs = 0
    for c in range(2):
        P1, Pp, P2 = m3[380 * c : 380 * c + 316], m3[380 * c + 316 : 380 * c + 380], m4[506 * c : 506 * c + 506]
        J, v = m5[2012 * c : 2012 * c + 391], m5[2012 * c + 391 : 2012 * c + 2012]
        e['1a', c] = dot(S1, P1) ^ dot(rec['U0'][c], y)
        e['1b', c] = dot(SA, Pp) ^ rec['om'][c]
        e['2', c] = dot(S2, P2) ^ dot(P1w, P1) ^ mul(xi[3], dot(P1w, Pp))
        e['3', c] = J[195] ^ dot(rec['U'][c], v) ^ dot(P2w, P2)
        e['J', c] = dot(P4w, J)
        e['v', c] = v
        rhs ^= mul(xi[5] if c else 1, dot(TH, v))
    e['rhs'] = rhs
    e['gp'] = gp
    return e


def Check(ms, cols, sib):
    tau = b''
    for i in range(6):
        tau += enc(ms[i], 10 + i, AL[i])
        if h(tau)[:62] != rec['d'][i]:
            return 'digest%d' % (i + 1)
        tau += b'\x1f\x80'
    for p in range(32):
        o = h(enc(cols[p], 1, 0))
        q = rec['pos'][p]
        for s in range(9):
            o = h((sib[p][s] + o if q >> s & 1 else o + sib[p][s]) + tag(2))
        if o != ms[0][64 * (q >> 9) : 64 * (q >> 9) + 64]:
            return 'path'
    e = iop(ms, cols)
    for k, v in e.items():
        if k[0] in ('6', '1a', '1b', '2', '3') and v:
            return 'iop' + k[0]
    for c in range(2):
        if e['J', c] != mul(rec['nv'][c], dot(P4w, gatesK(e['v', c]))):
            return 'iop4'
    if dot([trB(s) for s in e['gp']], TH) != e['rhs']:
        return 'iop5'
    return None


def Phi(ss, bits, port, y):
    sel = lambda j: ss[j][64 * bits[j] : 64 * bits[j] + 64]
    return (
        all(sel(j + 1) == ho(ss[j], 3) for j in range(13))
        and ss[14][64:] == ho(ss[13], 3)
        and ss[15][64:] == ho(ss[14], 4)
        and ss[15][:64] == sel(0) == port
        and port[62:] == b'\x01\x00'
        and sel(15) == y
    )


rb = lambda n: bytes(R.getrandbits(8) for _ in range(n))


def digests(ms):
    tau = b''
    d = []
    for i in range(6):
        tau += enc(ms[i], 10 + i, AL[i])
        d.append(h(tau)[:62])
        tau += b'\x1f\x80'
    return d


def make():
    assert len({p >> 9 for p in rec['pos']}) == 32  # distinct subroots
    g = [R.getrandbits(64) for _ in range(1756)]
    gp = [R.getrandbits(16) for _ in range(1752)]
    cols = []
    for p in range(32):
        f = [R.getrandbits(16) for _ in range(800)]
        for i in range(4):
            rec['psi'][p][i] = 1 << 16 * i
            rec['psh'][p][i] = 0
            f[i] = 0
        rec['psi'][p][4] = 0
        rec['psh'][p][4] = 1
        f[4] = 0
        r1 = dot(ZP[p], g) ^ dot(f, rec['psi'][p])
        f[4] = dot(ZP[p], gp) ^ dot(f, rec['psh'][p])
        for i in range(4):
            f[i] = r1 >> 16 * i & 65535
        cols.append(B_(f, 2))
    sib = [[rb(64) for _ in range(9)] for _ in range(32)]
    sub = [rb(64) for _ in range(40)]
    for p in range(32):
        o = h(enc(cols[p], 1, 0))
        q = rec['pos'][p]
        for s in range(9):
            o = h((sib[p][s] + o if q >> s & 1 else o + sib[p][s]) + tag(2))
        sub[q >> 9] = o
    port = rb(62) + b'\x01\x00'
    y = K_(port)
    m3 = []
    m4 = []
    m5 = []
    rec['om'] = []
    rec['nv'] = []
    vs = [[rk() for _ in range(1621)] for _ in range(2)]
    vs[0][0] ^= dot([trB(s) for s in gp], TH) ^ dot(TH, vs[0]) ^ mul(xi[5], dot(TH, vs[1]))
    for c in range(2):
        P1 = [rk() for _ in range(316)]
        i = next(i for i in range(316) if S1[i])
        P1[i] ^= mul(dot(S1, P1) ^ dot(rec['U0'][c], y), inv(S1[i]))
        Pp = [rk() for _ in range(64)]
        rec['om'].append(dot(SA, Pp))
        P2 = [rk() for _ in range(506)]
        i = next(i for i in range(506) if S2[i])
        P2[i] ^= mul(dot(S2, P2) ^ dot(P1w, P1) ^ mul(xi[3], dot(P1w, Pp)), inv(S2[i]))
        J = [rk() for _ in range(391)]
        J[195] = dot(rec['U'][c], vs[c]) ^ dot(P2w, P2)
        rec['nv'].append(mul(dot(P4w, J), inv(dot(P4w, gatesK(vs[c])))))
        m3 += P1 + Pp
        m4 += P2
        m5 += J + vs[c]
    ms = [b''.join(sub) + port, B_(g, 8), B_(m3), B_(m4), B_(m5), B_(gp, 2)]
    assert [len(m) for m in ms] == LEN
    rec['d'] = digests(ms)
    return ms, cols, sib, port


def local(port, move):
    bits = [R.getrandbits(1) for _ in range(14)] + [0, move]
    ss = []
    o = port
    for j in range(14):
        s = rb(64)
        ss.append(s + o if bits[j] else o + s)
        o = ho(ss[-1], 3)
    ss.append(rb(64) + o)
    ss.append(port + ho(ss[-1], 4))
    return ss, bits, ss[15][64 * move : 64 * move + 64]


def lay(ms, cols, sib, ss, bits, raw=None):
    strs = []
    for p in range(32):
        b = enc(cols[p], 1, 0)
        strs.append((b, 0))
        o = h(b)
        q = rec['pos'][p]
        for s in range(9):
            b = (sib[p][s] + o if q >> s & 1 else o + sib[p][s]) + tag(2)
            strs.append((b, 0))
            o = h(b)
    strs.append((b'\x1f\x80'.join(enc(ms[i], 10 + i, AL[i]) for i in range(6)), 0))
    for j in range(16):
        strs.append((ss[j] + tag(3 if j < 14 else 4 if j == 14 else 5), bits[j]))
    strs += [(bytes(134), 0)] * 11
    if raw:
        strs = raw(strs)
    calls = []
    for b, sel in strs:
        b += b'\x1f\x80'
        s = 0
        for i in range(0, len(b), 136):
            s ^= int.from_bytes(b[i : i + 136], 'little')
            calls.append(rows_of(s, sel))
            s = perm(s)
    m5 = K_(ms[4])
    gp = K_(ms[5], 2)
    W = [m5[2012 * c + 391 : 2012 * c + 2012] for c in range(2)]
    W[0][1604:1620] = [dot(gp, THr[j]) for j in range(16)]
    W[1][1604:1620] = [0] * 16
    return calls, W


FIRST = set()
n = 0
for p in range(32):
    FIRST.add(n)
    n += 12
    for s in range(9):
        FIRST.add(n)
        n += 1
M0 = n
FIRST.add(n)
NC = [21, 104, 90, 120, 474, 28]
n += sum(NC)
assert n == 1509
F0 = n
for j in range(27):
    FIRST.add(n + j)


def eqs(calls, W, y, skip=()):
    bad = set()
    In = [gates(c[0])[1:73] for c in calls]
    Out = [gates(c[3])[73:145] for c in calls]
    blk = []
    for n, c in enumerate(calls):
        for i in range(4):
            if (c[i] >> 1600) & 15 != 1 << i:
                bad.add('E0')
        for i in range(3):
            if gates(c[i])[73:145] != gates(c[i + 1])[1:73]:
                bad.add('E1')
        pr = [0] * 72 if n in FIRST else Out[n - 1]
        if In[n][68:] != pr[68:]:
            bad.add('E2')
        blk.append(B_([p ^ q for p, q in zip(In[n][:68], pr[:68])], 2))
    out = lambda n: B_(Out[n][:32], 2)
    ms = []
    n = M0
    for i in range(6):
        b = b''.join(blk[n : n + NC[i]])
        n += NC[i]
        ms.append(dec(b, LEN[i], AL[i]))
        if b != enc(ms[i], 10 + i, AL[i]) + b'\x1f\x80':
            bad.add('E3')
        if out(n - 1)[:62] != rec['d'][i]:
            bad.add('E5')
    cols = []
    sib = []
    for p in range(32):
        n = 21 * p
        b = b''.join(blk[n : n + 12])
        cols.append(b[:1600])
        q = rec['pos'][p]
        sib.append([])
        if b != enc(b[:1600], 1, 0) + b'\x1f\x80':
            bad.add('E3')
        for s in range(9):
            b = blk[n + 12 + s]
            t = q >> s & 1
            sib[p].append(b[64 * (1 - t) : 64 * (1 - t) + 64])
            if b[128:] != tag(2) + b'\x1f\x80':
                bad.add('E3')
            if b[64 * t : 64 * t + 64] != out(n + 11 + s):
                bad.add('E4')
        if out(n + 20) != ms[0][64 * (q >> 9) : 64 * (q >> 9) + 64]:
            bad.add('E4')
    e = iop(ms, cols)
    for k, v in e.items():
        if k[0] in ('6', '1a', '1b', '2', '3') and v:
            bad.add('E6' if k[0] == '6' else 'E7')
    for c in range(2):
        for I in range(1621):
            w = e['v', c][I] if not 1604 <= I < 1620 else (0 if c else dot(e['gp'], THr[I - 1604]))
            if W[c][I] != w and (c, I) not in skip:
                bad.add('E8')
        if e['J', c] != mul(rec['nv'][c], dot(P4w, gatesK(W[c]))):
            bad.add('E9')
    t = 0
    for j in range(16):
        for b in range(128):
            if W[0][1604 + j] >> b & 1:
                t ^= FR[j][b]
    if t != e['rhs']:
        bad.add('E10')
    sel = lambda j: [a ^ b for a, b in zip(K_(blk[F0 + j][:64]), gates(calls[F0 + j][0])[191:195])]
    hh = lambda j: K_(out(F0 + j)[:62] + b'\x01\x00')
    for j in range(16):
        if blk[F0 + j][128:] != tag(3 if j < 14 else 4 if j == 14 else 5) + b'\x1f\x80':
            bad.add('E3')
    L16 = K_(blk[F0 + 15][:64])
    if not (
        all(sel(j + 1) == hh(j) for j in range(13))
        and K_(blk[F0 + 14][64:128]) == hh(13)
        and K_(blk[F0 + 15][64:128]) == hh(14)
        and L16 == sel(0) == K_(ms[0][2560:])
        and L16[3] >> 112 == 1
        and sel(15) == K_(y)
    ):
        bad.add('phi')
    return sorted(bad)


FR = [[1 << b for b in range(128)]]
for j in range(15):
    FR.append([mul(x, x) for x in FR[-1]])


def valid(calls, y):  # read the word only: row 0 state bits and selector
    ins = [un(Linv(chinv(ln(c[0]), Bits), Bits)) for c in calls]
    blk = [
        ((ins[n] ^ (0 if n in FIRST else perm(ins[n - 1]))) & (2**1088 - 1)).to_bytes(136, 'little')
        for n in range(1536)
    ]
    ms = []
    n = M0
    for i in range(6):
        ms.append(dec(b''.join(blk[n : n + NC[i]]), LEN[i], AL[i]))
        n += NC[i]
    cols = [b''.join(blk[21 * p : 21 * p + 12])[:1600] for p in range(32)]
    sib = [[blk[21 * p + 12 + s][64 * (1 - (rec['pos'][p] >> s & 1)) :][:64] for s in range(9)] for p in range(32)]
    return Check(ms, cols, sib), Phi(
        [blk[F0 + j][:128] for j in range(16)], [calls[F0 + j][0] >> 1620 & 1 for j in range(16)], ms[0][2560:], y
    )
