# The tower field F = GF(2^128), twelve-round Keccak, the four rows of a call and the 196 gates of Section 5.
import random, hashlib

R = random.Random(12)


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
        + [r >> 1620 & 1]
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
        + [v[1620]]
    )


def dot(a, b):
    o = 0
    for p, q in zip(a, b):
        o ^= mul(p, q)
    return o
