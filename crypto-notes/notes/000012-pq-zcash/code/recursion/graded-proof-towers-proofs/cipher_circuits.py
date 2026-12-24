# in-place reversible circuits in the gate set (any gate on 1-2 wires, Toffoli, Fredkin); bit-sliced run on 64 inputs;
# gate counts
import random, hashlib, struct

ONE = (1 << 64) - 1


class C:
    def __init__(s):
        s.g = []

    # t ^= c, then optional NOTs on either wire: one two-wire gate
    def cx(s, c, t, nc=0, nt=0):
        s.g.append(('c', c, t, nc, nt))

    def xx(s, a, b):
        s.g.append(('x', a, b))

    def tof(s, a, b, t):
        s.g.append(('t', a, b, t))

    def fr(s, c, a, b):
        s.g.append(('f', c, a, b))


def run(g, w, inv=0):
    for o in (reversed(g) if inv else g):
        if o[0] == 'c':
            if inv:
                w[o[1]] ^= ONE * o[3]
                w[o[2]] ^= ONE * o[4]
                w[o[2]] ^= w[o[1]]
            else:
                w[o[2]] ^= w[o[1]]
                w[o[1]] ^= ONE * o[3]
                w[o[2]] ^= ONE * o[4]
        elif o[0] == 'x':
            w[o[1]] ^= ONE
            w[o[2]] ^= ONE
        elif o[0] == 't':
            w[o[3]] ^= w[o[1]] & w[o[2]]
        else:
            d = (w[o[2]] ^ w[o[3]]) & w[o[1]]
            w[o[2]] ^= d
            w[o[3]] ^= d


def add(c, a, b, z):  # b += a mod 2^n, z = zero wire; 4n-3 gates
    n = len(a)
    c.tof(a[0], b[0], z)
    car = z
    for i in range(1, n - 1):
        c.cx(a[i], b[i])
        c.fr(b[i], a[i], car)
        car = a[i]
    c.cx(a[n - 1], b[n - 1])
    c.cx(car, b[n - 1])
    for i in range(n - 2, 0, -1):
        car = a[i - 1] if i > 1 else z
        c.fr(b[i], a[i], car)
        c.cx(car, b[i])
    c.tof(a[0], b[0], z)
    c.cx(a[0], b[0])


def blake(n, rot, sched):
    c = C()
    v = [list(range(n * i, n * i + n)) for i in range(16)]
    m = [list(range(n * (16 + i), n * (17 + i))) for i in range(16)]
    z = 32 * n
    for s in sched:
        for j, (a, b, cc, d) in enumerate(
            (
                (0, 4, 8, 12),
                (1, 5, 9, 13),
                (2, 6, 10, 14),
                (3, 7, 11, 15),
                (0, 5, 10, 15),
                (1, 6, 11, 12),
                (2, 7, 8, 13),
                (3, 4, 9, 14),
            )
        ):
            for h in (0, 1):
                add(c, v[b], v[a], z)
                add(c, m[s[2 * j + h]], v[a], z)
                for i in range(n):
                    c.cx(v[a][i], v[d][i])
                r = rot[2 * h]
                v[d] = v[d][r:] + v[d][:r]
                add(c, v[d], v[cc], z)
                for i in range(n):
                    c.cx(v[cc][i], v[b][i])
                r = rot[2 * h + 1]
                v[b] = v[b][r:] + v[b][:r]
    return c.g, v


def load(words, n, k):  # words[lane][i] -> wires
    w = [0] * k
    for l, ws in enumerate(words):
        for i, x in enumerate(ws):
            for b in range(n):
                w[n * i + b] |= (x >> b & 1) << l
    return w


get = lambda w, idx, l: sum((w[i] >> l & 1) << b for b, i in enumerate(idx))
S2 = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]
IV = [
    0x6A09E667F3BCC908,
    0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B,
    0xA54FF53A5F1D36F1,
    0x510E527FADE682D1,
    0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B,
    0x5BE0CD19137E2179,
]
random.seed(5)
g, v = blake(64, (32, 24, 16, 63), S2 + S2[:2])
h = IV[:]
h[0] ^= 0x01010040
ms = [random.randbytes(128) for _ in range(64)]
st = h + IV[:4] + [IV[4] ^ 128, IV[5], IV[6] ^ ONE, IV[7]]
w = load([st + list(struct.unpack('<16Q', x)) for x in ms], 64, 2049)
w0 = w[:]
run(g, w)
ok = all(
    struct.pack('<8Q', *[h[i] ^ get(w, v[i], l) ^ get(w, v[i + 8], l) for i in range(8)])
    == hashlib.blake2b(ms[l]).digest()
    for l in range(64)
)
cl = w[1024:] == w0[1024:]
run(g, w, 1)
print(
    'BLAKE2b',
    len(g),
    'gates =',
    round(len(g) / 2**17.65, 3),
    'g0; output correct',
    ok,
    '| message and ancilla restored',
    cl,
    '| inverse correct',
    w == w0,
)
p = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
s = [list(range(16))]
for _ in range(6):
    s.append([s[-1][i] for i in p])
g, v = blake(32, (16, 12, 8, 7), s)
I3 = [x >> 32 for x in IV]
w = load([I3 + I3[:4] + [0, 0, 0, 11] + [0] * 16] * 64, 32, 1025)
w0 = w[:]
run(g, w)
print(
    'BLAKE3',
    len(g),
    'gates =',
    round(len(g) / 2**15.85, 3),
    'g0; output correct',
    struct.pack('<8I', *[get(w, v[i], 0) ^ get(w, v[i + 8], 0) for i in range(8)]).hex()[:16] == 'af1349b9f5f9a1a6',
    '| message and ancilla restored',
    w[512:] == w0[512:],
)
# Keccak-f
RC = []
R = 1
for r in range(24):
    x = 0
    for j in range(7):
        if R & 1:
            x |= 1 << (1 << j) - 1
        R = (R << 1 ^ (R >> 7) * 0x71) & 255
    RC.append(x)
mul = lambda a, b: __import__('functools').reduce(
    lambda u, i: u ^ (((a << i) | (a >> 5 - i)) & 31 if b >> i & 1 else 0), range(5), 0
)


def lin5(c, T, poly):  # T <- poly*T in place by elimination; returns wires
    M = [[poly >> ((i - j) % 5) & 1 for j in range(5)] for i in range(5)]
    ops = []
    piv = []
    used = set()
    for col in range(5):
        r = next(i for i in range(5) if M[i][col] and i not in used)
        used.add(r)
        piv.append(r)
        for i in range(5):
            if i != r and M[i][col]:
                M[i] = [x ^ y for x, y in zip(M[i], M[r])]
                ops.append((r, i))
    U = [None] * 5
    for col, r in enumerate(piv):
        U[r] = T[col]
    for r, i in reversed(ops):
        c.cx(U[r], U[i])
    return U


c = C()
A = [[[64 * (5 * y + x) + z for z in range(64)] for y in range(5)] for x in range(5)]


def flush_first(gl, want):  # fold NOTs into the last two-wire gate that touches each wire
    for k in range(len(gl) - 1, -1, -1):
        if not want:
            break
        o = gl[k]
        if o[0] == 'c':
            o = list(o)
            if o[1] in want:
                o[3] ^= want.pop(o[1])
            if o[2] in want:
                o[4] ^= want.pop(o[2])
            gl[k] = tuple(o)


pend = {}  # NOTs owed before theta: pushed through the linear layer as constants
for rd in range(24):
    par = [[0] * 64 for _ in range(5)]
    for x in range(5):
        for y in range(5):
            for z in range(64):
                par[x][z] ^= pend.get(A[x][y][z], 0)
    k = {
        (x, y, z): pend.get(A[x][y][z], 0) ^ par[(x - 1) % 5][z] ^ par[(x + 1) % 5][(z - 1) % 64]
        for x in range(5)
        for y in range(5)
        for z in range(64)
    }
    for x in range(5):
        for z in range(64):
            a = [A[x][y][z] for y in range(5)]
            for u, t in ((1, 0), (3, 2), (0, 4), (2, 4), (4, 1), (4, 3)):
                c.cx(a[u], a[t])
    # new C[x][z] = C[x][z]+C[x-1][z]+C[x+1][z-1], kept on the wire of C[x+1][z-1]
    P = [[A[x][4][z] for x in range(5)] for z in range(64)]
    Mp = 0b00110  # u[x] = C_{z-1}[x] + C_z[x-1] + C_z[x-2]
    for z in range(1, 64):
        for x in range(5):
            c.cx(P[z][(x - 1) % 5], P[z - 1][x])
            c.cx(P[z][(x - 2) % 5], P[z - 1][x])
    q = 1
    pw = []
    for j in range(64):
        q = mul(q, Mp)
        pw.append(q)
    P[63] = lin5(c, P[63], 1 ^ pw[63])
    for j in range(63):
        for x in range(5):
            for i in range(5):
                if pw[j] >> i & 1:
                    c.cx(P[j][(x - i) % 5], P[63][x])
    for x in range(5):
        for z in range(64):
            A[x][4][z] = P[(z - 1) % 64][(x + 1) % 5]
    for x in range(5):
        for z in range(64):
            a = [A[x][y][z] for y in range(5)]
            for u, t in ((4, 3), (4, 1), (2, 4), (0, 4), (3, 2), (1, 0)):
                c.cx(a[u], a[t])
    kk = {A[x][y][z]: k[x, y, z] for x in range(5) for y in range(5) for z in range(64)}
    B = [[None] * 5 for _ in range(5)]
    B[0][0] = A[0][0]
    x, y = 1, 0
    for t in range(24):
        r = (t + 1) * (t + 2) // 2 % 64
        B[y][(2 * x + 3 * y) % 5] = A[x][y][-r:] + A[x][y][:-r] if r else A[x][y]
        x, y = y, (2 * x + 3 * y) % 5
    A = B
    want = {}
    for x in range(5):
        for y in range(5):
            for z in range(64):
                want[A[x][y][z]] = kk[A[x][y][z]] ^ (x in (0, 1, 3))
    flush_first(c.g, want)
    pend = {}
    for y in range(5):
        for z in range(0, 64, 2):
            rows = [[A[x][y][z + e] for x in range(5)] for e in (0, 1)]
            for a in rows:
                c.tof(a[1], a[2], a[0])
                c.xx(a[1], a[2])
                c.tof(a[3], a[4], a[2])
                c.xx(a[3], a[4])
                c.tof(a[0], a[1], a[4])
                c.tof(a[2], a[3], a[1])
                c.xx(a[1], a[2])
            c.xx(rows[0][0], rows[1][0])
            for a in rows:
                c.tof(a[1], a[2], a[0])
                c.tof(a[4], a[0], a[3])
                c.tof(a[1], a[2], a[0])
                pend[a[1]] = 1
                pend[a[4]] = 1
    for z in range(64):
        if RC[rd] >> z & 1:
            pend[A[0][0][z]] = pend.get(A[0][0][z], 0) ^ 1
ms = [random.randbytes(167) for _ in range(64)]
w = load([list(struct.unpack('<25Q', x + b'\x9f' + bytes(32))) for x in ms], 64, 1600)
w0 = w[:]
run(c.g, w)
o = [x ^ ONE * pend.get(i, 0) for i, x in enumerate(w)]
ok = all(
    struct.pack('<21Q', *[get(o, A[i % 5][i // 5], l) for i in range(21)]) == hashlib.shake_128(ms[l]).digest(168)
    for l in range(64)
)
run(c.g, w, 1)
print(
    'Keccak-f',
    len(c.g),
    'gates =',
    round(len(c.g) / 2**17.22, 3),
    'g0; output correct',
    ok,
    '| inverse correct',
    w == w0,
    '(last NOTs fold into the copy)',
)
