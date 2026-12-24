# The node on GF(2^4) < GF(2^8) (16 -> 4, 128 -> 8): completeness, the closing step on fractions (exhaustive in theta,
# xi5), the bit form, decoding of leaves; Keccak rows and the running sponge at full size.
import random, itertools, hashlib

random.seed(2)
EX = [0] * 510
LG = [0] * 256
x = 1
for i in range(255):
    EX[i] = EX[i + 255] = x
    LG[x] = i
    x = (x << 1) ^ x
    if x & 256:
        x ^= 0x11B
mul = lambda a, b: EX[LG[a] + LG[b]] if a and b else 0
inv = lambda a: EX[255 - LG[a]]


def pw(a, n):
    return 1 if n == 0 else (EX[LG[a] * n % 255] if a else 0)


B = [0] + [EX[17 * i] for i in range(15)]
be = [EX[17 * i] for i in range(4)]
be8 = be + [mul(EX[1], b) for b in be]
tr = lambda a: a ^ pw(a, 2) ^ pw(a, 4) ^ pw(a, 8)
bs = [next(y for y in B if all(tr(mul(y, be[j])) == (i == j) for j in range(4))) for i in range(4)]


def X(*a):
    r = 0
    for v in a:
        r ^= v
    return r


def pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] ^= mul(u, v)
    return r


def pa(a, b):
    return [u ^ v for u, v in itertools.zip_longest(a, b, fillvalue=0)]


def pe(a, z):
    r = 0
    for c in reversed(a):
        r = mul(r, z) ^ c
    return r


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def dm(a, d):
    a = trim(a)
    d = trim(d)
    qn = [0] * max(0, len(a) - len(d) + 1)
    while len(a) >= len(d):
        c = mul(a[-1], inv(d[-1]))
        s = len(a) - len(d)
        qn[s] = c
        for i, v in enumerate(d):
            a[s + i] ^= mul(c, v)
        a = trim(a)
    return qn, a


TH = [t for t in range(256) if t not in B]
br = {}
for t in TH:
    for m in range(256):
        br[t, pe([(m >> i) & 1 for i in range(8)], t)] = [(m >> i) & 1 for i in range(8)]
k, rb, cb, nf = 3, 1, 2, 2  # row i belongs to slot i
worst = 0
cnt = 0
bound = (k + 4 * rb + cb - 2) / 240
for trial in range(24):
    D = [random.choice(B), 1] if trial % 4 else [1]
    fh = [[random.choice(B) for _ in range(k + rb)] for i in range(nf)]
    if trial % 3 == 0:
        fh[1] = pm(D, [random.choice(B) for _ in range(k)])
    if trial % 5 == 0:
        fh[0] = pa(pm(D, [random.choice(B) for _ in range(k)]), [1])
    Dt = [1]
    for j in range(4):
        Dt = pm(Dt, [pw(c, 2**j) for c in D])
    assert all(c < 2 for c in Dt)
    co, rem = dm(Dt, D)
    assert not rem
    num = [[[tr(mul(bs[j], c)) for c in pm(co, fh[i])] for j in range(4)] for i in range(nf)]
    assert all(len(trim(n)) <= k + 4 * rb for r in num for n in r)
    ga = [[random.randrange(256) for j in range(4)] for i in range(nf)]
    # Dt * vtilde
    vt = [[X(*[mul(ga[i][j], num[i][j][a]) for j in range(4)]) for a in range(len(num[i][0]))] for i in range(nf)]
    pp = lambda n: (dm(n, Dt)[0] + [0] * k)[:k]
    vs = [[X(*[mul(ga[i][j], pp(num[i][j])[a]) for j in range(4)]) for a in range(k)] for i in range(nf)]
    assert all(pp(vt[i]) == vs[i] for i in range(nf))  # pp is K-linear
    for mode in range(3):
        v = [list(a) for a in vs]
        if mode:
            v[0] = pa(v[0], pm([random.choice(TH), 1], [random.choice(TH), 1]))  # false, with roots in TH
        # the other slot cancels at xi5 = 1
        if mode == 2:
            v[1] = pa(v[1], pa(v[0], vs[0]))
        exact = all(trim(pm(Dt, v[i])) == trim(vt[i]) for i in range(nf))
        acc = 0
        for t in TH:
            for x5 in range(0, 256):
                g = [0]
                for i in range(nf):
                    ps = [X(*[mul(bs[j], br[t, mul(pw(x5, i), ga[i][j])][a]) for j in range(4)]) for a in range(8)]
                    g = pa(g, pm(ps, fh[i]))
                g, rem = dm(g, D)
                if rem or len(trim(g)) > k + 7:
                    continue
                acc += pe([tr(c) for c in g], t) == X(*[mul(pw(x5, i), pe(v[i], t)) for i in range(nf)])
        acc /= 240 * 256
        if exact:
            assert acc == 1
        elif mode:
            worst = max(worst, acc / bound)
            assert acc <= bound
        cnt += 1
print('closing: cases', cnt, 'worst accept / bound %.3f' % worst)
for _ in range(2000):
    s = [random.choice(B) for _ in range(5)]
    g = [[random.randrange(256) for j in range(4)] for _ in s]
    Y = [X(*[mul(mul(pw(g[I][j], 2 ** (8 - i)), bs[j]), s[I]) for I in range(5) for j in range(4)]) for i in range(4)]
    assert X(*[pw(Y[i], 2**i) for i in range(4)]) == X(
        *[mul(g[I][j], tr(mul(bs[j], s[I]))) for I in range(5) for j in range(4)]
    )
    b = [random.randrange(2) for _ in range(8)]
    y = X(*[mul(u, w) for u, w in zip(b, be8)])
    assert all(pw(y, 2**i) == X(*[mul(u, pw(w, 2**i)) for u, w in zip(b, be8)]) for i in range(4))
print('bit form: 2000/2000')


def kernel(A):
    A = [r[:] for r in A]
    n = len(A[0])
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        w = inv(A[r][c])
        A[r] = [mul(w, a) for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                w = A[i][c]
                A[i] = [a ^ mul(w, b) for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    K = []
    for c in range(n):
        if c not in piv:
            v = [0] * n
            v[c] = 1
            for i, p in enumerate(piv):
                v[p] = A[i][c]
            K.append(v)
    return K


ok = 0
ctl = 0
for _ in range(600):
    kk, r, e = random.randint(1, 4), random.randint(0, 3), random.randint(0, 3)
    short = _ % 2
    v = kk + 2 * r + 2 * e - short
    if v < 1:
        continue
    z = random.sample(range(256), v)
    D = [1]
    for j in range(r):
        D = pm(D, [random.choice(z + [random.randrange(256)] * 3), 1])
    fh = [random.randrange(256) for j in range(kk + r)]
    roots = [p for p in set(z) if not pe(D, p)]
    Z = [1]
    for p in roots:
        Z = pm(Z, [p, 1])
    fh = pm(Z, [random.randrange(256) for j in range(kk + r - len(roots))])
    y = [mul(pe(fh, p), inv(pe(D, p))) if pe(D, p) else random.randrange(256) for p in z]
    for i in random.sample(range(v), min(e, v)):
        y[i] = random.randrange(256)
    K = kernel(
        [
            [mul(y[i], pw(z[i], j)) for j in range(r + e + 1)] + [pw(z[i], j) for j in range(kk + r + e)]
            for i in range(v)
        ]
    )
    good = K and all(any(w[: r + e + 1]) and trim(pm(w[: r + e + 1], fh)) == trim(pm(D, w[r + e + 1 :])) for w in K)
    if short:
        ctl += not good
    else:
        assert good
        ok += 1
print('leaf decoding:', ok, 'right; one pair fewer fails', ctl, 'times')
# Keccak-p[1600], from the step mappings of FIPS 202, checked below against hashlib's SHAKE256.
M = 2**64 - 1
rot = lambda a, n: ((a << n) | (a >> (64 - n))) & M if n else a


def rc(t):  # FIPS 202, Algorithm 5
    R = [1] + [0] * 7
    for _ in range(t % 255):
        R = [0] + R
        for i in (0, 4, 5, 6):
            R[i] ^= R[8]
        R = R[:8]
    return R[0]


RC24 = [sum(rc(j + 7 * i) << (2**j - 1) for j in range(7)) for i in range(24)]
RC = RC24[12:]


def offsets():  # FIPS 202, Algorithm 2
    o = [0] * 25
    x, y = 1, 0
    for t in range(24):
        o[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return o


OFF = offsets()


def Lin(a):  # theta, rho, pi; lane (x, y) is a[x+5*y]
    C = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
    a = [rot(a[i] ^ C[(i + 4) % 5] ^ rot(C[(i + 1) % 5], 1), OFF[i]) for i in range(25)]
    return [a[(x + 3 * y) % 5 + 5 * x] for y in range(5) for x in range(5)]


chi = lambda a: [a[i] ^ (~a[i // 5 * 5 + (i + 1) % 5] & M & a[i // 5 * 5 + (i + 2) % 5]) for i in range(25)]
chin = lambda y: [
    y[i]
    ^ (
        ~y[i // 5 * 5 + (i + 1) % 5]
        & M
        & (y[i // 5 * 5 + (i + 2) % 5] ^ (~y[i // 5 * 5 + (i + 3) % 5] & M & y[i // 5 * 5 + (i + 4) % 5]))
    )
    for i in range(25)
]
ad = lambda a, c: [a[0] ^ c] + a[1:]


def perm(a, rc=RC):
    for c in rc:
        a = ad(chi(Lin(a)), c)
    return a


for _ in range(50):
    a = [[random.getrandbits(64) for i in range(25)]]
    for i in range(12):
        a.append(ad(chi(Lin(a[i])), RC[i]))
    for j in range(4):
        b = chi(Lin(a[3 * j]))
        assert chin(b) == Lin(a[3 * j])
        assert ad(chi(Lin(ad(chi(Lin(ad(b, RC[3 * j]))), RC[3 * j + 1]))), RC[3 * j + 2]) == a[3 * j + 3]


def sponge(m, dom, rc=RC):  # TurboSHAKE256 at 12 rounds; SHAKE256 at 24 rounds and domain 0x1f
    m = bytearray(m + bytes([dom]))
    m += bytes(-len(m) % 136)
    m[-1] ^= 0x80
    a = [0] * 25
    for o in range(0, len(m), 136):
        a = perm(
            [a[i] ^ (int.from_bytes(m[o + 8 * i : o + 8 * i + 8], 'little') if i < 17 else 0) for i in range(25)], rc
        )
    return b''.join(x.to_bytes(8, 'little') for x in a[:8])


assert sponge(b'abc' * 99, 0x1F, RC24) == hashlib.shake_256(b'abc' * 99).digest(64)
st = [0] * 25
msg = b''
for w in range(6):
    d = random.randbytes(136 * random.randint(0, 3) + 128)
    blk = d + bytes([13, 0, 0, 0, 0, 0, 0, 0x80])
    for o in range(0, len(blk), 136):
        st = perm(
            [st[i] ^ (int.from_bytes(blk[o + 8 * i : o + 8 * i + 8], 'little') if i < 17 else 0) for i in range(25)]
        )
    assert b''.join(x.to_bytes(8, 'little') for x in st[:8])[:62] == sponge(msg + d, 13)[:62]
    msg += blk
print('Keccak rows 50/50; running sponge = TurboSHAKE256 of the prefix 6/6')
