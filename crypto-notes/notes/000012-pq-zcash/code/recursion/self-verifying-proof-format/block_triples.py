# The narrow and the wide bit triples (A, B, C) of one BLAKE3 compression; a form is an int over columns 256 i + j (bit
# i of word j).
# Counts their ones, checks the constants phi, psi, and solves the rows forward on random inputs against a plain
# compression, with each control bit set in turn.
import os, random, numpy as np

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
PM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
GI = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
]
col = lambda j, i: 1 << (256 * i + j)
half = lambda n: [col(n // 2, 32 * (n % 2) + k) for k in range(32)]


def X(*a):
    r = list(a[0])
    for b in a[1:]:
        r = [p ^ q for p, q in zip(r, b)]
    return r


rot = lambda a, n: [a[(k + n) % 32] for k in range(32)]


def init():
    one = col(167, 56)
    v = (
        [half(352 + i) for i in range(8)]
        + [[one * (IV[i] >> k & 1) for k in range(32)] for i in range(4)]
        + [half(332), half(333), half(334)[:8] + [0] * 24, half(335)[:8] + [0] * 24]
    )
    return v, [half(336 + i) for i in range(16)]


def narrow():
    A, B, C = [[0] * 16384 for _ in range(3)]
    v, m = init()
    n = 0

    def put(n, a, b, c):
        for k in range(32):
            r = 256 * (32 * (n % 2) + k) + n // 2
            A[r], B[r], C[r] = a[k], b[k], c[k]

    st = lambda n: half(n if n < 312 else n - (n - 312) // 6)

    def add(n, s, y, o):
        c = X(s, y, o)
        put(n, X(s, c)[:31] + [0], X(y, c)[:31] + [0], [c[i] ^ c[i + 1] for i in range(31)] + [c[0]])

    for r in range(7):
        for g in range(8):
            a, b, c, d = GI[g]
            for h in range(2):
                mm = m[2 * g + h]
                w = st(n)
                put(n, X(v[a], mm), X(v[b], mm), X(w, mm))
                o = st(n + 1)
                add(n + 1, X(v[a], v[b], mm), [0] + w[:31], o)
                v[a] = o
                v[d] = rot(X(v[d], o), [16, 8][h])
                o = X(half(368 + c - 8), st(316 + 6 * (c - 8))) if n + 2 >= 312 and (n + 2) % 6 == 5 else st(n + 2)
                add(n + 2, v[c], v[d], o)
                v[c] = o
                v[b] = rot(X(v[b], o), [12, 7][h])
                n += 3
        m = [m[i] for i in PM]
    src = [176, 177, 178, 179] + list(range(168, 176))
    for w in range(12):
        for i in range(64):
            r = 256 * i + 168 + w
            A[r] = col(167, 57 + w // 2)
            B[r] = col(180 + w % 4, i) ^ col(src[w], i)
    for w in range(4):
        for i in range(64):
            q, k = 2 * w + i // 32, i % 32
            C[256 * i + 180 + w] = col(184 + w, i) ^ v[q][k] ^ v[q + 8][k]
            r = 256 * i + 187 + w
            A[r] = col(167, 63)
            B[r] = col(180 + w, i) ^ col(176 + w, i) ^ v[q + 8][k]
    for i in range(64):
        r = 256 * i + 184
        A[r] = col(188, i) ^ col(190, i)
        B[r] = col(189, i) ^ col(190, i)
        C[r] = col(190, i) ^ (col(190, i + 1) if i < 63 else col(191, 0))
        r = 256 * i + 186
        A[r], B[r], C[r] = col(188, i), col(189, i), col(192, i)
        C[256 * i + 185] = (col(190, 0) ^ col(191, 1) if i == 1 else 0) if i < 2 else col(191, i)
    return A, B, C


def wide():
    A, B, C = [[0] * 16384 for _ in range(3)]
    v, m = init()
    for n in range(14):
        for i in range(4):
            a, b, c, d = GI[4 * (n & 1) + i]

            def add(j, x, y):
                s = 6 * n + j
                o = half(4 * (94 if s == 83 else s) + i)
                ci = [0] + o[:31]
                for k in range(32):
                    g = n << 10 | j << 7 | i << 5 | k
                    A[g], B[g], C[g] = v[x][k] ^ ci[k], y[k] ^ ci[k], ci[k] ^ o[k]
                v[x] = X(v[x], y, ci)

            for h in range(2):
                add(3 * h, a, v[b])
                add(3 * h + 1, a, m[8 * (n & 1) + 2 * i + h])
                v[d] = rot(X(v[d], v[a]), [16, 8][h])
                add(3 * h + 2, c, v[d])
                v[b] = rot(X(v[b], v[c]), [12, 7][h])
        if n & 1:
            m = [m[i] for i in PM]
    src = [176, 177, 178, 179] + list(range(168, 176))
    for w in range(12):
        for k in range(64):
            g = 14 * 1024 + 64 * w + k
            A[g] = col(167, 57 + w // 2)
            B[g] = col(180 + w % 4, k) ^ col(src[w], k)
    for q in range(8):
        for k in range(32):
            C[15 * 1024 + 32 * q + k] = half(368 + q)[k] ^ v[q][k] ^ v[q + 8][k]
            C[15 * 1024 + 32 * (q + 8) + k] = half(380 + q)[k] ^ half(352 + q)[k] ^ v[q + 8][k]
    return A, B, C


def bits(x):
    return np.flatnonzero(np.unpackbits(np.frombuffer(x.to_bytes(2048, 'little'), np.uint8), bitorder='little'))


def compress(w):  # words 166: counter, 167: length, flags, control bits, 168-175: message, 176-179: chaining value
    h = lambda j, n: [w[j + i // 2] >> 32 * (i % 2) & 0xFFFFFFFF for i in range(n)]
    cv, m = h(176, 8), h(168, 16)
    v = cv + [x * (w[167] >> 56 & 1) for x in IV] + h(166, 2) + [w[167] & 255, w[167] >> 32 & 255]
    ro = lambda x, n: (x >> n | x << 32 - n) & 0xFFFFFFFF
    for r in range(7):
        for g, (a, b, c, d) in enumerate(GI):
            for t in range(2):
                v[a] = (v[a] + v[b] + m[2 * g + t]) & 0xFFFFFFFF
                v[d] = ro(v[d] ^ v[a], [16, 8][t])
                v[c] = (v[c] + v[d]) & 0xFFFFFFFF
                v[b] = ro(v[b] ^ v[c], [12, 7][t])
        m = [m[i] for i in PM]
    o = [v[i] ^ v[i + 8] for i in range(8)] + [v[i + 8] ^ cv[i] for i in range(8)]
    return [o[2 * i] | o[2 * i + 1] << 32 for i in range(8)]


def blocks(wd):
    # 64 blocks with no piece selected. Then for each control bit 64 blocks whose cur is right, and for each word that
    # the bit selects 64 blocks, the l-th with bit l of that word of cur flipped. Then blocks with random control bits.
    R = random.Random(5)

    def fresh(bit):
        w = {j: R.getrandbits(64) for j in (*range(166, 184), 188, 189)}
        w[167] = w[167] & ~(255 << 56) | 1 << 56 | bit
        w[191] = R.getrandbits(64) & 2
        return w

    W, kind = [fresh(0) for _ in range(64)], ['plain']
    for h in range(6 if wd else 7):
        dst = [180 + 2 * (h % 2), 181 + 2 * (h % 2)] if h < 6 else [180, 181, 182, 183]
        for flip in [None] + dst:
            kind.append('right' if flip is None else 'wrong')
            for l in range(64):
                w = fresh(1 << 57 + h)
                pieces = [w[j] for j in (176, 177, 178, 179, *range(168, 176))]
                w.update(zip(dst, pieces[2 * h : 2 * h + 2] if h < 6 else compress(w)[4:]))
                if flip:
                    w[flip] ^= 1 << l
                W.append(w)
    for k in ['right', 'wrong'] * 4:
        kind.append('mixed ' + k)
        for l in range(64):
            w = fresh(0)
            hs = R.sample(range(6), R.randrange(1, 7))
            w[167] ^= R.getrandbits(1) << 56 | sum(1 << 57 + h for h in hs) | (wd & R.getrandbits(1)) << 63
            for h in hs:
                j = 176 + 2 * h if h < 2 else 164 + 2 * h
                w[j], w[j + 1] = w[180 + 2 * (h % 2)], w[181 + 2 * (h % 2)]
            if k == 'wrong':
                w[180 + 2 * (hs[0] % 2) + R.getrandbits(1)] ^= 1 << l
            W.append(w)
    if not wd:  # bit 63 without bit 56
        kind.append('mixed right')
        for l in range(64):
            w = fresh(1 << 63)
            w[167] ^= 1 << 56
            w.update(zip(range(180, 184), compress(w)[4:]))
            W.append(w)
    return W, np.repeat(kind, 64)


def solve(T, wd):  # all blocks at once, one per bit of a row of z; each row fixes one new bit or is a check
    W, kind = blocks(wd)
    pack = lambda b: np.packbits(np.array(b, np.uint8), bitorder='little').view(np.uint64)
    unpack = lambda x: np.unpackbits(x.view(np.uint8), bitorder='little')
    z = np.zeros((16384, len(W) // 64), np.uint64)
    un = (1 << 16384) - 1
    for j, i in [(j, i) for j in range(166, 184) for i in range(64)] + (
        [] if wd else [(j, i) for j in (188, 189) for i in range(64)] + [(191, 1)]
    ):
        un ^= col(j, i)
        z[256 * i + j] = pack([w[j] >> i & 1 for w in W])
    ev = lambda x: np.bitwise_xor.reduce(z[bits(x)])
    left = range(16384)
    fixed = chk = fail = 0
    bad = np.zeros(len(W) // 64, np.uint64)
    while True:
        rest = []
        for r in left:
            u = T[2][r] & un
            if T[0][r] & un or T[1][r] & un or u & (u - 1):
                rest.append(r)
                continue
            y = (ev(T[0][r]) & ev(T[1][r])) ^ ev(T[2][r])
            if u:
                z[u.bit_length() - 1] = y
                un ^= u
                fixed += 1
            else:
                chk += 1
                fail += y[0] != 0
                bad |= y
        if len(rest) == len(left):
            break
        left = rest
    word = lambda j: sum(unpack(z[256 * i + j]).astype(object) << i for i in range(64))
    out = np.array([word(184 + j if j < 4 else 186 + j) for j in range(4 + 4 * wd)]).T
    eq = np.array([list(o) == compress(w)[: 4 + 4 * wd] for o, w in zip(out, W)])
    bad = unpack(bad) == 1
    count = lambda x, k: (x[kind == k].sum(), (kind == k).sum())
    print(
        '  bits fixed one by one %d, other rows %d (failing %d), unsolved rows %d, outputs equal BLAKE3 on %d of %d'
        % (fixed, chk, fail, len(left), *count(eq, 'plain'))
    )
    print(
        '  a control bit set: right cur passes with these outputs on %d of %d, a wrong bit of cur fails on %d of %d'
        % (*count(eq & ~bad, 'right'), *count(bad, 'wrong'))
    )
    print(
        '  random control bits, 56 among them: right cur passes on %d of %d, a wrong bit of cur fails on %d of %d'
        % (*count(eq & ~bad, 'mixed right'), *count(bad, 'mixed wrong'))
    )
    if not wd:
        a, b, c, s = word(188), word(189), word(190), word(191)
        ok = ((a ^ b ^ c) + ((s & 1) << 64) == a + b + (s >> 1)) & (word(192) == a & b)
        print('  adder and AND word right on %d of %d' % (ok.sum(), len(W)))


P = 3**161 + 38480  # a prime


def fingerprint(Mx, p=P):  # the rows as digits in base 2^16384, modulo p; the Lean folder of this page prints the same
    h = 0
    for x in Mx:
        h = ((h << 16384) + x) % p
    return h


def separates(p):  # no 2^k with 0 < k <= 2^28 is 1 or -1 modulo p, so a change in one or two entries always shows
    small = {s * pow(2, j, p) % p for j in range(1 << 14) for s in (1, -1)}
    return p % 2 == 1 and not any(pow(2, i << 14, p) in small for i in range(1, (1 << 14) + 1))


def km(a, b):  # K = GF(2)[x]/(x^64+x^4+x^3+x+1)
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= 1 << 64 | 0x1B
    return r


def frob(x, n):
    return x if n == 0 else frob(km(x, x), n - 1)


def tr(x):
    t = 0
    for j in range(8):
        t ^= frob(x, j)
    return t


phi = [0xA181E7D66F5FF795, 0xB973D466F5C9D0CA, 0x5EED70A1716AC784, 0x461F4311EBFCE0DA]
psi = [0xB78381DF676D4D1B, 0xFD6B7AE67EE16D1B, 0xB91A0F2E9713EC10, 0xB91A0F2E9713EC11]
print(
    'phi, psi in GF(2^8)',
    all(frob(x, 8) == x for x in phi + psi),
    'sum of phi',
    phi[0] ^ phi[1] ^ phi[2] ^ phi[3],
    'trace rule',
    all(tr(km(psi[a], km(phi[b], phi[c]))) == (a == b == c) for a in range(4) for b in range(4) for c in range(4)),
)
e = {j: 0 for j in range(166, 184)}
e[167] = 11 << 32 | 1 << 56
e.update({176: 0xBB67AE856A09E667, 177: 0xA54FF53A3C6EF372, 178: 0x9B05688C510E527F, 179: 0x5BE0CD191F83D9AB})
assert compress(e)[0] == 0xA6A1F9F5B94913AF  # BLAKE3 of the empty string
lines = []
for wd, T in ((0, narrow()), (1, wide())):
    used = 0
    for Mx in T:
        for x in Mx:
            used |= x
    print(
        ['narrow', 'wide'][wd],
        'ones',
        sum(x.bit_count() for Mx in T for x in Mx),
        'highest word',
        max(bits(used) & 255),
    )
    if wd:
        print(
            '  entries in rows with g7..9 >= 6:',
            sum(Mx[r].bit_count() for Mx in T for r in range(16384) if r >> 7 & 7 >= 6),
        )
    solve(T, wd)
    for nm, Mx in zip('ABC', T):
        lines.append('%s %s %d' % (['narrow', 'wide'][wd], nm, fingerprint(Mx)))
        print(lines[-1])
lean = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../lean/runs/TripleFingerprints.out')
print("equal to Lean's six numbers", lines == open(lean).read().splitlines())
print('the modulus separates entries', separates(P), 'and 2^127-1 does', separates(2**127 - 1))
# a wrong triple: bit 57 ties bit i of word 180 to bit i+1 of word 174, in place of bit i of word 176
A, B, C = narrow()
wrong = [col(180, r >> 8) ^ col(174, (r >> 8) + 1) if r % 256 == 168 and r >> 8 < 63 else x for r, x in enumerate(B)]
print(
    'wrong narrow B: fingerprint differs',
    fingerprint(wrong) != fingerprint(B),
    'and modulo 2^127-1',
    fingerprint(wrong, 2**127 - 1) != fingerprint(B, 2**127 - 1),
)
solve((A, wrong, C), 0)
