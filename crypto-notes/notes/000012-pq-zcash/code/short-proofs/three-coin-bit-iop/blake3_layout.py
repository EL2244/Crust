# BLAKE3 layout: two d-words and two b-words per quarter-round, gates of degree 2 and 3.
import random

random.seed(1)
M32 = 0xFFFFFFFF
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
rr = lambda x, n: ((x >> n) | (x << (32 - n))) & M32
rl = lambda x, n: ((x << n) | (x >> (32 - n))) & M32
IDX = [
    [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)],
    [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)],
]


def sched(m):
    out = []
    m = m[:]
    for r in range(7):
        out += [m[:8], m[8:]]
        m = [m[p] for p in PERM]
    return out


def trace(st, m):
    st = st[:]
    rows = []
    for h, mm in enumerate(sched(m)):
        row = []
        for g, (A, B, C, D) in enumerate(IDX[h % 2]):
            a, b, c, d = st[A], st[B], st[C], st[D]
            a = (a + b + mm[2 * g]) & M32
            d1 = rr(d ^ a, 16)
            c = (c + d1) & M32
            b1 = rr(b ^ c, 12)
            a = (a + b1 + mm[2 * g + 1]) & M32
            d2 = rr(d1 ^ a, 8)
            c = (c + d2) & M32
            b2 = rr(b1 ^ c, 7)
            st[A], st[B], st[C], st[D] = a, b2, c, d2
            row += [d1, b1, d2, b2]
        rows.append(row)
    return rows, st


def state(row, h):  # linear in the 512 bits of half-round h
    st = [0] * 16
    for g, (A, B, C, D) in enumerate(IDX[h % 2]):
        d1, b1, d2, b2 = row[4 * g : 4 * g + 4]
        st[A], st[B], st[C], st[D] = rl(d2, 8) ^ d1, b2, rl(b2, 7) ^ b1, d2
    return st


def g2(a, b, s):
    c = a ^ b ^ s
    return c ^ ((((a ^ c) & (b ^ c)) ^ c) << 1 & M32)  # degree 2


def g3(a, b, m, s):
    u = a ^ b ^ m
    v = ((((a ^ m) & (b ^ m)) ^ m) << 1) & M32
    c = u ^ v ^ s
    return c ^ (((((u ^ v) & (u ^ s)) ^ v) << 1) & M32)  # degree 3


def errs(prev, row, mm, h):
    e = []
    for g, (A, B, C, D) in enumerate(IDX[h % 2]):
        a, b, c, d = prev[A], prev[B], prev[C], prev[D]
        d1, b1, d2, b2 = row[4 * g : 4 * g + 4]
        a1 = rl(d1, 16) ^ d
        c1 = rl(b1, 12) ^ b
        a2 = rl(d2, 8) ^ d1
        c2 = rl(b2, 7) ^ b1
        e += [g3(a, b, mm[2 * g], a1), g2(c, d1, c1), g3(a1, b1, mm[2 * g + 1], a2), g2(c1, d2, c2)]
    return e


def check(st, m, rows):
    prev = st
    for h, mm in enumerate(sched(m)):
        if any(errs(prev, rows[h], mm, h)):
            return False
        prev = state(rows[h], h)
    return True


st = IV + IV[:4] + [0, 0, 0, 11]
rows, fin = trace(st, [0] * 16)
L = state(rows[13], 13)
print('empty', b''.join((L[i] ^ L[i + 8]).to_bytes(4, 'little') for i in range(8)).hex()[:16], 'want af1349b9f5f9a1a6')
ok = bad = 0
for t in range(200):
    st = [random.getrandbits(32) for _ in range(16)]
    m = [random.getrandbits(32) for _ in range(16)]
    rows, fin = trace(st, m)
    ok += check(st, m, rows) and state(rows[13], 13) == fin
    for _ in range(20):
        r = [x[:] for x in rows]
        r[random.randrange(14)][random.randrange(16)] ^= random.choice(
            [1, 1 << 31, 1 << random.randrange(32), random.getrandbits(32) | 1]
        )
        bad += check(st, m, r)
print('honest', ok, '/200 mutated accepted', bad, '/4000')
# uniqueness, exhaustive on 5-bit words
w = 5
K = (1 << w) - 1
u2 = u3 = 0
for a in range(32):
    for b in range(32):
        S = [s for s in range(32) if g2(a, b, s) & K == 0]
        u2 += S != [(a + b) & K]
        for m in range(32):
            S = [s for s in range(32) if g3(a, b, m, s) & K == 0]
            u3 += S != [(a + b + m) & K]
print('non-unique', u2, u3, 'gates/call', 14 * 4 * 2 * 32, 'x2; cubic', 14 * 4 * 2 * 30)
