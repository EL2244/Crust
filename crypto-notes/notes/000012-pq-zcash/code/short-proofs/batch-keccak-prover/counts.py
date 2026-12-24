# embedding constants, round errors, message and call counts, query bounds, one-oracle toy
import math, random

L = math.log2


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11B
        b >>= 1
    return r


def tr(a):
    s = 0
    for _ in range(8):
        s ^= a
        a = mul(a, a)
    return s


def kmul(a, b):
    r = 0
    for i in range(64):
        if b >> i & 1:
            r ^= a << i
    for i in range(126, 63, -1):
        if r >> i & 1:
            r ^= (1 << 64 | 0x1B) << (i - 64)
    return r


a, t = 1 << 61, 0
for _ in range(64):
    t ^= a
    a = kmul(a, a)
print('trace of X^61 in K:', t)
v = [0x02, 0x10, 0x4D, 0x5E]
th = [0x93, 0x8A, 0xDA, 0x7E]
mk = [0x87, 0x19, 0xC9, 0x89]
print(
    'sum',
    v[0] ^ v[1] ^ v[2] ^ v[3],
    'sq',
    [hex(mul(a, a)) for a in v],
    'pr',
    [hex(mul(v[j], v[k])) for j in range(4) for k in range(j + 1, 4)],
)
print(
    'emb ok',
    all(tr(mul(th[i], mul(v[j], v[k]))) == (i == j == k) for i in range(4) for j in range(4) for k in range(4)),
)
print('mask ok', all(tr(mul(th[i], u)) == bin(u & mk[i]).count('1') % 2 for i in range(4) for u in range(256)))
for i in range(4):
    print(
        hex(mk[i]),
        [hex(mul(a, a) & mk[i]) for a in v],
        [hex(mul(v[j], v[k]) & mk[i]) for j in range(4) for k in range(j + 1, 4)],
    )
for a, g in ((1, 0), (3, 2), (2, 1), (7, 3), (381, 9), (24, 5), (4, 2), (254, 8), (128, 7)):
    print('roots, ground bits, bits', a, g, round(128 - L(a) + g, 2))
n = 53248
k = 32768
e = (n - k) // 2
print('n', n, 'e', e, 'positions', 364 * -L(1 - (e + 1) / n) + 16, 'fold F', 128 - L(n) + 16, 'fold E', 192 - L(n))


# BLAKE3 compressions for a hash of m bytes with o output bytes
def b3(m, o=64):
    ch = max(1, math.ceil(m / 1024))
    c = max(1, math.ceil(m / 64)) + ch - 1
    return c + math.ceil(o / 64) - 1


def layer(n, top=False):
    msgs = [7, 381] + [3] * (n + 6) + [5 if top else 25, 254]
    calls = sum(b3(8 + 32 + 16 * m + 8) for m in msgs)  # tag 8, state 32, message, nonce 8
    return sum(msgs), len(msgs), calls


for n in (9, 10):
    for R in (12, 24):
        a = layer(n)
        t = layer(n, True)
        print(
            n,
            R,
            a,
            'elements',
            a[0] * (R - 1) + t[0],
            'bytes 8B nonce',
            16 * (a[0] * (R - 1) + t[0]) + 8 * a[1] * R,
            'calls',
            a[2] * (R - 1) + t[2],
        )
grind = 8 + 512 + 15 * 4 + 32 + 256
print('grind per layer n=9', grind)
# after Lemma 5: the wide prover's commitment, whose list at level 0 has up to 221 tables in its main shape
print('list of 221 tables: bits', round(128 - L(221), 2), 'grind per layer with 8 more bits', grind * 2**8)
# top (v), links (L1 and L2) and join; rounds p, c, rho, mu, nu, sigma
for rank in (1, 64):
    el, rounds = 1 + 3 * (9 + 9) + 6 + 64 * (rank + 1), 1 + 2 * (9 + 9) + 3
    print('top, links, join, switch n=9 rank', rank, 'elements', el, 'rounds', rounds, 'bytes', 16 * el + 8 * rounds)
# products and squarings in F of the verifier in one lower layer, n=9, by Lemma 10; four inversions come on top
# fmt: off
ops = {
    'step 1': 7 + 28 + 7, 'H(z)': 381 + 8, 'recurrences (a)': 2 * 128 + 7, 'g_j': 8 * 4, 'rounds of e': 9 * (3 + 8 + 7),
    'rounds of beta': 6 * (3 + 16) + 13, 'step 4': 25 * (8 + 7 + 2) + 2 * 24, 'eq(rho\',beta)': 63, 'h(t\')': 254,
    'recurrence (b)': 2 * 64 + 2 * 63, 'kappa\'': 2 * 25 + 2 * 10,
}
# fmt: on
print('verifier multiplications', ops, sum(ops.values()))


def opening(rows):
    r = (rows - 1).bit_length()
    return {
        'root, rounds, nonces': 32 + 40 * r + 8,
        'row': 16 * 32768,
        'columns': 364 * 8 * rows,
        'paths': 364 * 16 * 32,
    }


for rows in (168, 336, -(-626 * 1024 * 21 // 32768)):
    print('opening, live rows', rows, opening(rows), sum(opening(rows).values()))
# tables of opening.c for 336 rows: W, A, their folds, and the encoded columns padded to 344 words
print('opening tables, bytes per call', round(21 * (8 + 16 + 8 + 8 + 8 * 344 * 53248 / (336 * 32768))))
f = lambda q: 2 ** (q - 128) + 2 ** (2 * q - 257)
lo, hi = 100, 130
for _ in range(60):
    m = (lo + hi) / 2
    if f(m) > 1:
        hi = m
    else:
        lo = m
print('classical', lo)
f = lambda q: 10 * 2 ** (2 * q) * (2**-128 + 2 ** (q - 256))
lo, hi = 50, 80
for _ in range(60):
    m = (lo + hi) / 2
    if f(m) > 1:
        hi = m
    else:
        lo = m
print('quantum', lo)
print(
    'no grinding',
    round(128 - L(381), 2),
    'top coins in one round, n=9,11',
    [round(128 - L(n + 12), 2) for n in (9, 11)],
)
print('ANDs per call', [1600 * (R - 1) + 320 for R in (12, 24)])
# one-oracle toy: V spot-checks q of J oracle values; the cheater resamples one
random.seed(1)
J, q, w = 50, 5, 0
for _ in range(20000):
    G = [random.getrandbits(16) for _ in range(J)]
    I = random.randrange(J)
    o = G[:]
    o[I] = random.getrandbits(16)
    S = random.Random(hash(tuple(o))).sample(range(J), q)
    w += all(o[i] == G[i] for i in S) and o != G
print(
    'one-oracle toy win', w / 20000, 'expected', 1 - q / J, 'standard error %.4f' % (q / J * (1 - q / J) / 20000) ** 0.5
)
