# What the prime field costs (Sections G and H): a BLAKE3 compression as constraints over F_p, the bridge to a binary
# prover, and range checks.
import random, re

p = 65521
R = random.Random(1)
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
LIMBS = ((0, 11), (11, 22), (22, 32))
rotr = lambda x, r: (x >> r | x << 32 - r) & 0xFFFFFFFF


def system(cv, m, tweak):
    "returns the witness, the constraints as (degree, function of the witness) and the 256-bit output. A bit is (degree, function)."
    W = []
    C = []

    def new(v, top):
        i = len(W)
        W.append(v)
        C.append((top + 1, lambda w: w[i] * (w[i] - 1) * (w[i] - 2 if top == 2 else 1)))
        return 1, lambda w: w[i]

    word = lambda x: (x, [new(x >> i & 1, 1) for i in range(32)])
    const = lambda x: (x, [(0, lambda w, b=x >> i & 1: b) for i in range(32)])
    xor = lambda a, b: (a[0] + b[0], lambda w: a[1](w) + b[1](w) - 2 * a[1](w) * b[1](w))

    def step(terms, d, r):
        "s is the sum of the terms. Only (d xor s) >>> r is committed, and the bits of s are read back from it and d."
        s = sum(t[0] for t in terms) & 0xFFFFFFFF
        e = word(rotr(d[0] ^ s, r))
        sb = [xor(d[1][i], e[1][(i - r) % 32]) for i in range(32)]
        cin = (0, lambda w: 0)
        cv_ = 0
        for lo, hi in LIMBS:
            cv_ = (cv_ + sum(t[0] >> lo & (1 << hi - lo) - 1 for t in terms)) >> hi - lo
            c = new(cv_, len(terms) - 1)
            C.append(
                (
                    2,
                    lambda w, lo=lo, hi=hi, cin=cin, c=c: cin[1](w)
                    + sum((sum(t[1][i][1](w) for t in terms) - sb[i][1](w)) * 2 ** (i - lo) for i in range(lo, hi))
                    - c[1](w) * 2 ** (hi - lo),
                )
            )
            cin = c
        return (s, sb), e

    h = [word(x) for x in cv]
    m = [word(x) for x in m]
    v = h + [const(x) for x in IV[:4] + tweak]
    for _ in range(7):
        for j, (a, b, c, d) in enumerate(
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
            v[a], v[d] = step([v[a], v[b], m[2 * j]], v[d], 16)
            v[c], v[b] = step([v[c], v[d]], v[b], 12)
            v[a], v[d] = step([v[a], v[b], m[2 * j + 1]], v[d], 8)
            v[c], v[b] = step([v[c], v[d]], v[b], 7)
        m = [m[i] for i in PERM]
    out = []
    for i in range(8):
        o = word(v[i][0] ^ v[i + 8][0])
        out.append(o[0])
        for k in range(32):
            x = xor(v[i][1][k], v[i + 8][1][k])
            C.append((x[0], lambda w, x=x, y=o[1][k]: x[1](w) - y[1](w)))
    return W, C, out


holds = lambda W, C: all(f(W) % p == 0 for _, f in C)
W, C, out = system(IV, [0] * 16, [0, 0, 0, 11])
assert holds(W, C)
print('BLAKE3 of the empty input:', b''.join(x.to_bytes(4, 'little') for x in out).hex()[:16])
W, C, out = system([R.getrandbits(32) for _ in range(8)], [R.getrandbits(32) for _ in range(16)], [5, 0, 64, 16])
assert holds(W, C)
bad = 0
for t in range(300):
    i = R.randrange(len(W))
    V = list(W)
    V[i] = (1 - W[i]) % p if t % 2 else R.randrange(3, p)
    bad += holds(V, C)
print('one committed element changed, 300 trials: accepted', bad)
ANDS = 7 * 8 * 6 * 31
BIN = ANDS + 768
EL = len(W)
print('over F_p: elements', EL, 'bits', 16 * EL, 'constraints', len(C), 'degree', max(d for d, _ in C))
print(
    'over F_2: AND gates',
    ANDS,
    'committed bits with the input',
    BIN,
    'ratio %.1f' % (16 * EL / BIN),
    '161 calls over F_p weigh as much as %.0f over F_2' % (161 * 16 * EL / BIN),
)


# the bridge: coordinate j of sum b_i alpha^i in GF(2^192) is the parity of an integer sum below 2^15
def mul(a, b):
    r = 0
    while b:
        r ^= a * (b & -b)
        b &= b - 1
    while r >> 192:
        h = r >> 192
        r = r & (1 << 192) - 1 ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return r


N = 2000
al = R.getrandbits(192)
pw = [1]
for _ in range(N - 1):
    pw.append(mul(pw[-1], al))
b = [R.getrandbits(1) for _ in range(N)]


def binary(b):
    v = 0
    for x, y in zip(b, pw):
        v ^= x * y
    return v


prime = lambda b: sum((sum(x * (y >> j & 1) for x, y in zip(b, pw)) % p & 1) << j for j in range(192))
c = list(b)
c[77] ^= 1
print(
    'bridge on',
    N,
    'bits: equal strings agree',
    binary(b) == prime(b),
    '; one bit changed agrees',
    binary(b) == prime(c),
)
bridge = lambda n: 16 * (n + 192 * (15 * -(-n // 32767) + 2)) / BIN
print('row: calls, bits to convert, their cost in calls; limbs to range-check, cost in calls over F_2 and over F_p')
rows = []
for l in open('exact_rows.out').read().split('one more')[0].splitlines():
    if l.startswith('row'):
        lam, v, li, bi = (int(re.search(k + r' (\d+)', l)[1]) for k in ('row', ' v', 'limbs', 'bits'))
        bl = min(x for x in (16, 24, 32, 48, 64, 128, 256, 1024) if x >= float(re.search(r' b ([\d.]+)', l)[1]))
        rows.append((lam, bl, v, bi, int(re.search(r'N_D (\d+)', l)[1])))
        print(lam, v, bi, '%.0f' % bridge(bi), li, '%.1f %.2f' % (15 * li / BIN, li / EL))
# the multiplicity trees over the same prime; above blow-up 64 they keep the parameters for 64
T = {}
for l in open('multiplicity_trees.out'):
    if 'Lemma 1' in l and 'p 65521' in l:
        bl, v, t, o = (int(re.search(k + r' (\d+)', l)[1]) for k in (' b', 'calls', ' t', ' o'))
        T[int(l.split()[0]), bl] = v, bridge(768 * t + 1024 * o)
print('row: blow-up; short digests with the bridge, weight of D; tree, its bridge, sum; tree lighter')
for lam, bl, v, bi, nd in rows:
    x = T[lam, min(bl, 64)]
    s = v + bridge(bi)
    print(lam, bl, '%.0f %.0f; %d %.0f %.0f' % (s, 16 * nd / BIN, *x, sum(x)), sum(x) < s + 16 * nd / BIN)
print(
    'committing to u over bits: %.0f calls; 191 calls with u and its quotient: %.0f'
    % (573440 / BIN, 191 + 2 * 573440 / BIN)
)
print('u, its quotient and D over F_p in the 161-call row: %.0f calls of that field' % ((2 * 35841 + 6723) / EL))
print('converting u itself: %.0f calls' % bridge(573440))
# without range checks on the inputs of G: seven zero limbs at each of 5,120 positions give 128 cells to try
print(
    'degree',
    7 * 5120,
    'queries',
    128 * 5120,
    'share of digits matched %.3f' % ((5120 * (1 - (39 / 40) ** 128) + (17928 - 5120) / 40) / 17928),
)
