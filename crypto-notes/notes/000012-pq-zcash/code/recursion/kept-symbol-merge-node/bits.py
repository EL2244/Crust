# Loss, bits and caps of Theorem 1 for the fold assumed in Section J: merges with 4 rounds, r=16 columns, w=8 per slot;
# leaves with 4 rounds, r=8.
# Q=T, eta=1/2, fan-in 2, no grinding. The levels 2^186 and 2^251, the 128-bit symbol and the link work 2^256 are
# inputs. Bits are rounded down.
from math import log2, ceil, floor, e

LEVELS = (186, 251)
f = 2


# K1: list size of leaf digests and of all merge digests but the last; K: of the last
def consts(K1, K, r=16, w=8, rl=8, R=4):
    return 1 + K * w, 1 + 2 * r * K + r * K1 + (R - 1) * K1 + K, 1 + 3 * rl * K1 + R * K1


def reader(kind, k, al):  # reruns nu and field factor kappa
    if kind == 'univariate':
        nu = ceil(1.5 * k / al**2)
        return nu, 16 * nu
    return (7 * k + 1205) / al + 1.4 * k + 241 + 2**17, 8200 / al


bits = lambda L: [floor((W - log2(L)) / 2 - 1) for W in LEVELS]


def row(kind, k, K1, K, b, phi, beta, C, shape=()):
    cY, cN, cL = consts(K1, K, *shape)
    nu, ka = reader(kind, k, beta / K)
    c = (1 + (phi > 0)) * cN + (K + cL) * b * cY
    G = nu * sum((f * cY) ** i for i in range(phi + 1))
    link = 1 + (b * cY + 2 * (phi > 0)) * G
    return dict(
        al=beta / K,
        C=C,
        G=G,
        nu=nu,
        c=c,
        L=C * C * c * G,
        field=C * ka * sum(f**i for i in range(phi + 1)),
        link=[floor((256 - log2(C * link)) / 2), floor((256 - log2(4 * C * C * link)) / 3)],
    )


def count(kind, K, D, b, phi, K1=None, k=2**16):
    if phi == 0:
        return row(kind, k, K1 or K, K, b, 0, 1 / (2 * D), 2)
    bs = [2 ** (-i / 200) for i in range(200, 8000)]
    return min(
        (
            row(kind, k, K1 or K, K, b, phi, x, 1 / (1 - D * x ** (phi + 1) / (1 - x)))
            for x in bs
            if D * x ** (phi + 1) < 1 - x
        ),
        key=lambda z: z['L'],
    )


print('product form: k, depth, K1, K | log nu, log c, log loss | bits | log field loss, cap')
for k, d, K1, K in (
    (2**16, 20, 1, 1),
    (2**16, 20, 31, 1),
    (2**16, 20, 31, 31),
    (4480, 20, 1, 1),
    (4480, 20, 31, 31),
    (2**16, 1000, 1, 1),
    (2**16, 2**20, 1, 1),
):
    z = row('univariate', k, K1, K, 1, 0, 1 / d, (1 - 1 / d) ** -(d - 1))
    print(
        k,
        d,
        K1,
        K,
        '| %.1f %.1f %.1f |' % tuple(log2(z[x]) for x in ('nu', 'c', 'L')),
        *bits(z['L']),
        '| %.1f' % log2(z['field']),
        floor(128 - log2(z['field'])),
    )
print(
    'count form: K, D, b, symbol, descent depth | log nu, log loss | bits | cap | keyed link as work factor, as level'
)
U, B = 'univariate', 'bilinear'
for K, D, b, kind, phi in (
    (1, 19, 1, U, 0), (1, 19, 1, B, 0), (1, 2**12, 2, U, 0), (1, 2**12, 2, U, 2), (1, 2**12, 2, B, 0),
    (1, 2**20, 2, U, 0), (1, 2**20, 2, U, 2), (1, 2**20, 2, B, 0), (31, 19, 1, U, 0), (31, 19, 1, B, 0),
    (31, 2**12, 2, U, 0), (31, 2**12, 2, U, 1), (31, 2**12, 2, B, 0), (31, 2**20, 2, B, 0), (1, 2**12, 2, B, 1),
    (1, 2**20, 2, B, 1), (1, 2**64, 1, U, 5), (1, 2**64, 2, U, 5),
):
    z = count(kind, K, D, b, phi)
    print(
        K,
        D,
        b,
        kind,
        phi,
        '| %.1f %.1f |' % (log2(z['nu']), log2(z['L'])),
        *bits(z['L']),
        '|',
        floor(128 - log2(z['field'])),
        '|',
        *z['link'],
    )


def nest(K1, K, d, b, r=16, w=8, rl=8):  # loss of nesting without symbols
    cY, cN, cL = consts(K1, K, r, w, rl)
    return K * r * b * (cL * (b * cY) ** (d - 1) + cN * sum((b * cY) ** (d - 1 - j) for j in range(1, d)))


print('nesting: K1, K, depth, b, r | log loss | bits')
for K1, K, d, b, r in (
    (1, 1, 20, 1, 16), (31, 31, 20, 1, 16), (31, 1, 20, 1, 16), (1, 1, 7, 1, 64), (1, 1, 5, 1, 128), (31, 31, 7, 1, 64),
    (31, 31, 5, 1, 128), (1, 1, 12, 2, 16), (31, 31, 12, 2, 16), (1, 1, 20, 2, 16), (1, 1, 4, 8, 64),
    (1, 1, 3, 16, 128), (31, 31, 4, 8, 64), (31, 31, 3, 16, 128),
):
    L = nest(K1, K, d, b, r)
    print(K1, K, d, b, r, '| %.1f |' % log2(L), *bits(L))
print('symbol with one wide last digest, depth 20: log loss %.1f' % log2(count(U, 1, 19, 1, 0, K1=31)['L']))
print(
    'one leaf, least depth at which the count form loses less than nesting: K, w (r=2w, leaves have w columns) | k=4480, k=2^16'
)
for K, w in ((1, 8), (31, 8), (1, 3), (1, 1)):
    sh = (2 * w, w, w)
    print(
        K,
        w,
        '|',
        *(
            next(d for d in range(2, 99) if row(U, k, K, K, 1, 0, 1 / (2 * d - 2), 2, sh)['L'] < nest(K, K, d, 1, *sh))
            for k in (4480, 2**16)
        ),
    )


def decoding(
    kind, z, k=2**16, lam=15
):  # steps of one decoding: by Gaussian elimination, and with the estimate for fast interpolation
    al, nu = z['al'], z['nu']
    if kind == U:
        return (nu * lam * (lam + 1) / 2) ** 3, (lam * 27 / 32 * al * nu / (k - 1)) ** 2 * lam**2 * nu
    # Lemma 9, at one step per triple
    return ((1.4 * k + 241) * Lam(al) ** 3 / 6 + 18 / al * (1.4 * k) ** 3,)


Lam = lambda al: (7 if al <= 1 / 100 else 20) / al
print(
    'other terms: K, D, symbol, descent depth | log of the T above which reruns take longer than decoding | log reader term, and with two passes | bits from round errors of 2^-128'
)
for K, D, b, kind, phi in (
    (1, 19, 1, U, 0), (1, 19, 1, B, 0), (1, 2**12, 2, U, 0), (1, 2**12, 2, U, 2), (1, 2**12, 2, B, 0),
    (1, 2**20, 2, U, 0), (1, 2**20, 2, U, 2), (1, 2**20, 2, B, 0), (31, 19, 1, U, 0), (31, 2**12, 2, U, 0),
    (31, 2**12, 2, U, 1), (31, 2**12, 2, B, 0),
):
    z = count(kind, K, D, b, phi)
    uses = 1 + sum((phi - m + 1) * f**m for m in range(1, phi + 1))
    delta = -z['al'] * z['nu'] / 128 * log2(e) if kind == U else log2(2**-133 + 2**16 * Lam(z['al']) ** 3 / 2**128)
    print(
        K,
        D,
        kind,
        phi,
        '|',
        *(ceil(log2(D * t / z['nu']) / 2) for t in decoding(kind, z)),
        '|',
        *(ceil(log2(z['C'] * (phi + 1) * D) + n * delta) for n in (1, 2)),
        '|',
        floor(128 - log2(z['C'] * uses * (4 + 2 * 16) * K)),
    )
print("application hash of work factor 2^127, at the extractor's time without decoding: bits")
# the 2 is for two leaves, or for b=2
app = lambda K, z: floor((127 - log2(2 * (1 + 8 * K) ** 2 * z['G'])) / 2)
for K, phi in ((1, 2), (31, 1)):
    print(
        'K =',
        K,
        '| two leaves at depth 20, beta 1/20 and 1/2:',
        *(app(K, row(U, 2**16, K, K, 1, 0, x, (1 - x) ** -19)) for x in (1 / 20, 1 / 2)),
        '| all leaves, D=4096, univariate at descent depth %d and bilinear:' % phi,
        app(K, count(U, K, 2**12, 2, phi)),
        app(K, count(B, K, 2**12, 2, 0)),
    )
print('all 4096 leaves at depth at most 20, K = 1: method | bits at a level | bits at a work factor | cap')
work = lambda x: [floor((W - log2(x)) / 2) for W in LEVELS]  # the solver's term is C c G T^2 / W
z = row(U, 2**16, 1, 1, 1, 0, 1 / 20, (1 - 1 / 20) ** -19)
y = row(U, 2**16, 1, 1, 1, 0, 2 / 21, (1 - 2 / 21) ** -19)
print(
    'union bound, beta 1/20, and 2/21 at a work factor |',
    *bits(z['L'] * 4096**2),
    '|',
    *work(4096 * y['C'] * y['c'] * y['G']),
    '|',
    floor(128 - log2(4096 * z['field'])),
)
for phi in (0, 2):
    z = count(U, 1, 2**12, 2, phi)
    print(
        'count form, descent depth',
        phi,
        '|',
        *bits(z['L']),
        '|',
        *work(z['C'] * z['c'] * z['G']),
        '|',
        floor(128 - log2(z['field'])),
    )
print(
    'symbols on leaves too (Corollary 11), product form at depth 20: K | bits without, with, unrounded at the higher level'
)
for K in (1, 31):
    cY, cN, cL = consts(K, K)
    z = row(U, 2**16, K, K, 1, 0, 1 / 20, (1 - 1 / 20) ** -19)
    C = (1 - 1 / 21) ** -20
    L = C * C * (max(cN, cL) + K * cY) * reader(U, 2**16, 1 / (21 * K))[0]
    print(K, '| %.1f %.1f' % tuple((251 - log2(x)) / 2 - 1 for x in (z['L'], L)))
print(
    'digests for K = 1, one leaf at depth 20, count form: bits of digest | bits',
    *('%d | %d;' % (n, floor((n / 2 + 0.5 - log2(count(U, 1, 19, 1, 0)['L'])) / 2 - 1)) for n in (256, 384)),
)
print('keyed mode')
for k in (2**16, 2**18):
    print(' elements added per child for the symbol, k =', k, ': Horner', k, '| inner products', 3 * ceil(k**0.5))
for K in (1, 31):
    print(
        ' K =',
        K,
        'log loss with 8 and with 16 columns per slot: %.1f %.1f'
        % tuple(log2(row(U, 2**16, K, K, 1, 0, 1 / 38, 2, s)['L']) for s in ((16, 8, 8), (32, 16, 8))),
    )
for d in (32, 64):
    # input, stub, challenges, identifier and derived values, point and symbol
    n = 2 * 32 + 4 * d + (3 + 16) * 16 + 16 + 2 * 16
    print(
        ' entry with %d-byte digests: %d bytes, %d to %d calls; open cut %d bytes'
        % (d, n, ceil(n / 64), ceil(n / 32), 2 * 32 + 4 * d + 16)
    )
print(' bilinear point: %d bytes, %d calls at 64 bytes' % (2 * 256 * 16, 2 * 256 * 16 // 64))
