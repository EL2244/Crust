# Error bits, in-circuit prices of set operations and the size of the recursive step. Unit: one proved BLAKE3
# compression.
# Triples are for child-tree rates 2^-6, 2^-5, 2^-4.
import math

L = math.log2


def cap(t, d):
    return min(2**c - 1 + t * (d - c) for c in range(d + 1))


def tq(b, G):
    return math.ceil(G / (b / 2 - L(1.05)))


def ell(b):
    return math.floor(10.25 * 2 ** (b / 2))


def mca(b, lk, nu=11):
    # number of splitting challenges for rows of length 2^lk at rate 2^-b (bound of 2026/680)
    n = 2 ** (lk + b)
    r = 2.0**-b + 1 / n
    al = 1.05 * 2 ** (-b / 2)
    return (2 * (nu + 0.5) ** 5 + 3 * (nu + 0.5) * (1 - al) * r) / (3 * r**1.5) * n + (nu + 0.5) / r**0.5


def step(b0, b, lk, sets, phi, G=128, mu=0.04, ex=500, extra=0, ceil=False, sym=32, blk=64, hp=1, bits=256):
    # fixed point of the step size; phi child trees are opened per verified proof; returns (units, trace rows)
    t0, t = tq(b0, G), tq(b, G)
    m = 2 ** (lk - 13) + 1 + sets
    S = 0
    leaf = lambda r: hp * (math.ceil(r * sym / blk) if ceil else r * sym / blk)
    for _ in range(400):
        m0 = S * 14000 / bits / 2**lk
        S = (
            2
            * (
                hp * cap(t0, lk + b0)
                + t0 * (leaf(m0) + mu * (m0 + lk + 1))
                + 101
                + m / 2
                + phi * (hp * cap(t, 13 + b) + t * (leaf(m) + mu * m))
                + mu * t * (14 + 2 * sets)
                + extra
            )
            + ex
        )
    return round(S), round(m0, 1)


print('errors: profile, beta, t, list, points, fold, pins, batch, export')
for nm, F, G, m0, bs in (('P1', 256, 128, 32, (6, 5, 4)), ('P2', 384, 256, 64, (7,))):
    for b in bs:
        l = ell(b)
        print(
            nm,
            b,
            tq(b, G),
            l,
            math.floor(10 * tq(b, G) * (b / 2 - L(1.05))) / 10,
            *[
                math.floor(F - L(x))
                for x in (m0 / 2 * mca(4, 14) + 16 * mca(b, 13), l * (l - 1) / 2 * 8191, (ell(4) + l) * 2**10, l * 8191)
            ],
        )
C = 6543  # closed step, from closed_step.py
mu = 0.04
M = 1 / (1 - 2 * 67 * (0.5 + mu) * (14000 / 256) / 2**14)
R = lambda v: [round(x) for x in v]
B = (6, 5, 4)
T = [tq(b, 128) for b in B]
ops = dict(
    union=lambda t: t * (1 + 4 * mu) + 1,
    evaluate=lambda t: t * (0.5 + mu) + 3,
    insert=lambda t: t * (0.5 + 3 * mu) + 1,
    carry=lambda t: t * (0.5 + 2 * mu),
    one_hint_partition=lambda t: t * (4.5 + 11 * mu) + 3,
    two_hint_partition=lambda t: t * (6.5 + 15 * mu) + 3,
)
for n, f in ops.items():
    print(n, R(f(t) for t in T), 'grown', R(M * f(t) for t in T))
a = [step(4, b, 14, 2, 1)[0] for b in B]
i = [step(4, b, 14, 2, 2)[0] for b in B]
ic = [step(4, b, 14, 2, 2, ceil=True)[0] for b in B]
sl = [(x - step(4, b, 14, 0, 2)[0]) / 2 for x, b in zip(i, B)]
print(
    'avg',
    a,
    [round(100 * (x / C - 1)) for x in a],
    'inner',
    i,
    [round(100 * (x / C - 1)) for x in i],
    'whole blocks',
    ic,
    'slot',
    sl,
)
print(
    'ratios',
    [round(50 * s / x, 2) for s, x in zip(sl, a)],
    [round(100 * s / x, 2) for s, x in zip(sl, i)],
    [round(200 * s / x, 2) for s, x in zip(sl, i)],
)
pr = [(x - C) / 2 for x in i]
print(
    'premium per slot', R(pr), 'whole blocks', R((x - C) / 2 for x in ic), 'child verify', R((x - 500) / 2 for x in i)
)
cp = [cap(t, 13 + b) for t, b in zip(T, B)]
one = [c + t * (1 + mu) for c, t in zip(cp, T)]
print(
    'cap',
    cp,
    'second consumer',
    R(c + 3 * t * 0.54 for c, t in zip(cp, T)),
    'digest open',
    R(one),
    'grown',
    R(M * x for x in one),
    'three',
    R(3 * x + 16 * mu * t for x, t in zip(one, T)),
)
tw = [3 * (c + t * 1.08) + 18 * mu * t for c, t in zip(cp, T)]
print(
    'padded digest slot',
    R(tw),
    R(M * x for x in tw),
    'gain',
    [round(x / p, 1) for x, p in zip(tw, pr)],
    [round(M * x / p, 1) for x, p in zip(tw, pr)],
)
pg = 2 * 653 + 176
print(
    'pages',
    pg,
    [round(pg / p, 1) for p in pr],
    'rehash',
    [round(0.6 * 8191 / p, 1) for p in pr],
    'break-even',
    R(p / 0.6 for p in pr),
    R(s / 2 / 0.6 for s in sl),
)
# counts of calls and products below are from prover/counts.out
print(
    'base',
    4097 + 8196 * mu,
    4097 + 8196 * mu + 4096,
    'tree',
    R(909 * ops['union'](t) + 8520 for t in T),
    'rehash tree',
    round(0.6 * 910 * 9 * math.log2(910)),
    'merge history',
    909 + 4095 + 909 + 330,
)
print(
    'release', R((x - 500) / 2 + 200 + c + m * mu for x, (c, m) in zip(i, ((1630, 2173), (1759, 2435), (1939, 2812))))
)
print(
    'counted union',
    [round(c / 2 + m / 2 * mu, 1) for c, m in ((92, 286), (110, 340), (138, 424))],
    'verifier open',
    2840 + 3357 * mu,
    'closed',
    2463 + 3832 * mu,
    2670 + 3755 * mu,
)
print(
    'with ring switch',
    [step(4, b, 14, 2, 2, extra=340)[0] for b in B],
    'mu.02',
    [step(4, b, 14, 2, 2, mu=0.02)[0] for b in B],
    'mu.04',
    [step(4, b, 14, 2, 2)[0] for b in B],
    'mu.09',
    [step(4, b, 14, 2, 2, mu=0.09)[0] for b in B],
)
print(
    'tail fold bits, 32 rows',
    round(256 - L(16 * max(mca(b, lk) for b in range(2, 11) for lk in range(7, 18) if b + lk <= 19) + 2 * ell(10)), 2),
    't',
    [(b, tq(b, 128), round(tq(b, 128) * (b / 2 - L(1.05)), 1)) for b in range(4, 11)],
)
print(
    'same shapes, 64 rows',
    round(256 - L(32 * max(mca(b, lk) for b in range(2, 11) for lk in range(7, 18) if b + lk <= 19)), 2),
    'digest pin',
    [round(256 - L(ell(b) * (ell(b) - 1) / 2 * 8191), 1) for b in B],
    round(384 - L(115 * 57 * 8191), 1),
)
print('P2 k0=2^15 fold', round(384 - L(32 * mca(4, 15) + 16 * mca(7, 13)), 1))
for hp, blk, lk, n in ((324 / 196, 136, 14, 'TurboSHAKE256'), (616 / 196, 128, 15, 'BLAKE2b-384')):
    f = lambda s, p: step(4, 7, lk, s, p, G=256, mu=0.06, ex=1000, sym=48, blk=blk, hp=hp, bits=384)
    m = 1 / (1 - 2 * 133 * (hp * 48 / blk + 0.06) * (14000 / 384) / 2**lk)
    d = 75 * (2 * hp * 48 / blk + 0.24) + 1.5
    print(
        n,
        round(hp, 2),
        f(2, 1),
        f(2, 2),
        round(m, 2),
        R((d, d * m, 2 * d * m)),
        'residual KiB',
        (2 ** (lk - 13) + 1) * 384,
    )
pc = [(x - C) / 2 for x in ic]
print(
    'whole blocks',
    [round(100 * (x / C - 1)) for x in ic],
    R(pc),
    [[round(y / p, 1) for y, p in zip(v, pc)] for v in (tw, [M * x for x in tw], [pg] * 3, [0.6 * 8191] * 3)],
    R(p / 0.6 for p in pc),
)
print(
    'four rows, whole blocks',
    [step(4, b, 14, 4, 2, ceil=True)[0] for b in B],
    'trace rates 1/8, 1/4',
    [step(b0, 5, 14, 2, 2)[0] for b0 in (3, 2)],
    'mu .47',
    [step(4, b, 14, 2, 2, mu=0.47)[0] for b in B],
)
lg = [step(4, b, 15, 2, 2, ceil=True)[0] for b in B]
print(
    'trace rows of 2^15, whole blocks',
    lg,
    'share of the premium',
    [round((x - C) / (y - C), 2) for x, y in zip(lg, ic)],
    'break-even',
    R((x - C) / 2 / 0.6 for x in lg),
)


# what the model leaves out: selecting cap entries (2^j - 1 products per point), and ring switching over 19 variables
def sel(t, d):
    c = min(range(d + 1), key=lambda c: 2**c - 1 + t * (d - c))
    return t * (2**c - 1)


sp = [2 * (sel(67, 18) + 2 * sel(t, 13 + b)) for t, b in zip(T, B)]
print(
    'cap selection, products',
    sp,
    'at mu',
    R(mu * x for x in sp),
    'in sums of eight, at 0.01',
    R(0.01 * x for x in sp),
    'ring switch',
    round(128 + (2 * 19 + 2) * 256 * mu),
)
both = lambda lk, **k: [
    step(4, b, lk, 2, 2, extra=340 + 0.01 * (sel(67, lk + 4) + 2 * sel(t, 13 + b)), **k)[0] for t, b in zip(T, B)
]
print(
    'ring switch and selection',
    both(14),
    'whole blocks',
    both(14, ceil=True),
    'rows of 2^15',
    both(15, ceil=True),
    'limits',
    [round(32 * 2**lk * 256 / 14000) for lk in (14, 15)],
    'fold bits, 64 trace rows',
    [math.floor(256 - L(32 * mca(4, 14) + 16 * mca(b, 13))) for b in B],
)
o = [step(4, b, 14, 1, 2, ceil=True)[0] for b in B]
print(
    'one set in each proof, whole blocks', o, 'premium', [x - C for x in o], 'break-even', R((x - C) / 0.6 for x in o)
)
# overflow of a row of 2^13 - 1 uniform values: one partition of two full rows, and Poisson loads after many rounds
K = 2**13
tail = lambda s: L(sum(math.exp(j * math.log(s) - s - math.lgamma(j + 1)) for j in range(K, 2 * K)))
print(
    'overflow, two full rows',
    round(1 - math.comb(2 * K - 2, K - 1) / 2 ** (2 * K - 2), 3),
    'log2 at mean load 7500, 7000',
    [round(tail(s), 1) for s in (7500, 7000)],
)
# times: us a unit over GF(2^192) at rate 1/16 for 2^12 and 2^15 calls, with the share spent on field elements (all
# phases but trace, commit0, grind and open), and the ratio of product times 1.72
# (../../short-proofs/blake3-leaf-proof/rates/rates.out); ms outside the circuit (prover/times.out)
wide = [round(u * (1 + s * (f - 1))) for u, s in ((49.7, 0.46), (64.5, 0.44)) for f in (4 / 3, 1.72)]
print('us a unit over GF(2^256)', wide)
U = (min(wide), max(wide))
two = (94, 50, 28)
take = (89, 46, 27)
one = (17.5, 9.0, 4.8)
print(
    'inner step, s',
    [[round(x * u / 1e6 + w / 1e3, 2) for u in U] for x, w in zip(ic, two)],
    'taking over two',
    [[round(x * u / 1e6 + (w + 2 * k) / 1e3, 2) for u in U] for x, w, k in zip(ic, two, take)],
    'one slot, ms',
    [[round(x * u / 1e3 + w) for u in U] for x, w in zip(sl, one)],
)
