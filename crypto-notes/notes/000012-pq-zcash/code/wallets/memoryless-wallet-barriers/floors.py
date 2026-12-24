# Numerical values of the delivery, lookup and joint-signing floors; standard library only
import math

lg = math.log2
h = lambda x: 0 if x <= 0 or x >= 1 else -x * lg(x) - (1 - x) * lg(1 - x)
hb = lambda x: h(min(x, 0.5))


def d(a, b):
    s = 0
    if a > 0:
        s += a * lg(a / b)
    if a < 1:
        s += (1 - a) * lg((1 - a) / (1 - b))
    return s


for tps in (100, 50000):
    N = tps * 86400
    n = 2 * tps * 75 * 4096
    # placements: eps=2^-80, l=4, errors 2^-40, occupancy 16; least t
    k = 16
    l = 4
    lo, hi = 1, N
    f = lambda t: 2 * t * k / N >= 1 - 3 * 2**-40 - math.sqrt(2 * 2**-80 * t * l)
    while lo < hi:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m + 1
    print(
        tps,
        'N/day',
        N,
        't',
        lo,
        't*kappa/N',
        lo * k / N,
        'n',
        n,
        'unspent MB',
        (n - 1) * lg(math.e) / 8e6,
        '40-bit GB',
        n * d(1, 2**-40) / 8e9,
        'OT B',
        [round(0.72 * (n - 1) / L**2 / 8, 1) for L in (128, 308)],
        'scan GB (ML-KEM-512, 768, 1024)',
        [(216 + ct) * N / 1e9 for ct in (768, 1088, 1568)],
        'bits lost per day of history',
        round(lg(N), 1),
    )
print('pinsker', math.sqrt(0.72 * math.log(2) / 2), 'residue', 128 * lg(0.75), 308 * lg(0.75))
print(
    'lookup q=2^20,l=1: kernel',
    lg(1 / (2 * 2**20)),
    'resample J=2^30',
    1 - 2**20 / (2**30 + 1) - 2**-20 - (2**30 + 1) * 2**-64,
)
# fixed probes: largest alpha that forces b>=2^20, at key privacy 2^(48-lambda)
for le in (48 - 128, 48 - 256):
    best = None
    for a in range(0, 260):
        s = math.sqrt(2.0 ** (le + a))
        v = max(m * (1 - hb(2 * 2**-40 + m * s)) for m in [int(2 ** (20 + i / 50)) for i in range(0, 501)])
        if v >= 2**20:
            best = a
    print('fixed probes eps 2^', le, 'alpha max', best)
for e in (128, 256):
    print('entropy bits per send', e - 1, 'additive', 2 * lg(1 / (1 - 2**-8 - 0.5)))
print('two filters, bits per entry at s=2^-10:', round(10 + 40 * 2**-10, 2))
print('cascade', [round(lg(1 / (1 - a)) / a, 3) for a in (0.5, 0.25, 1 / 64)])
print('colour pi', [(g, q, (g / q - 1) / (g - 1)) for g, q in ((16, 4), (64, 8), (2**20, 8))])
print('joint (m, pair items, touches)', [(m, m * (m - 1) // 2, 2 * m - 1) for m in (2, 3, 7, 16, 64)])
for L in (32, 800, 899, 1184, 1283, 1568, 1667):
    print('helper', L, [(lam, w, int(8 * L // (lam - w))) for lam in (128, 256) for w in (0, 30)])
print('helper 2-of-3,3-of-5 bits', [round(j * d(1, 2.0**-e)) for e in (128, 256) for j in (2, 3)])
print('blind cancel k=100 sigma=4 N=2^40', lg(4950 * (2**-80 + 2**40 * 2**-128 + 4 / (2**40 + 1))))
print(
    'unspent bound over its cascade limit',
    [(e, round((1 - e - e * math.log(1 / e)) / (1 - e), 4)) for e in (0.5, 0.1, 2**-10, 2**-40)],
)
print('residue after amplification', lg(128) + 128 * lg(0.75), lg(308) + 308 * lg(0.75))
for tps in (100, 50000):
    t = tps * 75 * 4096
    print(tps, 'one owner per transaction: MB', t * lg(math.e) / 8e6, 'GB at 40 bits', t * 5 / 1e9)
print('bits naming six probes of 2^30 cells', 6 * 30 - lg(720), 'five', 150 - lg(120))


# fixed probes: the longest time 2^T at which b>=2^20 is still forced, with key privacy 2^(T-lambda)
def forced(le, a):
    s = math.sqrt(2.0 ** (le + a))
    return max(m * (1 - hb(2 * 2**-40 + m * s)) for m in [int(2 ** (20 + i / 50)) for i in range(0, 501)]) >= 2**20


for lam, a in ((128, 30), (256, 150 - lg(120))):
    print(
        'fixed probes lambda',
        lam,
        'alpha',
        round(a, 1),
        'time max 2^',
        max(T for T in range(100) if forced(T - lam, a)),
    )
print('runs of Gen to sample the advice, m=2^20 alpha=30: 2^', lg(2**20 * 2 ** (30 + 1)))
bits = [lg(3 * 8 * 1616 * tps * 86400) for tps in (100, 50000)]
print(
    'three readings of a board, log2 bits',
    [round(x, 2) for x in bits],
    'steps per bit at 2^48',
    round(2 ** (48 - bits[1]), 2),
)
# mean download of an unspent note with small errors, against the bound at eta = theta = 0
for e in (2**-40, 2**-10):
    be = 1 - 2**-40
    mu = 2 ** (-h(be) / be)
    print(
        'unspent bound at eta+theta=2^-40, eps=2^%d: relative loss %.1e'
        % (lg(e), 1 - be * (mu - e - e * math.log(mu / e)) / (1 - e - e * math.log(1 / e)))
    )
# oblivious transfer: errors at the first cap, then the larger cap at a mean of 4 bits per entry for a spent note,
# with k = 2^kappa notes per position, errors 2^-40 and at most 256 bits per entry in any session
print('OT error lambda^2 2^-40, log2', [round(2 * lg(L) - 40, 2) for L in (128, 308)])
lam, kappa, e = 128, 6, 2**-40
k = 2**kappa
for tps in (100, 50000):
    n = 2 * tps * 75 * 4096
    mean = (4 * n + k * e * 256 * n) / (1 - e)
    zeta = kappa - (mean + kappa + 1) / (n - 1)
    copies = math.ceil(lam / ((zeta / (kappa + 2)) ** 2 / 2 - math.exp(-lam / 2)))
    e1 = k * e / (1 - e)
    print(
        tps,
        'OT larger cap: MB',
        4 * n / 8e6,
        'accepted sessions',
        copies,
        'log2 sessions, mean',
        round(lg(copies * k / (1 - e)), 2),
        'most',
        round(lg(copies * k * lam), 2),
        'log2 error',
        round(lg(copies * e1), 2),
        'log2 advantage beside theta',
        round(lg(2 * copies * (e1 + e)), 2),
    )
