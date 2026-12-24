# Lower bounds on healing exposed nullifiers at 100 and 50,000 transactions per second, and random tests of the
# inequalities behind them.
# 'lookup' is Theorem 1, 'sharp' its form with the binary entropy of rho, 'labels' Theorem 2(a). README.md explains the
# other names.
import math, random
from math import log2, log, comb, ceil, e as E_

H2 = lambda p: 0 if p <= 0 or p >= 1 else -p * log2(p) - (1 - p) * log2(1 - p)
phi = lambda x: 1.0 if x == 0 else x * log(x) - x + 1
cf = lambda t: phi(t) / log(2)


def d(a, b):
    return (a * log2(a / b) if a > 0 else 0) + ((1 - a) * log2((1 - a) / (1 - b)) if a < 1 else 0)


n = (15000 * 4096, 7500000 * 4096)
ls = (35, 44)
w = 768


def rhs(T, N, b, eps, eta, sharp=False):
    best = -9e9
    for k in range(1, 400):
        t = 2 ** (-k / 8)
        rho = 1 - eps - eta / t
        if rho <= 0:
            continue
        v = T * (rho * log2(cf(t) * rho * N / b) - (H2(max(rho, 0.5)) if sharp else 1))
        best = max(best, v)
    return best


def probes(T, N, l, P, eps, eta, sharp=False):
    t = 1
    while t * l + 1 < rhs(T, N, t * w + P, eps, eta, sharp):
        t += 1
    return t


z = 2.0**-128
print(
    'n', n, [round(log2(x), 2) for x in n], 'N one year', [102 * x for x in n], 'memory bytes', [2**l * 96 for l in ls]
)
for sh in (False, True):
    for x, l in zip(n, ls):
        print(
            'statistical, sharp',
            sh,
            'reads, table 0/5MB/50MB',
            [probes(51, 102 * x, l, P, z, z, sh) for P in (0, 4e7, 4e8)],
            'log cells for 7 reads',
            round((rhs(51, 102 * x, 7 * w, z, z, sh) - 1) / 7, 1),
        )
print(
    '25 reads: bits per version, bits asked, bits sent',
    round(rhs(51, 102 * n[0], 25 * w, z, z) / 51, 1),
    round(rhs(51, 102 * n[0], 25 * w, z, z)),
    25 * 35,
)
print('local builder, D=51, p=2^-35: right side of Theorem 7', f'{comb(51,2)*2.0**-35:.1e}')
# random-oracle model (Theorem 5); the query counts q1, qB and qR are assumed
q1 = 2**17
for x, l in zip(n, ls):
    qB = 2**47 + 102 * x * 2**11
    qR = 2**20
    print(
        'log qB',
        round(log2(qB), 2),
        'sampling',
        round(log2(102 * x * 2**11), 2),
        'Q(xi=2^-10)',
        round(log2(4 * 12 * q1 * (2 * qB + qR) * 2**11), 2),
        'Q(xi=2^-20)',
        round(log2(4 * 22 * q1 * (2 * qB + qR) * 2**21), 2),
    )
    for xi in (2**-10, 2**-20):
        print(
            '  xi',
            xi,
            'reads',
            [probes(51, 51 * x, l, P, xi, xi) for P in (0, 4e7, 4e8)],
            'sharp',
            [probes(51, 51 * x, l, P, xi, xi, True) for P in (0, 4e7, 4e8)],
        )
    for yrs in (1, 10):
        T = 51 * yrs
        q = 1
        while 1024 + q * 512 + 1 < rhs(T, T * x, q * 832 + 1, 2**-10, 2**-10):
            q += 1
        print('  hash calls years', yrs, q)
# fastest healing on the budget of routed nullifiers, with T = floor(age/h) only; minh() below also tries the ceiling
for x, a, L in zip(n, (170, 232), (116, 161)):
    b = 280000
    for name, f in (
        ('lookup', lambda T, N: a + 1 >= rhs(T, N, b, z, z)),
        ('sharp', lambda T, N: a + 1 >= rhs(T, N, b, z, z, True)),
        ('labels', lambda T, N: a >= T * log2(N * 128 / b)),
    ):
        bad = [h for h in range(1, 253) if not f(252 // h, x * h * (252 // h))]
        print('min h (floors only)', name, max(bad) + 1, 'max T', 252 // (max(bad) + 1))
    l = log2(1.44 * x / b) - 1
    for dd in (0, 1, 3, 7):
        W, K = L / l, (a + 1) / l / (dd + 1)
        print(
            '  published bits l',
            round(l, 1),
            'w0,r0',
            round(W, 1),
            round(K, 1),
            'D',
            dd,
            'log2 bound',
            round(1.43 / log(2) + W * log2(1 + K / W) + K * log2(1 + W / K), 1),
            'E\'',
            ceil(252 / (2 * dd + 1)),
        )
print('published-bits bound and binomial count at (5,7)', round(math.exp(1.43) * 12**12 / (5**5 * 7**7)), comb(12, 5))
print('key bits/y', 51 * 128, [round(51 * (15 / 16 * (log2(x) - 6) - 1)) for x in n])
for T, le in ((1, 1), (1, 10), (1, 20), (51, 20), (51, 128)):
    g = log2(log2(E_ * T) + le)
    print(
        'bitmap gap T',
        T,
        'eps 2^-',
        le,
        'to lookup',
        round(g + 1 - log2(1 / log(2)), 2),
        'to labels',
        round(g - log2(le), 3),
    )
for ep in (2, 2.75):
    print('window GB', ep, [[round(x * ep * k / 8e9, 2) for x in n] for k in (20, 128, 256)])
print('window GB with nine 32-byte values per transaction, 2 epochs', [round(x / 2 * 2 * 9 * 32 / 1e9, 1) for x in n])
print('unlinked queries MB/epoch at eps+delta = 1/2', [round(x * d(z, 0.5) / 8e6, 1) for x in n])
print('c(1/2)', cf(0.5), 'life+lag', (512 + 3072) / 4096)
# pointwise tests
random.seed(1)
bad = 0
for _ in range(200000):
    m = random.randint(2, 7)
    r = lambda: [random.random() ** random.choice((1, 4, 12)) * (random.random() > 0.2) + 1e-12 for _ in range(m)]
    nu, F, G = [[y / sum(v) for y in v] for v in (r(), r(), r())]
    f = [a / b for a, b in zip(F, nu)]
    g = [a / b for a, b in zip(G, nu)]
    t = random.random()
    al = sum(a * log2(b) for a, b in zip(F, f))
    be = sum(a * log2(b) for a, b in zip(G, g))
    ip = sum(a * b for a, b in zip(F, g))
    FZ = sum(a for a, b in zip(F, g) if b < t)
    ww = max(0, 1 - ip / t)
    if ww > FZ + 1e-9 or (ww > 1e-9 and al < ww * log2(cf(t) / be) - H2(FZ) - 1e-7):
        bad += 1
    if be < sum(a * phi(b) for a, b in zip(F, g)) / log(2) / max(f) - 1e-7:
        bad += 1
print('pointwise violations', bad)
# bitmap protocols against the sharp form and the label bound
m1 = m2 = 9e9
for ln in range(0, 30, 3):
    for l in range(0, 40):
        for s in range(0, 24):
            for T in (1, 8, 64):
                if l + s == 0:
                    continue
                N = 2**ln
                p = -math.expm1(N * math.log1p(-(2.0 ** -(l + s))))
                eps = -math.expm1(T * math.log1p(-p)) if p < 1 else 1
                rho = 1 - eps
                if rho < 1e-3 or p < 1e-15:
                    continue
                b = T * 2**s * H2(p)
                m1 = min(m1, (T * l + H2(eps)) / T - (rho * log2(rho * N * T / b / log(2)) - H2(max(rho, 0.5))))
                m2 = min(m2, b / (N * T * 2.0**-l * log2(1 / eps)))
print('bitmap: min slack sharp form', round(m1, 3), 'min ratio to the label bound', round(m2, 3))
# harmonic sums of the published-bits bound
ok = True
for p in [i / 50 for i in range(1, 50)]:
    for s in range(1, 300):
        ok &= sum(1 / k for k in range(s + 1, int(s / p) + 1)) <= log(1 / p) + 1e-12
Hs = 0
for Ep in range(1, 100000):
    Hs += 1 / Ep
    ok &= (Ep + 1) * (Hs - 1) - (Ep - 1) >= Ep * (log(Ep) - 1.43)
print('harmonic ok', ok)
# routed budget from the binomial schedule
Nd = []


def block(a, w_, k):
    if w_ == 0 or k == 0:
        return
    l = comb(w_ - 1 + k, k)
    Nd.append((a, a + l))
    block(a, w_ - 1, k)
    block(a + l, w_, k - 1)


block(0, 4, 5)
for x in n:
    pl = lambda s: math.floor(log2(x * s / 64))
    er = pl(126)
    print(
        'routed budget a',
        2 * er + sum(pl(s) for s in (56, 35, 20, 10, 4)),
        'Lambda',
        max(sum(pl(b - a_) for a_, b in Nd if a_ <= e < b) for e in range(126)) + er,
    )
for x, D in zip(n, (20, 26)):  # an answer: the matching 23-byte keys and two paths of 64 bytes per level
    k = 126 * x / 2 ** math.floor(log2(126 * x / 64))
    print(
        'routed answer kB: 64 keys',
        round((64 * 23 + 128 * D) / 1e3, 1),
        'largest table,',
        round(k),
        'keys',
        round((k * 23 + 128 * D) / 1e3, 1),
    )
print(
    'reads at 2^-256', [[probes(51, 102 * x, l, P, 2.0**-256, 2.0**-256) for P in (0, 4e7, 4e8)] for x, l in zip(n, ls)]
)


# batches, address lengths, both choices of families, adaptive reader
def batch(x, l, u):
    lo, hi = 1e-9, 60
    for _ in range(70):
        mid = (lo + hi) / 2
        if mid * l + 1 >= rhs(51, 102 * x, u * mid * w, z, z):
            hi = mid
        else:
            lo = mid
    return round(hi, 2)


for x, l in zip(n, ls):
    print('batch u=1,1e3,block,1e6,1e7,epoch', [batch(x, l, u) for u in (1, 1e3, x / 4096, 1e6, 1e7, x)])
print('whole-period reader, cells per note-year at u=n: 16 B labels', 102 * 128 / w)
for x, l in zip(n, ls):
    s = l - log2(4096 / 96)
    t = 1
    while t * s + 1 < rhs(51, 102 * x, t * 4096 * 8, z, z):
        t += 1
    print('32x memory', probes(51, 102 * x, l + 5, 0, z, z), '4 KB cells', t)


def minh(x, age, f):
    bad = [0]
    for h in range(1, age + 1):
        T = -(-age // h)
        if any(not f(T_, x * m * T_, x * T_) for T_, m in ((age // h, h), (T, age - h * (T - 1)))):
            bad.append(h)
    return max(bad) + 1


b = 280000
xi = 2**-10
for x, a0, l in zip(n, (170, 232), ls):
    for a in (a0, round(7 * log2(2**l * 96 / 5000)), 448):
        for age in (250, 251, 252):
            print(
                'a',
                a,
                'age',
                age,
                'min h: lookup, sharp, labels 2^-128, labels 2^-256, oracle',
                [
                    minh(x, age, f)
                    for f in (
                        lambda T, N, N1: a + 1 >= rhs(T, N, b, z, z),
                        lambda T, N, N1: a + 1 >= rhs(T, N, b, z, z, True),
                        lambda T, N, N1: a >= T * log2(N * 128 / b),
                        lambda T, N, N1: a >= T * log2(N * 256 / b),
                        lambda T, N, N1: a + 1 >= rhs(T, N1, b, xi, xi),
                    )
                ],
            )
# the seven answers at their mean sizes, with paths of full length
for x, a, D in zip(n, (170, 232), (20, 26)):
    bb = 8 * sum(s * x / 2 ** math.floor(log2(s * x / 64)) * 23 + 128 * D for s in (126, 126, 56, 35, 20, 10, 4))
    print(
        'seven routed answers kB',
        round(bb / 8e3, 1),
        'min h at that download: lookup, labels, oracle',
        [
            minh(x, 252, f)
            for f in (
                lambda T, N, N1: a + 1 >= rhs(T, N, bb, z, z),
                lambda T, N, N1: a >= T * log2(N * 128 / bb),
                lambda T, N, N1: a + 1 >= rhs(T, N1, bb, xi, xi),
            )
        ],
    )
# seeded wallets, Lemma 2(c): errors grow by N q 2^-k for k-bit seeds; q is qB over the note's life
for x, a, l in zip(n, (170, 232), ls):
    lg = lambda age, k: log2(age * x) + log2(age / 102 * (2**47 + 102 * x * 2**11)) - k
    e1, e2 = 2 ** lg(102, 128), 2 ** lg(252, 128)
    print(
        'seeded: log2 N',
        round(log2(102 * x), 1),
        'log2 error, one year: 256-bit seeds',
        round(lg(102, 256), 1),
        '128-bit',
        round(lg(102, 128), 1),
        '252 epochs: 128-bit',
        round(lg(252, 128), 1),
    )
    print(
        '  128-bit seeds: reads',
        [probes(51, 102 * x, l, P, e1, e1) for P in (0, 4e7, 4e8)],
        'min h: lookup',
        minh(x, 252, lambda T, N, N1: a + 1 >= rhs(T, N, b, e2, e2)),
        'labels',
        minh(x, 252, lambda T, N, N1: a >= T * log2(N * d(e2, 1 - e2) / b)),
    )
print(
    'label-lookup model: h for 7 reads',
    min(h for h in range(1, 253) if 7 * h >= 252),
    'reads at age 102, h=2',
    -(-102 // 2),
)


# nn entries per tile, L prefixes, S block values; binomial bucket by recurrence
def adaptive(nn, L, S, T, le):
    mu = nn / L
    lp = [nn * math.log1p(-1 / L)]
    for B in range(int(mu + 60 * mu**0.5 + 300)):
        lp.append(lp[-1] + log((nn - B) / (B + 1)) - log(L - 1))
    p = [-math.expm1(B * math.log1p(-1 / S)) for B in range(len(lp))]
    HB = -sum(math.exp(y) * y for y in lp) / log(2)
    xx = sum(math.exp(y) * H2(q) / (1 - q) for y, q in zip(lp, p))
    J = 1
    while True:
        v = [y + J * log(q) for y, q in zip(lp, p) if q > 0]
        m = max(v)
        if (m + log(sum(math.exp(y - m) for y in v))) / log(2) + log2(T) <= -le:
            break
        J += 1
    bb = HB + S * xx
    g = xx + log2(bb / mu)
    return dict(
        mu=round(mu),
        a=round(T * (log2(L) + xx), 1),
        b=round(T * bb),
        g=round(g, 2),
        above_lookup=round(g + 1 - log2(1 / log(2)), 2),
        above_sharp=round(g - log2(1 / log(2)), 2),
        below_labels=round(log2(le) - g, 2),
        rounds=J,
        version_bytes=ceil((log2(L) + J * log2(S)) / 8),
        maps_per_version=round(sum(math.exp(y) / (1 - q) for y, q in zip(lp, p)), 2),
    )


for x, k in zip(n, (29, 38)):
    for s in (10, 13, 16):
        for le in (128, 256):
            print('adaptive', s, le, adaptive(x, 2 ** (k - s), 2**s, 51, le))
for x, h, T in zip(n, (28, 32), (9, 8)):
    print(
        'adaptive tiles h',
        h,
        adaptive(x * h, round(x * h / 6000), 60000, T, 128),
        'one more tile needs a >',
        round((T + 1) * (log2(x * 252 / b) + 2.8)),
    )
print('adaptive tiles, prefix bits', [round(log2(x * h / 6000), 1) for x, h in zip(n, (28, 32))])
for x, h, T in zip(n, (32, 36), (9, 8)):
    print(
        'adaptive tiles on a fixed grid h',
        h,
        'tiles met',
        -(-251 // h) + 1,
        adaptive(x * h, round(x * h / 6000), 60000, T, 128),
    )
print(
    'filter with confirmation GB/epoch at 2^-20',
    [round(x * log2(E_ * 2**20) / 8e9, 3) for x in n],
    'bound at 2^-19',
    [round(x * 19 / 8e9, 3) for x in n],
)
for yrs, q in ((252 / 102, 2**17), (10, 2**20)):
    print(
        'Q, years',
        round(yrs, 2),
        [round(log2(48 * q * (2 * yrs * (2**47 + 102 * x * 2**11) + 2**20) * 2**11), 1) for x in n],
    )
print('epochs a year', round(365.25 * 86400 / 307200, 1))
print('routed healing', 126 + 3, 'lag', 3072 / 4096, 'life at 2 epochs', 2 - 3072 / 4096)
print(
    'published string bytes at 2^30 known strings, classical and quantum search',
    ceil((128 + 30) / 8),
    ceil((256 + 30) / 8),
)
# pointwise test of the unlinked-query bound: mixtures of transcripts
bad = 0
for _ in range(50000):
    m = random.randint(2, 6)
    r = lambda k: [random.random() ** random.choice((1, 4, 12)) + 1e-12 for _ in range(k)]
    nm = lambda v: [y / sum(v) for y in v]
    nu = nm(r(m))
    P = nm(r(3))
    p0 = eta = dl = be = 0
    for pr in P:
        lam = random.random() ** 3
        F = [(1 - lam) * a + lam * c for a, c in zip(nu, nm(r(m)))]
        G = nm(r(m))
        A = [random.choice((0, 1, random.random())) for _ in range(m)]
        p0 += pr * sum(a * c for a, c in zip(F, A))
        eta += pr * sum(a * c * g / v for a, c, g, v in zip(F, A, G, nu))
        dl += pr * sum(max(a - v, 0) for a, v in zip(F, nu))
        be += pr * sum(g * log2(g / v) for g, v in zip(G, nu))
    if eta < p0 - dl < 1 - 1e-9 and be < d(eta, p0 - dl) - 1e-7:
        bad += 1
print('unlinked-query violations', bad)
