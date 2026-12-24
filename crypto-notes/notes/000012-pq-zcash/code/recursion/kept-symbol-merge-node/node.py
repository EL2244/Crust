# The node of Proposition 17: its sizes, its round errors and the bound of Theorem 1 with Proposition 16.
# Open mode, 64-byte digests (K = 1), tops with their bodies (kappa = 0), Q = T. Bits are rounded down to a tenth.
from math import ceil, comb, exp, floor, log2

ROW, GATES, DEG, RBAR = 1621, 196, 4, 135  # row length, gates, their degree, degree of the multipliers
SIDES, BITROWS, CALLS = (64, 102), 6400, 1536  # one slot: its grid, bit rows and hash calls
ELL, OPEN, SUBROOTS, STEPS = 20480, 32, 40, 9  # columns, opened columns, subroots, steps of a path
GRIND = (10, 10, 10, 10, 10, 18)
FIELD, W, LINK = 2.0**128, 2.0**255, 2.0**256  # |K|; work factor of collisions of h; link values
THETA = ROW + 3 * RBAR - 1

# Sizes, by the rule of Part 1 of merging-cutting-proofs-instance: subroots; g; P1; P2; J and v; g'.
coeffs = lambda side: (DEG + 1) * (side - 1) + 1
messages = [
    64 * SUBROOTS,
    8 * (ROW + RBAR),
    2 * 16 * coeffs(SIDES[0]),
    2 * 16 * coeffs(SIDES[1]),
    2 * 16 * (2 * GATES - 1 + ROW),
    2 * (ROW + 127 + 4),
]
string = lambda n: ceil((n + 8) / 136)
calls = [ceil(messages[0] / 128)] + [string(n) for n in messages[1:-1]] + [ceil(messages[-1] / 128)]
column = 2 * BITROWS // 8
check = sum(calls) + OPEN * (string(column) + STEPS)
body = sum(messages) + OPEN * (column + 64 * STEPS)
k = ceil(body / 16)
print('message bytes', messages, 'calls', calls, '| Check', check, 'calls, room', CALLS)
print('body', body, 'bytes, k =', k, '| bilinear point', 16 * 2 * ceil(k**0.5), 'bytes')
stub = 6 * 64 + sum(ceil((g + 6) / 8) for g in GRIND)  # a nonce has g + 6 bits
print(
    'stub',
    stub,
    'bytes; with two symbols',
    stub + 32,
    '| cut: input, stub, derived values, symbol',
    64 + stub + 32 + 16,
)

err = [
    (RBAR + 1) * 63 - log2(comb(ELL, ROW + 2 * RBAR + 1)) + log2(comb(THETA - RBAR, ROW + RBAR)),
    128 - log2(3),
    128 - log2(coeffs(SIDES[0]) - 1),
    128 - log2(coeffs(SIDES[1]) - 1),
    128 - log2(max(2 * GATES - 2, ROW + 16 * RBAR)),
    OPEN * log2(ELL / THETA),
]
print('round errors, bits', ['%.1f' % e for e in err], 'grinding', GRIND)

# Proposition 16
M1, Mi = 4 * ELL, 8 * 5 - 1
cY, cN = 1 + M1, 2 + M1 + 5 * Mi
symbols = column // 2
# for each row, linear conditions on the denominator's RBAR + 1 coefficients
checks = THETA + 1 - ROW - RBAR
# products in E: find the columns that fit; syndromes; kernel; interpolation
tE = symbols * (
    ELL * (RBAR + 1 + 128) + (checks + RBAR + 1) * (THETA + 1) + checks * (RBAR + 1) ** 2 + (THETA + 1) ** 2
)
# per query; exp(-M1/8) is below 2^-14000
epsN = 4 * sum(2.0 ** (-e - g) for e, g in zip(err, GRIND))
print('c_Y', cY, 'c_N', cN, 'log t_E %.1f' % log2(tE), 'log eps_N/Q %.1f' % log2(epsN))
tY = lambda T: M1 * T * 2.0 ** -GRIND[0] * (T + tE)
tB = lambda T: tY(T) + T * T * (2.0 ** -GRIND[0] + Mi * sum(2.0**-g for g in GRIND[1:]))


# Lemma 8: nu, decoding time (elimination, doubled for roots and tests), delta, kappa
def univariate(al, eta):
    nu = ceil((1 + eta) * k / al**2)
    lam = ceil(1 / ((1 - 5 * eta / 16) ** 2 * (1 + eta) - 1))
    return nu, 2 * (nu * lam * (lam + 1) / 2) ** 3, exp(-(eta**2) * al * nu / 32), 8 * nu / eta


# Lemma 9, doubled passes - 1 times; 32 steps per triple; the last term of nu is below 1 for T > 2^40
def bilinear(al, passes):
    L, lin = (7 if al <= 0.01 else 20) / al, (1.4 * k) ** 3
    nu, dec = (7 * k + 1205) / al + 1.4 * k + 241 + 2**17 + 1, (1.4 * k + 241) * L**3 * 32 / 6 + (
        18 / al + L**3 * 2.0**-154
    ) * lin
    de, ka = min(1, 2.0**-133 + 2.0 ** (-k / 47) + k * L**3 / FIELD), 8200 / al
    for _ in range(passes - 1):
        nu, dec, de, ka = 2 * nu, 2 * dec, de * de, (1 + 2 * de) * ka
    return nu, dec, de, ka


def terms(T, D, b, C, reader, leaves):
    nu, dec, de, ka = reader
    Qg = T * 2.0 ** -GRIND[-1]
    G = nu * Qg * T + D * dec
    if leaves:  # Corollary 11
        t = T + (cN + b * cY) * G + Qg * T + 2 * tB(T) + b * tY(T)
    else:
        t = T + (cN + (1 + cN) * b * cY) * G + Qg * T + 2 * tB(T) + (1 + cN) * b * tY(T)
    return dict(
        solver=C * 8 * t / W, symbol=C * Qg * ka / FIELD, rounds=C * T * epsN, reader=C * D * de, link=3 * T * T / LINK
    )


def reach(bound, level):
    lo, hi = 0.0, 200.0
    if bound(1.0) > level:
        return 0.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) <= level else (lo, mid)
    return lo


# count form without descent; the threshold alpha = y / D and the reader are optimized
def best(kind, D, b, leaves, level):
    out = (0.0,)
    for y in [i / 20 for i in range(2, 20)]:
        for p in ((0.3, 0.4, 0.5, 0.6, 0.7, 0.84) if kind == 'univariate' else (1, 2, 3)):
            r = univariate(y / D, p) if kind == 'univariate' else bilinear(y / D, p)
            x = reach(lambda T: sum(terms(T, D, b, 1 / (1 - y), r, leaves).values()), level)
            if x > out[0]:
                out = (x, y, p, r[0], max(terms(2**x, D, b, 1 / (1 - y), r, leaves).items(), key=lambda z: z[1])[0])
    return out


tenth = lambda x: '%.1f' % (floor(10 * x) / 10)
print(
    '\nextracting, symbol, symbols on leaves | D | bits at error 1/2 (D alpha, eta or readers run, log nu, largest term) | bits at 2^-20'
)
for name, merges, named, b in (
    ('one leaf, depth 20', 19, 1, 1),
    ('one leaf, depth 1000', 999, 1, 1),
    ('4096 leaves', 4094, 4096, 2),
    ('2^20 leaves', 2**20 - 2, 2**20, 2),
):
    for kind in ('univariate', 'bilinear'):
        for leaves in (True, False):
            D = merges + leaves * named
            h, l = best(kind, D, b, leaves, 0.5), best(kind, D, b, leaves, 2.0**-20)
            print(
                name,
                kind,
                leaves,
                '|',
                D,
                '|',
                tenth(h[0]),
                '(%.2f, %s, %.1f, %s)' % (h[1], 2 ** (h[2] - 1) if kind == 'bilinear' else h[2], log2(h[3]), h[4]),
                '|',
                tenth(l[0]),
            )


def nesting(T, d):  # Proposition 13, one leaf
    O = lambda j: float(cY) ** (d - 1 - j) * tY(T)
    return 8 * (T + cN * O(0) + cN * sum(O(j) for j in range(1, d)) + 2 * tB(T)) / W + T * epsN + 3 * T * T / LINK


print(
    '\nnesting, one leaf: depth, bits at error 1/2:',
    ', '.join('%d %s' % (d, tenth(reach(lambda T: nesting(T, d), 0.5))) for d in (1, 2, 3, 5, 10, 12, 14)),
)

# Keyed mode. The first half of check (6) sums psi'[j,i1] psi''[j,i2] z_p^j f[i1,i2](p) over p, j, i1, i2, now all in
# the witness; we count j >= 1.
# A row with F entries f and m entries of each other kind holds at most F^(2/3) m such terms (Shearer's lemma).
most = max(F ** (2 / 3) * (ROW - F) / 3 for F in range(1, ROW))
print(
    '\nkeyed mode: terms of degree 4 in check (6) per child',
    OPEN * RBAR * symbols,
    '| at most',
    ceil(most),
    'per wide row, so',
    ceil(OPEN * RBAR * symbols / most),
    'wide rows of 128 bit rows | terms added by one more wide row in each slot',
    OPEN * RBAR * 2 * 128 // 16,
)


# Large D (Section E): count form with descent depth phi and b = f = 2, so that D chi = y.
# The last term of Lemma 9's nu is kept. D = 2Q' adds the error exp(-Q'/3).
def large(T, D, phi, y, kind, p, leaves):
    al = y / D
    for _ in range(30 if phi else 0):
        al = (y * (1 - al) / D) ** (1 / (phi + 1))
    if kind == 'univariate':
        nu, dec, de, ka = univariate(al, p)
    elif al > 1 / 3:
        return dict(none=1.0)
    else:
        nu, dec, de, ka = bilinear(al, p)
        nu += 2 ** (p - 1) * 130 * ((7 if al <= 0.01 else 20) / al * 1.4 * k) ** 3 / (al**2 * FIELD * T)
    Qg, levels = T * 2.0 ** -GRIND[-1], range(phi + 1)
    G = sum(cY**i * (2**i * nu * Qg * T + D * dec) + (i > 0) * (2 * cY) ** i * tY(T) for i in levels)
    N = 1 + sum((phi - m + 1) * 2**m for m in levels[1:])
    if leaves:  # Corollary 11, phi = 0
        t = T + (cN + 2 * cY) * G + Qg * T + 2 * tB(T) + 2 * tY(T)
    else:
        t = T + ((1 + (phi > 0)) * cN + (1 + cN) * 2 * cY) * G + Qg * T + (N + 1) * tB(T) + (1 + cN) * 2 * tY(T)
    C = 1 / (1 - y)
    return dict(
        solver=C * 8 * t / W,
        symbol=C * Qg * ka / FIELD * (2 ** (phi + 1) - 1),
        rounds=C * N * T * epsN,
        reader=C * (phi + 1) * D * de,
        link=3 * T * T / LINK,
        count=exp(-Qg / 3),
    )


def best_large(D, phi, kind, leaves, level, only=None):
    out = (0.0, 0, 0, 'none')
    for y in [i / 20 for i in range(1, 20)]:
        for p in ((0.3, 0.4, 0.5, 0.6, 0.7, 0.84) if kind == 'univariate' else range(1, 15)):
            f = lambda x: large(2.0**x, D(2.0**x), phi, y, kind, p, leaves)
            size = lambda x: f(x)[only] if only else sum(f(x).values())
            lo, hi = 30.0, 120.0
            if size(lo) > level:
                continue
            for _ in range(20):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if size(mid) <= level else (lo, mid)
            if lo > out[0]:
                out = (lo, y, p if kind == 'univariate' else 2 ** (p - 1), max(f(lo), key=f(lo).get))
    return '%s (%.2f, %s, %s)' % (tenth(out[0]), *out[1:])


print(
    '\nlarge D: D, symbol, symbols on leaves, phi | bits at error 1/2 (D chi, eta or readers run, largest term) | at 2^-20'
)
for name, D, cases in (
    ("2Q'", lambda T: 2 * T * 2.0 ** -GRIND[-1], [(True, 0)] + [(False, phi) for phi in range(5)]),
    ('2^33', lambda T: 2.0**33, [(True, 0)]),
):
    for kind in ('univariate', 'bilinear'):
        for leaves, phi in cases:
            print(name, kind, leaves, phi, '|', *(best_large(D, phi, kind, leaves, e) for e in (0.5, 2.0**-20)))
print("2Q' univariate, the symbol's term alone:", best_large(lambda T: T / 2**17, 0, 'univariate', True, 0.5, 'symbol'))

# The last challenge from 10 bits per stratum: the heaviest column has probability ceil(1024 / 640) / 1024.
stratum = ELL // OPEN
print(
    '\nstratum', stratum, '| factor on the last round, bits %.1f' % (OPEN * log2(ceil(1024 / stratum) * stratum / 1024))
)
