# Round errors, knowledge bounds, lower bounds and on-chain bytes (Sections F and G of the page).
# Errors are printed in bits. Sizes of stubs and block proofs are those of tests.out.
from math import comb as C, log2 as L


def solve(f, e=0.5):
    """log2 of the work at which the bound f reaches e."""
    lo, hi = 0, 200
    for _ in range(80):
        m = (lo + hi) / 2
        if f(m) < e:
            lo = m
        else:
            hi = m
    return round(lo, 1)


print('# Lemma 7: first and last errors for each threshold a0; +g adds 4 grinding bits')
M, k, t, mu, g = 512, 64, 52, 4, 4
D = k + t
for a in range(D - 1, D + 4):
    last = L(C(M, t)) - L(C(a, t))
    print(
        'a0',
        a,
        'eps1',
        round(128 * mu - L(C(M, D + 1)) + L(C(max(a, D), D)), 2),
        'last',
        round(last, 2),
        '+g',
        round(g + last, 2),
    )

print('# all 25 rounds, after grinding')
r = 25
J = 4 * (M + 2)
S = (5 + 63 / 16 + 2 * 17 + 4) * 2.0**-128 + 2**-132.3 + 2**-129.5
print('J', J, 'sum', round(-L(S), 2), 'max', round(128 - L(5), 2))

print('# Theorem 4 at T=Q: digest bits, round error of the block proof, bits at error 1/2 and at error 2^-20')
c_ord, c_any = J + 9, (J + 8 * r) * (r + 1)  # coefficients of Q^2/W
for sig in (256, 512):
    W = 2.0 ** (sig / 2 - 1)
    for eS in (112, 125):
        o = lambda x: c_ord * 4**x / W + 4 * 5 * 2 ** (x - 128) + 2 ** (x - eS) + 4**x / 2.0**256
        u = lambda x: c_any * 4**x / W + 4 * S * 2**x + 2 ** (x - eS) + 4**x / 2.0**256
        print(sig, eS, 'ordered', solve(o), solve(o, 2**-20), 'any order', solve(u), solve(u, 2**-20))
print('error at Q=T=2^40 with 256-bit digests: ordered', round(47 - L(c_ord), 1), 'any order', round(47 - L(c_any), 1))
t1 = L((r + 1) * J)  # the extractor's expected time over Q^2, queries in any order
print('extractor time 2^%.2f Q^2; bits left for a problem of work factor 2^s:' % t1, end=' ')
print(', '.join('s=%d %.1f' % (s, (s - t1 - 1) / 2) for s in (256, 128, 168, 83)))


def bound_a(N, kd, t):
    return L(C(N, t)) - L(C(min(N, t + kd - 1), t))


def bound_b(m, nh, kd, ts, th):
    u = min(m - ts, th)
    return -L(max(C(u, x) * C(min(nh, kd - 1 + x + th - u), th) / (C(m, x) * C(nh, th)) for x in range(u + 1)))


print('# Lemma 9 against Theorem 8 at eta=0: the seeded variant with nh hashed leaves')
m = kd = 64
for nh, ts, th, g, rows in ((320, 11, 52, 9, 30), (384, 22, 41, 8, 32), (448, 25, 38, 8, 34)):
    e = -L(max(C(th + 1, x) * C(min(nh, kd - 1 + x), th) / (C(m, x) * C(nh, th)) for x in range(th + 2)))
    b = bound_b(m, nh, kd, ts, th)
    print(
        'nh',
        nh,
        'last',
        round(e, 2),
        '+g',
        round(e + g, 2),
        'bound (b)',
        round(b, 2),
        'gap',
        round(b - e, 2),
        'bound (a)',
        round(bound_a(m + nh, kd, ts + th), 2),
        'test',
        round(16 * rows - L(C(m + nh, m + kd + 1)), 1),
    )

print('# Theorem 8(a) at eta=0: fewest leaves N for 128 bits at row width k')
for kd in (1, 8, 32, 64):
    n = kd
    while max(bound_a(n, kd, j) for j in range(n + 1)) < 128:
        n += 1
    print('k', kd, 'N', n)

print('# hiding, on-chain kB per wallet, and the 310 openings of the block proof')
print('hiding', round(128 - L(M - t), 2))
year = L(910 * 365.25 * 86400 / 75)  # uploads in a year of full blocks
# AES blocks of one attempt, as col_pre in wallet/columns.c draws them: the cells after the first 1,308 of 24 rows,
# the leaves' salts, the tops of 6 rows, and the low parts of all 30
blocks = (24 * k - 1308) + M + 6 * k + 30 * t
print('  a year of uploads 2^%.2f, hiding all of them %.1f' % (year, 128 - L(M - t) - year))
print('  counter mode: %d blocks, term 2^%.1f' % (blocks, L(C(blocks, 2)) - 128))
print(
    '  quantum search: 2^%.1f queries for one attempt, 2^%.1f summed over a year of uploads'
    % ((128 - L(M - t)) / 2, (128 - L(M - t) - year) / 2)
)
print('  constant IV: one key among a year of uploads in 2^%.1f evaluations' % (128 - year + L(M / t)))
for sig, stub, rows in (
    (512, 1540, ((1012956, 64), (1230300, 256), (1502812, 512))),
    (256, 1412, ((1012988, 99), (1230332, 399), (1502844, 799))),
):
    for p, B in rows:
        print('digests', sig, 'wallets', B, 'kB', round((p / B + stub) / 1e3, 1))
print('openings', round(-310 * L(0.75), 2))
print('bodies with fewer entries in a row than openings:', 310 // 64, 'at 512 places a wallet,', 310 // 41, 'at 328')
from fractions import Fraction as Fr

print(
    'columns shown by two sets of',
    t,
    'openings',
    round(float(2 * t - Fr(t * t, M)), 1),
    'equations on the cells of a row',
    round(float(t - Fr(t * t, M)), 1),
)
