# Byte counts of ring signatures and transactions (direct D, split S), the double form, signed forms and growth.
import os, sys
from math import log2, comb, ceil, sqrt

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here + '/../../shared/tachyon-sizes')
import tachyon_sizes


def size(t, l, T, sh, form, ka=256, nu=256, K=128, f=256, k=8, c=1):
    mb, db, mt, dt = sh
    lk = int(log2(k))
    O = nu + T * ka + t * nu
    L = c * t
    if form == 'R':
        a = O + lk + lk * nu + 96 + K + L * (f + mt + mb + (db + dt) * K + l)
    else:
        sp = form == 'S'
        W = (dt + db + 3) if sp else max(db + dt + 1, 6)
        a = (
            2 * (c * (O + lk + lk * nu) + 32 + nu + L * (f + 52 + mt + mb))
            + 2 * (180 + f + L * f)
            + 148
            + K
            + L * (156 + (102 if sp else 50) + W * K)
            + (1 + sp) * (32 + L * l)
            + sp * nu
        )
    return ceil(a / 8)


# signed forms add a key and signature per input: ML-DSA 3,732 B (44), 5,261 B (65), 7,219 B (87); SLH-DSA 29,856 B
# (256s), 7,888 B (128s)
S = {'s': (10, 12, 99), 'f': (15, 8, 93), 'P2': (21, 12, 216)}
for R, s in [(4, (4, 1, 4, 1)), (10, (32, 1, 32, 1)), (16, (52, 2, 52, 1)), (20, (46, 2, 46, 2)), (26, (46, 2, 75, 3))]:
    a = [
        size(*S['s'], s, 'R'),
        size(*S['f'], s, 'R'),
        size(*S['s'], s, 'R', 128),
        size(*S['f'], s, 'R', 128),
        size(*S['P2'], s, 'R', 256, 384, 256, 384),
        size(*S['P2'], s, 'R', 256, 392, 256, 384),
    ]
    print(
        'ring',
        R,
        's,f,s128,f128,P2,P2-392',
        a,
        '+dsa44',
        a[0] + 3732,
        '+dsa65',
        a[0] + 5261,
        '+dsa87',
        a[0] + 7219,
        '+256s',
        a[0] + 29856,
        '+128s',
        a[0] + 7888,
        'k128+128s',
        a[2] + 7888,
        'P2+256s',
        a[4] + 29856,
    )
for R, s in [(20, (22, 2, 32, 3)), (26, (46, 2, 75, 3)), (32, (103, 2, 171, 3)), (32, (46, 2, 294, 3))]:
    assert comb(s[0], 2) * comb(s[2], 3) >= 2**R
    for f in 'DS':
        a = size(*S['s'], s, f)
        p2 = size(*S['P2'], s, f, 256, 384, 256, 384)
        print(
            'tx',
            R,
            s,
            f,
            's,f,s128,P2,P2-392',
            a,
            size(*S['f'], s, f),
            size(*S['s'], s, f, 128),
            p2,
            size(*S['P2'], s, f, 256, 392, 256, 384),
            'double',
            size(*S['s'], s, f, K=256, c=2),
            '+dsa44',
            a + 2 * 3732,
            '+dsa65',
            a + 2 * 5261,
            '+dsa87',
            a + 2 * 7219,
            '+256s',
            a + 2 * 29856,
            '+128s',
            a + 2 * 7888,
            'P2+256s',
            p2 + 2 * 29856,
        )
    nb = comb(s[0], 2)
    nt = ceil(2**R / nb)
    print(
        '  nb',
        nb,
        'nt',
        nt,
        'hint',
        32 * nb,
        'vsk',
        80 * nt,
        'fold',
        64 * nt,
        'wallet sketch',
        80 * nb,
        'tile',
        57 * nb,
        'query',
        32 * s[0] + 32,
        'P2: hint',
        64 * nb,
        'fold',
        128 * nt,
        'vsk',
        7 * 32 * nt,
        'row',
        7 * 16,
    )
# double form, small set: opening two copies per input strengthens the proved quantum bound (Proposition 6)
t, l, zD, z1, zX, K, F, nu = 10, 12, 5, 13, 13, 256, 256, 256
g = 8 * t
L = 2 * t
e1 = log2(2 * comb(L, 2) + 5 * L * L) - z1 - K
e2 = log2(6) - zD - L * l
gm = log2(2 * L * g) - min(z1, zX) - F
print(
    'double e1 %.2f e2 %.2f gT %.2f grind %.2f reach %.2f fail e^-%.0f'
    % (e1, e2, gm, zD + 2 * 7.34, (255 - log2(6)) / 3, 2 ** (32 - zD - 2 * 7.34))
)
# example for a ledger of mixed forms: log quantum queries until its prefix with single forms is fixed, and in all (64:
# the count of P1)
q1, q = 40, 64
print(
    q1,
    q,
    'log bound %.1f'
    % log2(6 * (2**q1 * sqrt(2**-128.42 + 2 ** (q1 - 255)) + 2**q * sqrt(2**e2 + 2 ** (q - 255))) ** 2),
)
print(0, q, 'log bound %.1f' % log2(6 * 2 ** (2 * q) * (2**e2 + 2 ** (q - 255))))
# honest queries to H and the challenge oracles per direct transaction, small set: seed commitments of two new notes and
# of two opened trees, and the grinds for two invoices, for X_1 and for the opening
grinds = 2 * 2**13 + 2**12 + 2**18.34
hon = 2 * 8 * t * 2**l + 2 * t * 2**l + grinds
print(
    'honest queries per transaction %.2f grinds %.2f' % (log2(hon), log2(grinds)),
    'transactions in 2^40 queries %.2f million, hours at 100 per second %.1f'
    % (2**40 / hon / 1e6, 2**40 / hon / 100 / 3600),
)
for rows in (26, 32):
    q1 = rows - 1 + log2(hon)
    bound = 6 * (2**q1 * sqrt(2**-128.42 + 2 ** (q1 - 255)) + 2**q * sqrt(2**e2 + 2 ** (q - 255))) ** 2
    print('prefix of 2^%d rows: q1 %.2f log bound %.1f' % (rows, q1, log2(bound)))
# where Q 2^-128.42 + Q^2 2^-256 (Theorems 2 and 3, classical) and 12 q^3 2^-256 (signed variant, quantum) reach 1
ec = 2**-128.42
print(
    'classical reach %.2f' % log2((sqrt(ec * ec + 4 * 2.0**-256) - ec) / (2 * 2.0**-256)),
    'signed variant, quantum reach %.2f' % ((256 - log2(12)) / 3),
)
# growth at 100 transactions (200 rows) per second and 75 s blocks
tx = 10398
h = 33120
Y = 365.25 * 86400
print(
    'with hint',
    tx + h,
    10834 + h,
    4931 + 16560,
    'block MB',
    tx * 7500 / 1e6,
    'TB/yr',
    tx * 100 * Y / 1e12,
    'GB 2^26',
    tx * 2**25 / 1e9,
    'hints TB',
    h * 2**25 / 1e12,
)
print(
    'table GB',
    80 * 2**26 / 1e9,
    80 * 2**32 / 1e9,
    'anchors MB/yr',
    112 * Y / 75 / 1e6,
    'nullifier GB/day',
    200 * 32 * 86400 / 1e9,
    'nf GB at 2^26',
    32 * 2**26 / 1e9,
)
print(
    'day 2^26',
    2**26 / 200 / 86400,
    'day 2^32',
    2**32 / 200 / 86400,
    'hours to 2^32 rows at 50,000 payments per second, two rows each',
    2**32 / 1e5 / 3600,
    'stream GB/day',
    72.5 * 200 * 86400 / 1e9,
    'with nf',
    104.5 * 200 * 86400 / 1e9,
    'total',
    72.5 * 2**26 / 1e9,
    'ring GB',
    32 * 2**26 / 1e9,
)
print('spam calls log', log2(2**18.34 + 2**14 + 2**12), 'SLH256s keygen', 17152 + 257280 + 255 + 256)
print(
    'Tachyon: alone',
    tachyon_sizes.alone(3),
    'merged at 910 per block %.0f' % (tachyon_sizes.block(910, 3) / 910),
    'block of 7,500 in MB %.1f' % (tachyon_sizes.block(7500, 3) / 1e6),
    'days to 18 GB of nullifiers %.0f' % (18e9 / (200 * 32 * 86400)),
)
# single-core seconds from prototype/times.out, direct form. Costs are linear in the rows, so the mean over a replay is
# the cost at 2^25.
T = {}
for line in open(here + '/prototype/times.out'):
    if line.startswith('time '):
        d = dict(x.split('=') for x in line.split()[1:])
        T[d['set'], d['form'], int(d['lg'])] = {k: float(d[k]) / 1e3 for k in ('pass', 'hint', 'verify', 'check')}
a, b = T['s', 'D', 26], T['s', 'D', 25]
print(
    'cores at 2^26 %.0f' % (100 * (a['pass'] + a['hint'])),
    'pass seconds at 2^32 %.0f' % (64 * a['pass']),
    'cores at 2^32 %.0f' % (6400 * (a['pass'] + a['hint'])),
)
print(
    'cores of a validator with a sketch at 2^26: small %.1f fast %.1f'
    % (100 * a['check'], 100 * T['f', 'D', 26]['check']),
    'hints MB per second %.1f' % (100 * h / 1e6),
)
print(
    'replay of 2^26 rows in core-days: with the table %.0f' % (2**25 * b['verify'] / 86400),
    'with hints %.0f' % (2**25 * b['check'] / 86400),
)
