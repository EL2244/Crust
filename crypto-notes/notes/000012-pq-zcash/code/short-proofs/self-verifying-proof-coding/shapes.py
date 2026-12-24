#!/usr/bin/env python3
"""The figures of the page that belong to the shapes of Appendix A.

Bytes and calls are exact counts of the format. A child costs its verifier's calls and 24 more, for its header and
the fold. What a table holds beyond the zone and its children is left for the circuit's own work."""

from math import log2
import rounds
from search import P, S0, Z0, cd, cost, work

# bytes of the accumulator: 57 or 55 field elements
ACC = {'Johnson': 1368, 'cube root': 1320, 'unique': 1320}
FAN = {'Johnson': 64, 'cube root': 32, 'unique': 16}  # proofs in a wide merge
ZONE = {'Johnson': 64, 'cube root': 64, 'unique': 128}  # blocks of the zone


def shape(s):
    a = list(map(int, s.split(',')))
    lv = [tuple(a[i : i + 4]) for i in range(7, len(a), 4)]
    calls, size = cost(a[0], a[1], a[3], a[6], lv)
    size += 8 * (a[5] > 1) * sum(x[0] for x in lv)  # nonces of ground folds
    blocks = a[6] << sum(x[0] for x in lv[1:]) >> 8 - lv[0][0]
    return calls, size, blocks, lv


print('81 kB: blocks left in Pool with two children', 3968 - 64 - 2 * 1824, 'and in Seal', 1984 - 1824)
for r, shapes in rounds.RUNG.items():
    (cp, bp, kp, lp), (cs, bs, ks, _), (cb, bb, kb, _), (cm, bm, km, _) = map(shape, shapes[:4])
    f, z = FAN[r], ZONE[r]
    print(
        r,
        'Pool, Seal, Big, Mid: calls',
        [cp, cs, cb, cm],
        'bytes with accumulator',
        [x + ACC[r] for x in (bp, bs, bb, bm)],
        'blocks',
        [kp, ks, kb, km],
    )
    for name, held, n, c in (
        ('Pool, two Pool children', kp - z, 2, cp),
        ('Seal, one Pool child', ks, 1, cp),
        ('Big, %d Pool children' % f, kb, f, cp),
        ('Big, 8 Big children', kb, 8, cb),
        ('Mid, one Big child', km, 1, cb),
        ('Pool, one Mid child', kp - z, 1, cm),
    ):
        print('    blocks left in', name, held - n * (c + 24))
    n0 = lp[0][2] << lp[0][1]
    print('    hiding, 8 attempts: n0', n0, 'lg advantage %.2f' % ((log2(16 * (n0 + 1)) - 256) / 2))
    k0, rounds_fold = kp * 4, ACC[r] // 24 - 1  # four positions to a block
    print('    MB drawn by one attempt %.1f' % (8 * (8 * n0 + 62 + 52 * 4 * z + 3 * k0 + 3 * rounds_fold + 23) / 1e6))
    pool, seal = bp + ACC[r], bs + ACC[r]
    print(
        '    Seals in 2^21 bytes',
        min(32, 2**21 // seal),
        '; least payments at 64,000 bytes each: Pool',
        max(2, cd(pool, 64000)),
        'Seal',
        max(2, cd(seal, 64000)),
        '; Pool within 170,000:',
        pool <= 170000,
    )

print('first code of the Johnson Pool, lg of the four counts at its threshold')
n, D, A = 55 << 13, (168 << 7) - 1, rounds.LISTED[0][0]
print('   ', {s: round(log2(rounds.SRC[s](n, D, A)), 1) for s in ('cubic', 'interp', 'five', 'seven')})
n, D = 63 << 14, (206 << 7) - 1
A = next(a for a in range(round((D * n * n) ** (1 / 3)) - 2, n) if rounds.e_cube(n, D, a))
print(
    'first code of the cube-root Pool: n',
    n,
    'D',
    D,
    'least threshold',
    A,
    'lg count %.1f' % log2(rounds.e_cube(n, D, A)),
)
for name, p in (('Johnson', 1 / 2), ('cube root', 1 / 3)):
    al = ((D + 1) / n) ** p
    print('   ', name, 'fraction %.3f bits %.2f columns %d' % (al, -log2(al), -(111 // log2(al))))
al = (1 + (D + 1) / n) / 2
print('    unique fraction %.3f bits %.2f columns %d' % (al, -log2(al), -(111 // log2(al))))
print('Johnson Seal under count (d), folds not ground:', rounds.cert(rounds.RUNG['Johnson'][1], 'seven', False))
print('Johnson thresholds under count (d), Pool, Seal, Big, Mid:')
for s in rounds.RUNG['Johnson'][:4]:
    S, nxt, th = rounds.parse(s), 1, []
    for l in reversed(range(len(S[0]))):
        th.insert(0, rounds.best(S, l, 'seven', nxt))
        nxt = rounds.level(S, l, 'seven', th[0], nxt, True)[1]
    print('   ', th)
print(
    'largest gap between counts (a) and (b) over the Johnson levels, in bits: %.3f'
    % max(
        abs(log2(rounds.e_interp(t << d, k - 1, a) / rounds.e_cubic(t << d, k - 1, a)))
        for s, th in zip(rounds.RUNG['Johnson'], rounds.LISTED)
        for (k, t, d, g, _), a in zip(rounds.parse(s)[0], th)
    )
)
print('extractor, lg products in K, step (3) at every level:')
for r, shapes in rounds.RUNG.items():
    out = []
    for s in shapes[:4]:
        a = list(map(int, s.split(',')))
        w = [a[1] + 3 * a[3]] + [3 << k for k in a[11::4]]
        out.append(
            round(
                log2(
                    sum(
                        (t << d) * (5 * k + 12 * x) + 2 * x * k * k for (k, t, d, _, _), x in zip(rounds.parse(s)[0], w)
                    )
                ),
                1,
            )
        )
    print('   ', r, out)
print('modeled proving time, against the 81 kB variant:')
for r, shapes in rounds.RUNG.items():
    x = []
    for s, base in zip(shapes[:2], (Z0, S0)):
        a = list(map(int, s.split(',')))
        _, _, blocks, lv = shape(s)
        x.append(
            round(
                (work(a[0], a[1], a[3], blocks, lv) + (a[5] > 1) * sum(y[0] for y in lv) * P['g'] * 2 ** (a[5] >> 8))
                / base,
                2,
            )
        )
    print('   ', r, 'Pool, Seal', x)
