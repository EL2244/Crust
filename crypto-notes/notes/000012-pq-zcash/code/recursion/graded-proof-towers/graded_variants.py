# Variants of the graded bound. Prices are guessed fractions of the textbook gate counts g0.
from loads import *

print(
    '== the table of Section 8: 32 closes of 500; range over callers of the hash and of the cipher at e = g, and over prices; low end, with counted circuits too'
)
PAIRS = ((0.5, 0.5), (0.25, 0.25), (0.5, 0.9), (0.25, 0.9))
for tk, x in (('', {}), (', tickets on wallet proofs', CT)):
    for nm, e in (
        ('tower, supply', S()),
        ('tower, theft', A()),
        ('seal, supply', dict(S(), top=0)),
        ('seal, theft', dict(A(), top=0)),
    ):
        v = {
            (c, m): [G.bits(c, -lg(k), m, **e, **dict(L(32), **x), ar2=-lg(b)) for b, k in PAIRS]
            for c, m in ((0, 1), (1, 1), (1, 0))
        }
        w = v[0, 1] + v[1, 1]
        print(
            nm + tk,
            fm(min(w)) + '-' + fm(max(w)),
            'low end',
            fm(min(w + v[1, 0])),
            '| in gates, 2^%.1f to 2^%.1f'
            % (lambda y: (min(y), max(y)))([a + 17.22 + lg(k) for c in (0, 1) for a, (b, k) in zip(v[c, 1], PAIRS)]),
            'low end 2^%.1f' % min(a + 17.22 + lg(k) for a, (b, k) in zip(v[1, 0], PAIRS)),
        )
print(
    'idle bounds at g0/4 with counted circuits, 32 closes:',
    [round(G.flo(2, em=0, **e, **L(32)), 2) for e in (S(), A(), dict(S(), top=0), dict(A(), top=0))],
)
print('== unequal prices (BLAKEs, Keccak), 32 and 8 closes of 500')
for n in (32, 8):
    for b, k in ((0.5, 0.82), (0.25, 0.41), (0.5, 0.9), (0.25, 0.9)):
        print(
            n,
            b,
            k,
            ' | '.join(
                ', '.join(fm(G.bits(c, -lg(k), m, **e, **L(n), t2=1, ar2=-lg(b))) for c, m in ((0, 1), (1, 1), (1, 0)))
                + ' (%d)' % ceil(G.flo(-lg(k), **e, **L(n), t2=1, ar2=-lg(b)))
                for e in (S(), A(), dict(S(), top=0), dict(A(), top=0))
            ),
        )
print('== tickets on leaves, 32 closes of 500')
for b, k in ((0.5, 0.5), (0.25, 0.25), (0.5, 0.9), (0.25, 0.9)):
    print(
        b,
        k,
        ' | '.join(
            ', '.join(
                fm(G.bits(c, -lg(k), m, **e, **dict(L(32), **CT), t2=1, ar2=-lg(b)))
                for c, m in ((0, 1), (1, 1), (1, 0))
            )
            for e in (S(), A(), dict(S(), top=0), dict(A(), top=0))
        ),
    )
print('== drops in closes and price; relay without tickets')
for n in (64, 128, 256, 384, 512, 768, 1024, 2048):
    four('%d of 500' % n, dict(L(n), t2=1))
for n in (8, 32):
    print(
        'g0/8',
        n,
        [
            [fm(G.bits(c, 3, m, **e, **L(n), t2=1)) for c, m in ((0, 1), (1, 1), (1, 0))]
            for e in (S(), A(), dict(S(), top=0))
        ],
        'floor counted g0/4',
        round(G.flo(2, em=0, **S(), **L(n), t2=1), 2),
    )
print(
    'g0/16, 32 closes',
    [[fm(G.bits(c, 4, m, **e, **L(32))) for c, m in ((0, 1), (1, 1), (1, 0))] for e in (S(), A(), dict(S(), top=0))],
)
for j, nm in ((19.8, 'no ticket'), (16.9, 'padding alone')):
    four(nm, dict(L(8), t2=1, Pt=None, jt=j))
    four(nm + ', history 140, signer 127', dict(L(8), t2=1, Pt=None, jt=j), 136, 140, 127)
four('32 never relayed', dict(L(32), t2=1, Pt=None))
four('no ticket, 32 closes', dict(L(32), t2=1, Pt=None, jt=19.8))
four('padding alone, 32 closes', dict(L(32), t2=1, Pt=None, jt=16.9))
print('== every load of gates raised by 1, 2 and 3 bits; 32 closes of 500')
for x in (1, 2, 3):
    four('loads + %d' % x, dict(L(32), more=x))
for n in (32, 48, 64, 128):
    four('%d of 6000' % n, F(n))
print('== cap on honest gates; batches a block; 32 closes of 500')
for x in (97, 98, 98.4, 99.4):
    four('cap %s' % x, dict(L(32), t2=1, cap=x))
print(
    'cap 99.4, all prices and cases of the table:',
    ' | '.join(
        ', '.join(
            fm(G.bits(c, -lg(k), m, **e, **L(32), ar2=-lg(b), cap=99.4))
            for b, k in PAIRS
            for c, m in ((0, 1), (1, 1), (1, 0))
        )
        for e in (S(), A(), dict(S(), top=0), dict(A(), top=0))
    ),
)
for x in (256, 1024, 2048, 4096):
    four('batches %d' % x, dict(L(32), t2=1, bat=x))
print('== 32 closes of 500: two passes over a wallet proof; SHA-256 charged at the price of BLAKE3')
four('two passes', dict(L(32), ar=G.D0['ar'] + 1))
r = E(3 * (15.85 - 16.22))
four('SHA-256', dict(L(32), col=3.6 * (2 + r) / (1 + r)))
for nm, k in (('as tabulated', {}), ('SHA-256', dict(col=3.6 * (2 + r) / (1 + r)))):
    print(
        'seal, supply, BLAKEs at g0/4 and Keccak at 0.9 g0,',
        nm,
        [round(G.bits(c, -lg(0.9), m, **S(), **L(32), top=0, ar2=2, **k), 2) for c, m in ((0, 1), (1, 1), (1, 0))],
    )
