# stops.py : probabilities of stops and calls of an attempt, for every format. Tail bound: a geometric count is below an
# exponential of mean 2^g
import sys, os

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from math import log2, log, factorial, sqrt
from formats import *

lg = lambda n: (n - 1).bit_length()
nc, nh, E, z = CALLS, HINTS, STAGES, Z
DM = len(E)
ST = (nc + (nh + 11) // 12 + 63) // 64 * 1600
wc = -(-(4 * nc + ST - 25 * nc) // 11)
print('calls', nc, 'hints', nh, 'stages', E, 'LC', LC, 'NRB', NRB, 'digest calls a slot', wc)
W = []
for n, hb, lv in FORMATS:
    nl = len(lv)
    LN = lg(n)
    g = hb - 2 - max(0, 7 - LN)
    NU = -(-z >> 5 + hb)
    PB = lg(NU << 5 + hb)
    MU = (11 >> g) + 2
    kb = ((n + 127) // 128 * NU + MU) << g
    lk = max(8, lg(kb) - 1) + 5
    NT = lk + 11
    cross = sum(lg(e + 1) for e in E) + 240
    d = [5 + X] + [1 + X] * (DM * (LN + 1) + cross + 25 * (LC + 6) + 24 * LN + PB + 6) + [X] * 27
    pads = 16 + 2 * (LC + PB + 12) + 24 * (2 * (LN + LC) + 33) + sum(2 * (LN + lg(e + 1)) + 1 for e in E)
    cap = tree = 0
    k = lk
    s = sum(lv[j][0] for j in range(1, nl))
    k0 = -(-kb << 8 >> s) << s
    for j in range(nl):
        fb, co, t, gq, gf, np_, rho = lv[j][:7]
        k -= fb * (j > 0)
        c = (((16 << fb) + 175) // 88 if j else 7) * co << k
        tree += c
        cap += 3 * (c + 2**gq + (fb + 1 + 7 * (j < 1) << gf + X))
        d += [gq, gf + X] + [2 + X if rho else gf + X] * (fb + 7 * (j < 1))
        if j == 0:
            N, t0 = co << k, t
    m = max(d)
    a = d.count(m)
    C = (cap - 8 * len(d)) / 2**m
    tail = (
        -C + log(sum(C**j / factorial(j) for j in range(a))) - sum(log(1 - 2.0 ** (x - m)) for x in d if x < m)
    ) / log(2)
    # prover digest, reopened groups, the verifier's run and the overshoot of parallel grinding are in the last three
    calls = tree + cap + n * wc + n + (MU << g) * 2048 + k0 // 4 + 2**16 + t0 * 1024 + 2**17 * sum(x > 13 for x in d)
    # The constants below are derived in the proof of Proposition 6 (masked-wallet-aggregation-layouts.md, Section S6),
    # from Lemma 3 of masked-proof-hiding:
    # 29.01 * 2^-96 per sample for (H4) and for each unopened column; 21 * 2^-320 for (H3); 2^-95.9 (twice) and 2^-111.9
    # for (H2)
    q = 2.0**128
    tsh = N * (14 * 29.01 * 2**-96 + 1024 / q) + 14 * (NT - 16) / q
    rest = (cross + 2 + g + 1 + 224 + 32) / q + 2**-95.9 + 21 * 2.0**-320 + 2**-95.9 + 2**-111.9
    W.append(
        (tail, log2(calls), log2(tsh + rest), t0, pads, log2(cap), log2(calls / (tree + sum(2**x for x in d) + n * wc)))
    )
    print(
        n,
        'g',
        g,
        'MU',
        MU,
        'k0',
        k0,
        'N 2^%.2f' % log2(N),
        't',
        t0,
        'NT',
        NT,
        'pads',
        pads,
        'draws',
        len(d),
        'cross',
        cross,
        'cap 2^%.2f' % log2(cap),
        'stop 2^%.2f' % tail,
        'calls 2^%.2f' % log2(calls),
        'tests 2^%.2f' % log2(tsh + rest),
        'without the test on shut columns 2^%.2f' % log2(14 * 29.01 * 2**-96 + 14 * (NT - 16) / q + rest),
    )
print(
    'worst',
    [round(max(x), 3) for x in zip(*W)],
    'basis, first space 2^%.2f' % log2(24 * (2**-16 * (1 + 2**-15) + 2**-79)),
    'with nine draws 2^%.2f' % log2(24 * (2**-71.9 + 2**-15.9 * 255.0**-9)),
)
l = 7
m, qq, c = 2.0**31, 2.0**64, 2.0**80
p = 2.0**-256
print(
    'delta_h at l = 7: 2^%.2f' % log2(2 * (l + 4) * m * sqrt(qq * p) + 4 * qq * sqrt(m * p) + sqrt((l + 7) * m * c * p))
)
