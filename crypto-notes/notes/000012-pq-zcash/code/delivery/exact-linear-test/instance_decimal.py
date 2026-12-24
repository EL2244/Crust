# The tails and volume terms of the instance in 60-digit decimals, from the integer bounds alone.
from decimal import *
from math import comb, factorial
from fractions import Fraction as Fr

getcontext().prec = 60
D = Decimal
PI = D('3.14159265358979323846264338327950288419716939937510582097494')
L2 = D(2).ln()


def V(j):
    return (
        PI ** (j // 2) / factorial(j // 2)
        if j % 2 == 0
        else 2 * D(factorial(j // 2)) * (4 * PI) ** (j // 2) / factorial(j)
    )


def ch(K, y):
    return -(y - K - K * (y / K).ln()) / L2


import math

n, k, p = 2048, 32, 101
for nm, lq, sg, Be, Bv, rs, re, r1, r0, rb, R1 in (
    ('q27', 27, D('3.19'), 11761, 262188, '71.6', '312.7', '219.5', '62.2', '3702.9', 1066556),
):
    rs, re, r1, r0, rb = map(D, (rs, re, r1, r0, rb))
    q = D(2) ** lq
    v = sg * sg
    Du, Db, Dv = 2 ** (lq - 18), 2 ** (lq - 20), 2 ** (lq - 8)
    Br2 = 1634
    Bh2 = k * 50 * 50
    th = 801
    off = D(4 / math.sin(math.pi / 64)) + D('1e-9')
    t = sum(comb(n, j) * 2**j for j in range(Br2 + 1, n + 1))
    lr = (D(t) / D(3) ** n).ln() / L2
    le = ch(D(n) / 2, (Be - D(n).sqrt() * Du / 2) ** 2 / (2 * v))
    lv = 6 - (Bv - Dv // 2) ** 2 / (2 * v) / L2
    e = [
        4 + ch(D(64), re * re / (k * v)),
        4 + ch(D(2), r1 * r1 / (k * v)),
        ch(D(16), r0 * r0 / (2 * v)),
        4 + ch(D(64), (rb - off) ** 2 * 12 / (k * Db * Db)),
    ]
    lg = lambda a: float(sum(D(2) ** x for x in a).ln() / L2)
    Rt = r0 + r1 * D(Bh2).sqrt() + re * D(Br2).sqrt() + rs * Be
    assert R1 >= Rt + rb * D(Br2).sqrt()
    print(
        nm,
        'lg dl_c %.2f dl_s %.2f dl_e %.2f R~ %.0f'
        % (lg([lr, le, lv]), 4 + ch(D(64), rs * rs * 3 / (2 * k)), lg(e), Rt),
    )
    for M in (0, n * lq + 512):
        RM = Rt + sg * D(2 * k * (M + 1) * (1 + Bh2 + Br2)).sqrt()
        W = q / p + 2 * Bv + 4 * th + 1
        print(
            '  M',
            M,
            'R_M %.0f' % RM,
            'lg p_M %.2f'
            % (
                (
                    sum(comb(k, j) * W ** (k - j) * V(j) * (R1 + RM) ** j for j in range(k + 1))
                    / (q - 5 * p) ** k
                    * 100
                    / 99
                ).ln()
                / L2
            ),
        )
    inn = (2**lq - 4 * p) // (2 * p)
    print(
        '  eta <',
        float(Fr(1, p - 1) + 3 * k * (1 - Fr(p * (2 * inn + 1), 2**lq))),
        'pool size M, form (b)',
        n * lq + 512,
    )
