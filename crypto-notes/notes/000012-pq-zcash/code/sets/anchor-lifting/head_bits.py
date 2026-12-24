# Bits of the extraction bound with head proofs. MODE 62: first digests of 62 bytes; item: 60 bytes, items only; slot:
# 60 bytes in any slot.
# LB: how many grinding bits fewer a head proof has than a group proof. Each bound is read at error 1/2 and at 2^-20.
# Collisions cost the birthday bound of their width: 2^255.5, 2^248 and 2^240 for 64, 62 and 60 bytes ('full').
# 'capped' gives all three the level of the 60-byte digests, as in Section 2 of notes/systems/logged-ledger-theorems.md.
# The tuples of round errors (as -log2) and grinding bits are those of S10 in
# notes/systems/logged-ledger-theorems-stages.md, for the group proof, the approval proof, and the merge proofs with
# four slots (e4) and one slot (e1).
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/logged-design'))
import math, itertools
from read_charges import *


def eps(lT, s, cap, a0, e, j):
    T = 2.0**lT
    lv = lambda x: 2.0 ** min(x, cap) / math.sqrt(2)
    W, Ws, Wd, Wn = lv(255.5) / s, lv(248) / s, lv(240) / s, 2.0**127 / s
    v = 6593 + 2 * e
    wh = 1 + v / (e + 1)
    l = 65536
    ch = [2.0**-133]
    for i, (x, b) in enumerate(zip((119.5, 125, 119.7, 120.7, 115.6, 116, 111.5), (18,) * 6 + (20,))):
        ch.append(2.0**-b * 8 * (2.0**-x + T / Wd + (i == 0) * wh * l * T / W + (i == 6) * (v + 1) * T / Ws))
    for i, (x, b) in enumerate(zip((119.5, 125, 119.7, 120.7, 115.6, 116, 111.5), (18,) * 6 + (20,))):
        ch.append(
            2.0 ** -(b - LB)
            * (2.0**-x + T / Wd + (i == 0) * wh * l * T / W + (i == 6) * (v + 1) * T * (1 / Ws + (MODE != '62') / Wd))
        )
    for i, x in enumerate((133.24, 125.415, 125.836)):
        ch.append(2.0**-x + T / Wd + (i == 0) * 1024 * T / W + (i == 2) * T / Ws)
    Xc = 1 / Ws + 1 / Wd + (8 / Wd + 42 * wh / W + v / Ws) + (4 / Wd + 39 / W)
    k1, k2 = 64, 13 * j
    C = {8: read(8 * a0, k1, k2, 1, T * Xc)}
    if MODE == 'slot':
        C[8.001] = read(8 * a0, k1, k2, 1, T * (1 / Ws + 1 / Wd + 8 / Wd + 42 * wh / W + v / Ws + v / Wd))

    def cn(p):
        S = So(p)
        Psi = a0 * S
        al = (1 + a0 * p) / (1 + Psi) - 1
        return read(al, k1, k2, 1 + Psi, T * (4 + Psi) * (8 + 32 + 3) / W)

    P = [9, 33, 16335, 16360, 16368]
    for p in P:
        C[p] = cn(p)
    e4 = (143.88, 126.415, 119.70, 128 - math.log2(5 * (4 * j + 2)), 119.075, 124.415, 114.358, 115.52)
    e1 = (152.55, 126.415, 119.70, 128 - math.log2(5 * (4 * j + 2)), 115.788, 112.307)
    for cb, er, bs in ((4, e4, (10, 20, 14, 14, 14, 9, 18, 17)), (1, e1, (10, 19, 14, 14, 17, 20))):
        sw = cb + a0 * 2**14
        for i, (x, b) in enumerate(zip(er, bs)):
            if i != 1:
                ch.append(2.0**-b * sw * (2.0**-x + T / W + (i == 0) * l * T / W))
            else:
                m = 0
                for h in itertools.combinations_with_replacement(C, cb):
                    if sum(h) <= 2**14 + 0.1:
                        m = max(m, sum((1 + a0 * p) * (2.0**-x + T / W) + C[p] for p in h))
                ch.append(2.0**-b * m)
    wb = max(1 + a0 * 2**14, wh)
    return 4.25 * T * T * 2.0**-256 + 2 * 2.0**46 * T * (wb / W + 1 / Wd) + 2 * T / Ws + T * max(ch) + T / Wn + 2.0**-69


def bits(t, s, cap, a, e, j, lo, hi):
    for _ in range(10):
        m = (lo + hi) / 2
        if eps(m, s, cap, 2.0**-a, e, j) <= t:
            lo = m
        else:
            hi = m
    return lo


for MODE, LB in (('62', 3), ('item', 3), ('slot', 0)):
    for cap, t, lo, As in (
        (240, 1, 108.5, (6, 6.5, 7)),
        (240, 20, 99, (5.5, 6, 6.5, 7, 8)),
        (999, 1, 113, (1, 2, 3, 4, 5, 6)),
        (999, 20, 101.5, (4, 5, 6, 6.5, 7, 8)),
    ):
        r = max((bits(2.0**-t, 1.0, cap, a, e, 36, lo, lo + 4), a, e) for a in As for e in (30, 100, 350, 1000))
        print(
            MODE,
            LB,
            'capped' if cap == 240 else 'full',
            'error 2^-%d' % t,
            'bits',
            round(r[0], 3),
            'a, e',
            r[1:],
            flush=True,
        )
