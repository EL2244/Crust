# The sizes that load_counts.py reads: the levels of tops, batches, seals and history proofs, and the shapes of wallet
# proofs.
# A level is a dict: R folds, n columns, rows of length k, t opened columns, ground bits gq (points) and gf (samples,
# folds), samples, the agreement A of a valid row, and the number e of wrong columns that the decoder must allow.
import os, re, sys
from fractions import Fraction as Q
from math import ceil

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
FOLDED = os.path.join(HERE, '../../short-proofs/folded-tower-openings')
sys.path[:0] = [FOLDED, os.path.join(HERE, '../masked-wallet-aggregation')]
import level_bits as LB
import formats


def tops(graded):
    """The seven formats of the short tower. A graded top may fill 16 x 2^10 calls a batch in place of 14 x 2^10, so its rows are taken 16/14 as long."""
    out = [[] for _ in range(7)]
    for line in open(os.path.join(FOLDED, 'level_bits.out')):
        if m := re.match(
            r'\| top(\d) \d \| (\d) \| \d+ \| (\d+) \| (\d+) \| (\d+) \| (\d+) (\d+) \| (\d+) \| (\d+) (\d+) ', line
        ):
            g, R, ln, k, t, gq, gf, tau, a, j = map(int, m.groups())
            out[g].append(
                dict(
                    R=R,
                    n=2**ln,
                    k=ceil(k * 16 / 14) if graded else k,
                    t=t,
                    gq=gq,
                    gf=gf,
                    samples=tau + 3 * (R == 8),
                    A=a + (R - 1) * j,
                    e=R * j,
                )
            )
    return out


def batch(graded):
    """The short tower's levels, or those of the graded batch: 25 x 64 sites a slot, 228, 72, 48 and 32 columns, folds ground by 18 bits.
    The slack j is taken from the coarser of the two counts of bad challenges, and the points grind the fewest bits that reach the error.
    """
    X, k, gf = (8, 25 << 15, 18) if graded else (4, 23 << 15, 15)
    out, q = [], 2**128
    for i, (R, l, ln, t) in enumerate(
        zip(
            (7, 4, 4, 4),
            (27, 20, 16, 12),
            (21, 19, 17, 16 if graded else 15),
            (228, 72, 48, 32) if graded else (204, 67, 43, 32),
        )
    ):
        n, bud = 2**ln, 1 << (gf - X)
        A, a, j = (LB.way_values(q, R, l, n, k, 7, bud, 2, 1) if i else LB.way_unique(R, n, k, bud, 2, 1))[:3]
        gq = next(g for g in range(40) if Q(A - 1, n) ** t + Q(1, q) <= Q(2**g, 2 ** (128 + X)))
        if not graded:
            gq = (20, 17, 17, 16)[i]
        out.append(dict(R=R, n=n, k=k, t=t, gq=gq, gf=gf, samples=7 * (i > 0), A=A, e=R * j))
        k //= 16
    return out


def seals():
    out = {}
    for slots, hb, lv in formats.FORMATS:
        units = ceil(slots / 128) * ceil(formats.Z / 2 ** (5 + hb))
        k = 3072 + (units + 1) * 2 ** (8 + (slots >= 128))
        down = 2 ** sum(x[0] for x in lv[1:])
        k = ceil(k / down) * down
        nu, L = max(17, (k - 1).bit_length()), []
        for i, (R, n, t, gq, g, samples, seeds, a, j, D) in enumerate(lv):
            if i:
                k, nu = k >> R, nu - R
            R = R if i else 8
            L.append(
                dict(
                    R=R,
                    n=n << (nu - 4) if nu >= 4 else n >> (4 - nu),
                    k=k,
                    t=t,
                    gq=gq,
                    gf=g + 4,
                    samples=samples,
                    A=a + (R - 1) * j if samples else a,
                    e=R * j if samples else seeds - 1,
                    seeds=seeds,
                )
            )
        out[slots] = L
    return out


# History proofs: lines, and levels (rows over the level's field, k, t, d, blocks a column, agreement, ground bits)
HISTORY = {
    True: (
        2**14,
        ((64, 106496, 56, 16, 8, 640793, 19), (13, 8192, 36, 16, 5, 147456, 16), (16, 512, 25, 16, 6, 31084, 17)),
        2**19.5,
    ),
    False: (
        2**12,
        ((64, 26624, 44, 15, 8, 215521, 20), (13, 2048, 32, 14, 5, 35508, 16), (16, 128, 24, 13, 6, 5666, 18)),
        2**20.4,
    ),
}
# Wallet proofs V and S: polynomials, k, columns, points, agreement, r0, blocks a column, words a column, bits at the
# points, calls to verify
WALLET = {
    True: ((644, 1584, 53248, 26, 2225, 208, 11, 81, 17, 716), (596, 1712, 55296, 27, 2441, 218, 10, 75, 15, 717)),
    False: ((644, 1296, 51200, 25, 1878, 176, 11, 81, 13, 670), (596, 1392, 51200, 25, 1985, 186, 10, 75, 15, 653)),
}

if __name__ == '__main__':
    for name, graded in (('graded', True), ('short', False)):
        for i, x in enumerate(batch(graded)):
            print(name, 'batch, level', i, x)
