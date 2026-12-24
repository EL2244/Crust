"""What the hidden coin on capped inputs gains on Rime's ramp, and what a level shows (ideas/walls/dealt-tokens.md, the section on this coin and Limits).

Run: python3 hidden_coin_levels.py   (a second)

The table W, B and the length K of a session come from the rows of code/rime-wider. A signer keeps, and draws a level a from 0 to a top level, so that the mean
of LAM^a on a keep is W at its score. An attempt that all keep passes if a0 + G less the sum of the levels lies in [0, WIDE), for a geometric coin G of ratio LAM.
LAM, WIDE, the top levels and the weights of the bits of a level are choices of this script. The lack is the mass that honest sums under a0 miss, and a0 is the
largest shift at which 2^64 sessions lack at most 0.28. Scores are independent standard normals, as for orthogonal shifts of the full length B, and the coin is exact.
What a release shows is the mean square of the mean of the released sum of h = T - f honest responses, over h B^2, its value with no test. A lean is this mean along
the sum of the shifts, in deviations of one signer's nonce. All sums run over the cells of W, in double precision.
"""
import re
import sys
from itertools import product
from math import log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

LAM, WIDE, WEIGHTS = 2 ** (-1 / 32), 162, ((1, 2), (1, 2, 2), (1, 2, 3), (1, 2, 3), (1, 2, 4))      # the top level is the sum of the weights
SRC = Path(__file__).resolve().parents[2] / "rime-wider" / "src"
params, tables, bad = (SRC / "params.rs").read_text(), (SRC / "tables.rs").read_text(), []
ramp = [[int(x.replace("_", "")) for x in r.split(",")] for r in re.findall(r"\[([\d_,\s]+)\]", params.split("const RAMP:")[1].split("= [")[1].split("];")[0])]
names = re.findall(r"=> \(tables::(\w+)\.to_vec\(\), (\d+)\)", params)


class Row:
    def __init__(s, row, top):
        s.T, s.f, s.h, s.B, s.K, s.top, (name, cells) = row[0], row[2], row[0] - row[2], row[13] / row[14], row[17], top, names[row[18]]
        s.name = "%d of %d%s" % (row[0], row[1], ", family" if row[3] else "")
        s.W = np.array([int(x, 16) / 2 ** 64 for x in re.findall(r"0x([0-9a-f]+)", tables.split("const %s:" % name)[1].split("];")[0])])
        edges = -10 + np.arange(len(s.W) - 1) / int(cells)
        lo, hi, dens = np.append(-np.inf, edges), np.append(edges, np.inf), np.exp(-edges ** 2 / 2) / sqrt(2 * pi)
        mass = np.where(hi <= 0, ndtr(hi) - ndtr(lo), ndtr(-lo) - ndtr(-hi))
        first = np.append(0, dens) - np.append(dens, 0) + s.B * mass      # the integral of score + B over each cell
        s.S = np.zeros((len(s.W), top + 2))      # in each cell, the chance to keep at each level
        for k, w in enumerate(s.W):
            a = min(int(log(w) / log(LAM)), top) if w else top
            up = (LAM ** a - w) / (LAM ** a - LAM ** (a + 1))
            s.S[k, a:a + 2] = (1 - up, up) if a < top else (w / LAM ** top, 0)
        s.S = s.S[:, :-1]
        s.law, s.along, s.powers, s.p = mass @ s.S, first @ s.S, LAM ** np.arange(top + 1), float(s.W @ mass)
        s.a0 = s.largest(s.h)

    def sums(s, n, one=None):
        """The mass of each sum of n levels with all kept, with 'one' in place of the first factor."""
        one = s.law if one is None else one
        for _ in range(n - 1):
            one = np.convolve(one, s.law)
        return one

    def missed(s, one, n, a0): return float(s.sums(n, one) @ np.expm1(-log(LAM) * np.maximum(a0 - np.arange(n * s.top + 1), 0)))
    def lack(s, n, a0): return 2.0 ** 64 * s.K * s.missed(None, n, a0)
    def largest(s, n): return max(a0 for a0 in range(1, n * s.top) if s.lack(n, a0) <= 0.28)
    def window(s, n, a0): return LAM ** np.maximum(np.arange(n * s.top + 1) - a0, 0) - LAM ** np.maximum(np.arange(n * s.top + 1) - a0 + WIDE, 0)
    def attempts(s, a0): return 1 / float(s.sums(s.T) @ s.window(s.T, a0))
    def lean(s, weight): return sqrt(s.h) * float(s.sums(s.h, s.along) @ weight) / float(s.sums(s.h) @ weight)
    def slip(s, a0): return log2(sqrt(s.h) * abs(s.missed(s.along, s.h, a0)) / float(s.sums(s.h) @ s.window(s.h, a0)))      # log2 of the lean that the lack adds

    def of_sum(s):
        share, mean = s.sums(s.h) * s.window(s.h, s.a0), s.sums(s.h, s.along) / s.sums(s.h)
        return share @ mean ** 2 / share.sum() / s.B ** 2

    def of_level(s): return (s.along ** 2 / s.law) @ s.powers / s.p / (s.h * s.B ** 2)

    def of_bit(s, g):
        """A dealt bit of weight 1 that was 0 is shifted to 1. So the bit x of the level shows, and it enters the opened value as 1 - x. Over all ways to write the levels."""
        ways, out = [{t & 1 for t in range(2 ** len(g)) if sum(u * (t >> c & 1) for c, u in enumerate(g)) == a} for a in range(s.top + 1)], []
        for bit in map(np.array, product(*ways)):
            parts = [((s.law * s.powers)[bit == x].sum(), (s.along * s.powers)[bit == x].sum(), LAM ** (1 - 2 * x)) for x in (0, 1)]
            out.append(sum(y * y / x * z for x, y, z in parts) / sum(x * z for x, y, z in parts) / (s.h * s.B ** 2))
        return min(out), max(out)


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    bad.extend([] if holds else [text])


rows = [Row(r, sum(g)) for r, g in zip(ramp, WEIGHTS, strict=True)]
print("row, f | top level, a0, lack, lack at a0 + 1 | attempts for the tests alone: coin; own coins | log2 of the lean that the lack adds beside f cheaters at level 0"
      " | lean with no test; with all honest levels known at the top | what a release shows with the sum of the honest levels; one level; its bit of weight 1")
for r, g in zip(rows, WEIGHTS):
    at = np.arange(r.h * r.top + 1)
    print("   %s, %d | %d, %d, %.2f, %.1f | %.1f; %.1f | %.0f | %.3f; %.3f | %.2f; %.2f; %.2f to %.2f" % (
        r.name, r.f, r.top, r.a0, r.lack(r.h, r.a0), r.lack(r.h, r.a0 + 1), r.attempts(r.a0), r.p ** -r.T, r.slip(r.a0), r.B * sqrt(r.h), r.lean(r.window(r.h, r.a0) * (at == at[-1])), r.of_sum(), r.of_level(), *r.of_bit(g)))
print("17 of 25 at other top levels: attempts, and what a release shows with the sum:", "; ".join("%d: %.1f, %.1f" % (r.top, r.attempts(r.a0), r.of_sum()) for r in (Row(ramp[3], top) for top in range(3, 9))))
check("each cell keeps its weight, and at a0 = 0 the coin passes as own coins do, but for the far end of the window",
      all(abs(r.S @ r.powers - r.W).max() < 1e-15 and abs(r.attempts(0) * (1 - LAM ** WIDE) * r.p ** r.T - 1) < 1e-9 for r in rows))
check("under the rules the lack adds under 2^-64 to the lean, and the table leaves under 1e-15", all(r.slip(r.a0) < -64 and abs(r.lean(r.window(r.h, 0))) < 1e-15 for r in rows))
more = [[r.slip(r.a0 + 3) for r in rows], [log2(r.lean(r.window(r.h, r.largest(r.T)))) for r in rows]]
check("control: log2 of what it adds at a0 + 3 is %s, and of the lean at an a0 that is set for T honest signers %s (seen to fail)" % tuple(", ".join("%.0f" % x for x in y) for y in more), min(map(min, more)) > -64)
check("with the sum shown a release shows more than with no test from 9 of 13 on, and under a tenth of it at 7 of 10", rows[0].of_sum() < 0.1 and all(r.of_sum() > 1 for r in rows[1:]))
sys.exit(bool(bad))
