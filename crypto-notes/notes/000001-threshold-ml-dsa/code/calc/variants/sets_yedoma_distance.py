"""Yedoma on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-yedoma.md): log2 of bounds on the three means over a uniform A.

Run: python3 sets_yedoma_distance.py          (about five minutes)

The sums are those of exact_seeds_distance.py, with k rows, l columns, the range of the nonce, the cell and the near ranges as parameters.
Controls: ML-DSA-65 returns that script's figures, and one fresh polynomial, or a window that is too narrow, gives an empty bound.
"""
import math
import sys
from math import log2

import numpy as np

import exact_seeds_distance as D
from exact_seeds_distance import RHO, Envelope, binomial, capped, free, hist, ladd, lC, lse, n, q, shape, total
from _sets import Set

bad = []
NEAR = {44: (512, 560), 65: (1024, 1024), 87: (512, 512)}      # near values of y and of the low part (on ML-DSA-44 a range that holds the near values of each cell)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


class Means:
    def __init__(s, name, near=None):
        S = s.S = Set(name); s.k, s.l, s.Y, s.G, (s.ny, s.nw) = S.K, S.L, 2 * S.G1, 2 * S.G2, near or NEAR[name]
        s.chi = s.ny / s.Y; s.KY = 70 if name == 65 else s.least(256 * s.l, s.chi, 300)

    def least(s, N, chi, bits): return next(j for j in range(N) if lse(binomial(N, chi)[j + 1:]) < -bits)

    def term(s, t, g, f, fine, L):
        ug, uf = g.logU(t, fine), f.logU(t, fine); tf = ladd(0, uf)
        return lC(n, t) - L * t * log2(q) + L * ladd(0, ug) + (s.k * tf + log2(1 - 2**(-s.k * tf)) if tf > 1e-6 else uf + log2(s.k + 1e-4))

    def squares(s, L, Wy, chi, Ww, costs):
        made, grid = {}, []
        for ty in ((-24, -22, -20, -18, -16, -14, -12, -10) if chi else (None,)):
            ry = min(2.0**ty, chi) if chi else 0.0
            for rw, c in costs:
                grid.append((free(256 * L, chi, ry, s.KY) + c, made.setdefault((0, ry), Envelope(shape(Wy)[1], None, ry, q / Wy)), made.setdefault((1, rw), Envelope(shape(Ww)[1], None, rw, q / Ww))))
        return lambda t: min(0.5 * (c + s.term(t, g, f, False, L)) for c, g, f in grid)

    def report(s, name, per, extra):
        gap, worst = total(per.values()), max(per, key=per.get); all_ = total([gap] + extra)
        print(f"{s.S.name}, {name}: sum {math.ceil(gap)} (s = {worst} decides, s = 256 gives {math.ceil(per[n])}), " + "".join(f"tail {math.ceil(e)}, " for e in extra) + "bound " + (f"2^{math.ceil(all_)}" if all_ < 0 else "empty"), flush=True)
        return all_

    def exact_tests(s):
        F, SG = 2 * s.S.BETA + 1, D.SG
        env = lambda W, j: np.minimum(W, j * np.sin(np.minimum(W * SG.th / j, np.pi / 2)) / SG.sth)
        g, f = np.minimum(1, (env(s.Y - F, 1) + env(F, 3)) / s.Y), np.minimum(1, (env(s.G - F, 2) + env(F + 1, 4)) / s.G)
        fall = lambda a: np.maximum.accumulate(a[::-1])[::-1]
        eg, ef = Envelope(hist(g), fall(g), 0.0), Envelope(hist(f), fall(f), 0.0)
        return s.report("exact tests", {t: s.term(t, eg, ef, True, s.l) for t in range(1, n + 1)}, [])

    def window(s, b, P, bits):
        """The low part under a sum of P masks of b bits. The cap on opened places is the least with a tail under 2^-bits."""
        W, N = 2**b, 256 * s.k; chip = (s.nw + W + P * (W - 1)) / s.G; K, pmf, Wy = s.least(N, chip, bits), binomial(N, chip), s.Y - s.ny
        g, f = Envelope(shape(Wy)[0], shape(Wy)[2], s.chi), Envelope(shape(W)[0], shape(W)[2], chip)
        many = s.squares(s.l, Wy, s.chi, W, [(r, capped(N, pmf, K, r)) for r in {min(r, chip) for r in RHO + [2.0**-4, 2.0**-3]}])
        per = {t: min(s.term(t, g, f, True, s.l) if t <= 160 else math.inf, many(t) if t >= 24 else math.inf) for t in range(1, n + 1)}
        return s.report(f"gate of {P} masks 2^{b}, mean places {N * chip:.1f}, caps {K} and {s.KY}", per, [lse(pmf[K + 1:]), lse(binomial(256 * s.l, s.chi)[s.KY + 1:])]), K

    def hidden(s, L, T0, K, shown=False):
        """shown: the near places of the fresh polynomials show too."""
        N, chip, Ww, kept, bits = 256 * s.k, (s.S.CELLS * s.nw + 1) / q, s.G - s.nw, s.l - L, log2(s.Y)
        Wy, chi = (s.Y - s.ny, s.chi) if shown else (s.Y, 0.0); KY, s.KY = s.KY, s.least(256 * L, s.chi, 230)
        g, f = Envelope(shape(Wy)[0], shape(Wy)[2], chi), Envelope(shape(Ww)[0], shape(Ww)[2], chip)
        many = s.squares(L, Wy, chi, Ww, [(r, free(N, chip, r, K)) for r in {min(r, chip) for r in RHO}])
        lost = total([lC(n, t) - bits * kept * t + s.k / 2 * t * log2(q) for t in range(T0 + 1)])
        per = {t: min(s.term(t, g, f, True, L) if t <= 200 else math.inf, many(t) + lost if t >= 8 else math.inf) for t in range(1, n + 1)}
        KY, s.KY = s.KY, KY
        return s.report(f"fresh polynomials {L}" + f", near places shown, cap {KY}" * shown + f", T0 {T0}, cap {K}, factor 2^{math.ceil(lost)}", per,
                        [lC(n, T0 + 1) - bits * kept * (T0 + 1), lse(binomial(N, chip)[K + 1:])] + [lse(binomial(256 * L, s.chi)[KY + 1:])] * shown)

    def half(s, T0, K, shown=False):
        """One fresh polynomial and the even coefficients of another (a sketch, as in exact_seeds_distance.py)."""
        N, chip, Ww, kept, bits, lq = 256 * s.k, (s.S.CELLS * s.nw + 1) / q, s.G - s.nw, s.l - 2, log2(s.Y), log2(q)
        Wy, chi = (s.Y - s.ny, s.chi) if shown else (s.Y, 0.0); KY = s.least(384, s.chi, 200)
        lost = total([lC(n, t) - bits * kept * t + s.k / 2 * t * lq for t in range(T0 + 1)])
        def part(t, g, f, fine):
            uf = f.logU(t, fine); tf = ladd(0, uf); w = s.k * tf + log2(1 - 2**(-s.k * tf)) if tf > 1e-6 else uf + log2(s.k + 1e-4)
            sets = [lC(128, u) + lC(u, t - u) + 2 * u - t - u * lq + u * log2(g.S(128 / u)) for u in range(-(-t // 2), min(t, 128) + 1)]
            return total(sets) - t * lq + ladd(0, g.logU(t, fine)) + w
        g, f = Envelope(shape(Wy)[0], shape(Wy)[2], chi), Envelope(shape(Ww)[0], shape(Ww)[2], chip)
        gs = [(free(384, chi, r, KY), Envelope(shape(Wy)[1], None, r, q / Wy)) for r in ([2.0**-x for x in (22, 20, 18, 16, 14, 12)] if chi else [0.0])]
        fs = [(free(N, chip, r, K), Envelope(shape(Ww)[1], None, r, q / Ww)) for r in {min(r, chip) for r in RHO[::2]}]
        per = {t: min(part(t, g, f, True) if t <= 200 else math.inf, min(0.5 * (a + c + part(t, g2, f2, False)) for a, g2 in gs for c, f2 in fs) + lost if t >= 8 else math.inf) for t in range(1, n + 1)}
        return s.report("one and a half fresh polynomials" + ", near places shown" * shown + f", T0 {T0}, cap {K}", per, [lC(n, T0 + 1) - bits * kept * (T0 + 1), lse(binomial(N, chip)[K + 1:])] + [lse(binomial(384, s.chi)[KY + 1:])] * shown)


if __name__ == "__main__":
    m = Means(65); a, (b, K), c = m.exact_tests(), m.window(10, 13, 215), m.hidden(2, 3, 70)
    check("ML-DSA-65 returns -399.5, -216 with the cap 196, and -191", round(a, 1) == -399.5 and math.ceil(b) == -216 and K == 196 and math.ceil(c) == -191)
    check("65: with the near places of the fresh part shown, under 2^-191", m.hidden(2, 3, 70, True) < -191)
    m = Means(87); e, w = m.exact_tests(), [m.window(8, P, 260) for P in (2, 5, 9, 13)]
    check("87: under 2^-506, and under 2^-235 at 8 bits with caps up to 136", e < -506 and max(x[0] for x in w) < -235 and max(x[1] for x in w) == 136)
    for b, P in ((10, 13), (9, 13), (7, 9)): m.window(b, P, 260)
    check("87: two fresh polynomials give under 2^-195", m.hidden(2, 2, 60, True) < -195)
    m.hidden(2, 2, 60); m.hidden(3, 3, 70, True)
    o = Means(87, (1024, 1024)); check("87 on the circuits for 65, with 1,024 near values: under 2^-250 at 10 bits, 2^-230 at 8, and 2^-190", o.window(10, 13, 260)[0] < -250 and o.window(8, 13, 260)[0] < -230 and o.hidden(2, 2, 75) < -190)
    check("control, 87: one fresh polynomial, or a window of 2^5, is empty", m.hidden(1, 2, 60, True) > 0 and m.window(5, 9, 260)[0] > 0)
    m = Means(44); e, w = m.exact_tests(), [m.window(9, P, 200) for P in (2, 5, 9, 13)]
    check("44: under 2^-315, and under 2^-171 at 9 bits with caps up to 179", e < -315 and max(x[0] for x in w) < -171 and max(x[1] for x in w) == 179)
    for b, P in ((10, 13), (8, 13), (7, 9)): m.window(b, P, 200)
    check("44: two fresh polynomials give under 2^-172", m.hidden(2, 6, 60, True) < -172)
    m.hidden(2, 6, 60); m.half(5, 55); m.half(4, 50, True)
    check("control, 44: one fresh polynomial, or a window of 2^6, is empty", m.hidden(1, 2, 60, True) > 0 and m.window(6, 9, 200)[0] > 0)
    sys.exit(1 if bad else 0)
