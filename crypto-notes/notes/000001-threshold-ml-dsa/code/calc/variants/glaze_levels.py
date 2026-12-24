#!/usr/bin/env python3
"""The level Lambda of Glaze's test for honest scores, for cheaters in forced shells and for cheaters with a free radius
(proofs/glaze.md, Reading the bound; ideas/test-hidden/glaze.md, A coin forces the latent).
Run: python3 glaze_levels.py   (from code/calc/variants; about two minutes; needs numpy, scipy)

The level is the least Lambda with Q_a (1 + 10^-5) E[delta + delta''] <= 0.274, the bound that the proof takes on all rows, by
the integrals of glaze_z.py. delta' is left out, since a longer chain makes it small at any level. Honest: T normal scores.
Shells: one honest signer and T - 1 cheaters of Lemma 3. Choice alone: the same with no margin, beta = 1 and no rounding of
the rotation, which leaves the choice of the radius inside its shell. Free: as shells, with one shell from 0 to the top end of
the relation. The second part takes T and B from each row of Table 3.
Checks: a tilted convolution on a grid of scores gives the same delta, the row for 11 of 15 returns its value in
glaze_z.out, and the level of each row lies just over the one for shells. Controls: cheaters at the honest level, and a free radius at the level for shells, break the budget.
"""
from math import exp, log, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

source = Path(__file__).with_name("glaze_z.py")
Z = {"__file__": str(source)}
exec(source.read_text().split("c_sup, gap, rho = comb_constants()")[0], Z)
QA, LOW, HIGH, BETA, MARGIN, R1, LN2 = (Z[x] for x in ("QA", "LOW", "HIGH", "BETA", "MARGIN", "R1", "LN2"))
BUDGET, C_SUP = 0.274, Z["comb_constants"]()[0]
SHELLS, FREE = (LOW, HIGH), (0 * LOW, 0 * HIGH + HIGH[-1])  # all 63 places of the mixture hold the one shell
ok = True


def line(good, text):
    global ok
    ok = ok and good
    print(("ok    " if good else "FAILS ") + text)


def lost(b, lam, t, h, ends, slack=True):
    """Q_a (1 + 10^-5) E[delta + delta''] with h honest signers and t - h cheaters on these ends."""
    margin, beta = (MARGIN, BETA) if slack else (0, 1)
    moment = exp(Z["log_mx"](np.array([1 + 0j]), b, t, h, margin, *ends, beta, dither=slack)[0].real)
    return QA * (1 + 1e-5) * (Z["e_delta"](b, lam, t, h, margin, *ends, beta, dither=slack)[0] + C_SUP * exp(-lam) * moment * h * Z["outside"](b))


def level(b, t, h, ends, slack=True):
    scale = 9.5 * b * sqrt(t)
    return brentq(lambda lam: log(lost(b, lam, t, h, ends, slack) / BUDGET), 0.85 * scale, (1.15 if ends is SHELLS else 1.75) * scale, xtol=1e-5)


def on_grid(b, lam, t, ends, step=1e-4, size=2 ** 18):
    """E[delta] at one honest signer, by a convolution of the laws tilted by exp(s y) on cells of this step. The term Y(G),
    of deviation 2e-4, enters by its moment generating function."""
    s, y = Z["saddle"](b, lam, t, 1, MARGIN, *ends, BETA), (np.arange(size) - size // 2) * step
    z, one = s - 2j * pi * np.fft.rfftfreq(size, step), 0
    g = sqrt(pi / 2) * BETA * b * 2.0 ** -14
    for chance, low, high in zip(Z["CHANCE"], *ends):
        reach = BETA * b * np.where(y > 0, high, max(low, 1e-9))
        mass = np.exp(Z["LOG_CU"] + 127 * np.log1p(-np.minimum((y / reach) ** 2, 1 - 1e-16)) + s * y) * step / reach
        middle = size // 2
        mass[middle] = exp(Z["LOG_CU"]) * step / (2 * BETA * b) * (1 / high + (1 / low if low else 0)) + (0 if low else 0.5)
        small = np.exp((z * high * g) ** 2 / 2) * ndtr(z * high * g) + np.exp((z * low * g) ** 2 / 2) * ndtr(-z * low * g)
        one = one + chance * np.fft.rfft(np.fft.ifftshift(mass)) * np.where(abs(z * high * g) < 3, small, 0)
    v = b * b + R1 * R1
    rest = -z * v / 2 + z * z * v / 2 + z * ((t - 1) * (MARGIN - b * b / 2) - lam)
    tilted = np.fft.fftshift(np.fft.irfft((one / one[0]) ** (t - 1) * np.exp(rest - rest[0]), size))
    points = np.sort(np.concatenate([k * LN2 - Z["EPS"] for k in range(1, 13)]))
    masses = np.repeat(2.0 ** np.arange(12) / 128, 128)  # the terms K = -1, -2, ... of the comb, at -points
    tail = np.cumsum((tilted * np.exp(-s * np.maximum(y, -1)))[::-1])[::-1]
    above = np.interp(points, y - step / 2, tail)
    return exp((t - 1) * log(one[0].real) + rest[0].real) * float(masses @ above)


def four(b, t):
    """The four levels, and by how many percent the last three lie over the first."""
    x = level(b, t, t, SHELLS), level(b, t, 1, SHELLS), level(b, t, 1, SHELLS, False), level(b, t, 1, FREE)
    return x, [100 * (y / x[0] - 1) for y in x[1:]]


with np.errstate(all="ignore"):
    b, t = 0.13, 11
    (honest, shells, alone, free), over = four(b, t)
    print("1. T = 11, B = 0.13 | level: honest %.4f, shells %.4f (%.1f%% over), choice alone %.4f (%.1f%%), free radius %.3f (%.1f%%)"
          % (honest, shells, over[0], alone, over[1], free, over[2]))
    print("      a radius that is free between the two outer ends: %.3f" % level(b, t, 1, (0 * LOW + LOW[0], FREE[1])))
    for name, lam, ends in (("shells", shells, SHELLS), ("free radius", free, FREE)):
        x, y = QA * Z["e_delta"](b, lam, t, 1, MARGIN, *ends)[0], QA * on_grid(b, lam, t, ends)
        line(abs(x / y - 1) < 2e-3, "%s: Q_a delta is %.4f by the integral and %.4f on the grid" % (name, x, y))
    row = lost(Z["b_on_scale"](136), 4.26, 11, 1, SHELLS)
    printed = float(next(x for x in source.with_suffix(".out").read_text().splitlines() if x.startswith("11 of 15")).split()[10])
    line(abs(row - printed) < 1e-4, "11 of 15 at its level: %.4f, and %.4f in glaze_z.out" % (row, printed))
    x, y = lost(b, honest, t, 1, SHELLS), lost(b, shells, t, 1, FREE)
    line(x > 2 * BUDGET and y > 1e6, "controls: cheaters at the honest level lose %.2f, and a free radius at the level for shells 2^%.0f" % (x, log(y) / LN2))
    print("2. T of N | B | level of the row | honest | shells, % over | choice alone, % over | free radius, % over")
    seen = []
    for t, n, _, _, bt, lh, _ in Z["rows"]():
        x, over = four(Z["b_on_scale"](bt), t)
        seen.append(over)
        line(x[1] <= lh / 100 < x[1] + 0.02, "%d of %d | %.3f | %.2f | %.3f | %.3f, %.1f | %.3f, %.1f | %.3f, %.0f"
             % (t, n, bt / 1000, lh / 100, x[0], x[1], over[0], x[2], over[1], x[3], over[2]))
    print("      over the rows: shells %.1f to %.1f%%, choice alone %.1f to %.1f%%, free radius %.0f to %.0f%%" % tuple(np.sort(seen, 0)[[0, -1]].T.ravel()))
print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
