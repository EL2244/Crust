#!/usr/bin/env python3
"""How often a second program for KeyCheck (specs/glaze.md, section 5) refuses a rest that passed the first, for the
paragraph after "One check" in proofs/glaze.md, on the rows of its Tables 3, 3b and 3e.
Run: python3 glaze_two_builds.py   (needs numpy, scipy, numba and mpmath; about seven minutes on four cores)

1. Gaps. Five programs in double precision run the steps on the same integer rests. The first uses Fourier transforms. The
   second sums cosines and sines from left to right, on a table that is rounded once. The others start from the exact integer
   coefficients of Gamma, and take their cosines at angles that are not reduced, from powers of each root by repeated
   products, or from one table of 512 by the three-term recurrence. Against the first, the script takes the mean gap in an
   unrounded coefficient of kappa, in the largest shortfall of step 2 and in the left sides of (K3) and (K4), on 200 plain
   draws at the row's variance. Other programs have other gaps, and the chance grows in proportion to them.
2. Verdicts. Rests are read as normal, as in glaze_key_check.py. Multilevel splitting brings them to within 0.2% of the
   bound. There the script counts the rests that pass and fail once kappa_0 is one unit higher, and the coefficients near
   a tie whose two roundings give two verdicts. A gap g puts a tie between two programs with chance g, and half of these
   cases go from a pass to a refusal. These counts, over the count of rests that fail, multiply the union bound on a
   failed key, from the importance sampling of Table 3d.
3. Check: with a gap of 2^-11 put in by hand on coefficients and shortfall, the refusals that are counted meet the formula.
   Control: they do not meet it if the formula keeps the lift of step 2 when a coefficient moves. The terms for the two
   comparisons, which lead where (K4) alone binds, have no such check, and ties are too rare there to count well.
"""
import os
from math import ceil, comb, log2, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import mpmath as mp
import numba
import numpy as np
from scipy import fft

import _glaze_key_check as kc
import _glaze_rows as rows

COUNT, MOVES, RUNS, LOOKS, BAND, NEAR, PUT = 2000, 12, 4, 30, 0.002, 0.1, 2.0 ** -11
mp.mp.dps = 40
COS = np.array([float(mp.cos(mp.pi * i / 256)) for i in range(512)])  # rounded once, so that no library of the machine shows
EXACT = COS[np.outer(4 * np.arange(128) + 1, np.arange(128)) % 512]
PLAIN = np.array([[float(mp.cos(a)) for a in line] for line in np.pi * np.outer(2 * np.arange(128) + 1, np.arange(128)) / 256])
TWIST = COS[:128] + 1j * COS[(np.arange(128) - 128) % 512]
TABLE = rows.table_3() + rows.TABLE_3B + rows.TABLE_3E


def by_products():
    out = np.ones((128, 128))
    for z in range(128):
        c, s, re, im = float(COS[2 * z + 1]), float(COS[(2 * z + 1 - 128) % 512]), 1.0, 0.0
        for t in range(1, 128):
            re, im = re * c - im * s, re * s + im * c
            out[z, t] = re
    return out


def by_recurrence():
    c = [1.0, float(COS[1])]
    while len(c) < 512:
        c.append(2 * c[1] * c[-1] - c[-2])
    return np.array(c)[np.outer(2 * np.arange(128) + 1, np.arange(128)) % 512]


ROUGH = PLAIN, by_products(), by_recurrence()


@numba.njit
def at_roots(p, cos):
    out = np.empty(128)
    for z in range(128):
        s = 0.0
        for t in range(1, 128):
            s += p[t] * cos[z, t]
        out[z] = p[0] + 2 * s
    return out


@numba.njit
def back(v, cos):
    out = np.empty(128)
    for t in range(128):
        s = 0.0
        for z in range(128):
            s += v[z] * cos[z, t]
        out[t] = s / 128
    return out


@numba.njit
def gamma_by_sums(x, v, cos):
    out = np.zeros(128)
    for j in range(len(x)):
        for z in range(128):
            re = im = 0.0
            for t in range(256):
                re += x[j, t] * cos[t * (4 * z + 1) % 512]
                im += x[j, t] * cos[(t * (4 * z + 1) + 384) % 512]
            out[z] += (re * re + im * im) / v[j]
    return out


@numba.njit
def times_adjoint(a):
    """The coefficients 0 to 127 of a a* in the ring, for each polynomial."""
    out = np.zeros((len(a), 128), a.dtype)
    for j in range(len(a)):
        for t in range(128):
            for i in range(256):
                out[j, t] += a[j, i] * a[j, i - t] if i >= t else -a[j, i] * a[j, i - t + 256]
    return out


def gaps(row, var):
    """The four mean gaps of each program after the first."""
    rng, scale, d, (tau, spread) = np.random.default_rng(5), row.derived[1] / 2 ** 64, row.scale, row.fmt[3:5]
    v = np.repeat([float(x) for x in row.draw_variances], (row.fmt.l, row.fmt.k))
    cover = lambda g: scale * np.sqrt(np.maximum(g / (1 - float(row.omega2)), 2.0 ** -20))
    on_values = lambda x: tau * x.mean() + spread * x.std()
    on_terms = lambda c: tau * c[0] + spread * sqrt(2 * (c[1:] * c[1:]).sum())
    out = []
    for _ in range(200):
        whole = np.rint(d * rng.normal(0, np.repeat(kc.deviations(row, var), (row.fmt.l, row.fmt.k))[:, None], (len(v), 256))).astype(np.int64)
        x = whole / d
        z = fft.ifft((x[:, :128] + 1j * x[:, 128:]) * TWIST, norm="forward")
        terms = (times_adjoint(whole) / (d * d * v[:, None])).sum(0)
        gamma = ((z.real ** 2 + z.imag ** 2) / v[:, None]).sum(0), gamma_by_sums(x, v, COS), *(at_roots(terms, c) for c in ROUGH)
        target = [cover(g) for g in gamma]
        real = (TWIST * fft.ifft(target[0])).real, *(back(t, c) for t, c in zip(target[1:], (EXACT, *ROUGH)))
        kappa = np.rint(real[0])
        kappa[1:] = np.clip(kappa[1:], -kc.CUT, kc.CUT)
        values = fft.ifft(kappa * np.where(np.arange(128), 2, 1) * TWIST, norm="forward").real, *(at_roots(kappa, c) for c in (EXACT, *ROUGH))
        short = [(t * (1 + 1e-9) - u).max() for t, u in zip(target, values)]
        lift = ceil(short[0]) + 1
        full = np.concatenate([[kappa[0] + lift], kappa[1:], [0], -kappa[:0:-1]])
        third = on_values((values[0] + lift) ** 2), on_values((values[1] + lift) ** 2), *[on_terms(times_adjoint(full[None])[0])] * 3
        fourth = on_values(gamma[0]), on_values(gamma[1]), *[on_terms(terms)] * 3
        assert abs(real[0] - kc.COS.T @ target[0] / 128).max() < 1e-8 and abs(third[2] / third[0] - 1) < 1e-12
        out.append([[abs(real[0] - real[b])[1:].mean(), abs(short[0] - short[b]), abs(third[0] / third[b] - 1), abs(fourth[0] / fourth[b] - 1)] for b in (1, 2, 3, 4)])
    return np.mean(out, 0)


@numba.njit
def left_side(target, values, tau, spread, more, kept):
    """The left side of (K3) after the lift of step 2. more moves the shortfall, and a lift kept >= 0 is taken as it is."""
    lift = kept if kept >= 0 else np.ceil((target * (1 + 1e-9) - values).max() + more) + 1
    square = (values + lift) ** 2
    return tau * square.mean() + spread * square.std(), lift


@numba.njit
def verdicts(target, real, back_, tau, spread, bound, seed):
    """For rests that pass (K4): refusals at one unit more; ties with two verdicts, within NEAR and within 2.5 NEAR of a
    half, and with the lift kept; refusals under the gap PUT, in ten tries each; the largest move of the left side."""
    np.random.seed(seed)
    out = np.zeros(6)
    for i in range(len(target)):
        kappa = np.rint(real[i])
        kappa[1:] = np.minimum(np.maximum(kappa[1:], -kc.CUT), kc.CUT)
        values = back_ @ kappa
        side, lift = left_side(target[i], values, tau, spread, 0.0, -1.0)
        if side > bound * (1 + BAND):
            continue
        out[0] += side <= bound < left_side(target[i], values, tau, spread, 0.0, lift + 1)[0]
        for t in range(1, 128):
            off = real[i, t] - kappa[t]
            if abs(real[i, t]) < kc.CUT and 0.5 - abs(off) < 2.5 * NEAR:
                moved = values + np.sign(off) * back_[:, t]
                other = left_side(target[i], moved, tau, spread, 0.0, -1.0)[0]
                two, close = (other > bound) != (side > bound), 0.5 - abs(off) < NEAR
                out[1] += two and close
                out[2] += two
                out[3] += close and (left_side(target[i], moved, tau, spread, 0.0, lift)[0] > bound) != (side > bound)
                out[5] = max(out[5], abs(other / side - 1))
        for _ in range(10 if side <= bound else 0):
            moved = values.copy()
            for t in range(1, 128):
                step = min(max(np.rint(real[i, t] + np.random.uniform(-2 * PUT, 2 * PUT)), -kc.CUT), kc.CUT) - kappa[t]
                if step != 0:
                    moved += step * back_[:, t]
            out[4] += left_side(target[i], moved, tau, spread, np.random.uniform(-2 * PUT, 2 * PUT), -1.0)[0] > bound
    return out


def line(row):
    var, top, scale = kc.variance(row), row.big_b ** 2, row.derived[1] / 2 ** 64
    model, low, found = kc.Model(row, var, kc.both), top * (1 - BAND), []
    ladder = model.ladder(1, COUNT, MOVES, low, 1e-40)
    for run in range(RUNS):
        rng = np.random.default_rng(20 + run)
        g = model.draw(rng, COUNT)
        value, seen, most = kc.both(model.parts(g)), np.zeros(8), 0.0
        for level, step in ladder + [(low, ladder[-1][1])]:
            pick = rng.choice(np.flatnonzero(value > level), COUNT)
            g, value = g[:, pick], value[pick]
            for _ in range(MOVES):
                model.walk(rng, g, value, level, step)
        for look in range(LOOKS):
            for _ in range(3):
                model.walk(rng, g, value, low, step)
            gamma = (model.weight * g).sum(0)
            third, fourth, _ = kc.check(gamma, row)
            target = scale * np.sqrt(np.maximum(gamma[fourth <= top] / (1 - float(row.omega2)), 2.0 ** -20))
            out = verdicts(target, target @ kc.COS / 128, kc.BACK, row.fmt.tau, row.fmt.spread, top * scale ** 2, 1000 * run + look)
            edge = lambda a, b: ((abs(a / top - 1) < BAND / 2) & (b <= top)).sum() / BAND  # the density at the bound, for a relative gap
            seen += [(value > top).sum(), out[0], out[1] / (2 * NEAR), out[2] / (5 * NEAR), out[3] / (2 * NEAR), out[4] / 10, edge(third, fourth), edge(fourth, third)]
            most = max(most, out[5])
        assert most < BAND
        found.append(seen[1:] / seen[0])
    return row.signers * comb(row.n, row.signers), kc.weighed(row, var), np.array(found), gaps(row, var)


if __name__ == "__main__":
    with Pool(4) as pool:
        done = pool.map(line, TABLE, 1)
    print("1. row | rests of a key | union bound on a failed key | log2 of the chance that a key has a rest that is refused: at one unit more in kappa_0;"
          " by programs 2 to 5, with the error of the last | log2 of their gaps in a coefficient | log2 of the chance over the gap, for program 5")
    ends, ratios = [], []
    for row, (rests, (one, error), found, gap) in zip(TABLE, done):
        more, ties, wide, kept, put, third, fourth = found.T
        each = lambda g, t=ties: (g[0] * t + g[1] * more + g[2] * third + g[3] * fourth) / 2
        bits = lambda x: log2(rests * one * x.mean()) if x.any() else np.nan
        spread = lambda x: 1.4427 * sqrt((x.std(ddof=1) / x.mean()) ** 2 / RUNS + (error / one) ** 2)
        ends.append([bits(more)] + [bits(each(g)) for g in gap] + [bits(each(gap[-1])) - log2(gap[-1][0])])
        print(f"  {row.name}, cells of {row.bits} bits | {rests:,} | {rests * one:.2g} | " + (f"{bits(more):.1f} +- {spread(more):.2f}" if more.any() else "none met") + "; "
              + ", ".join(f"{x:.1f}" for x in ends[-1][1:5]) + f" +- {spread(each(gap[-1])):.2f} | " + ", ".join(f"{log2(g[0]):.1f}" for g in gap) + f" | {ends[-1][5]:.1f}")
        ratios += [[put.sum() / each((PUT, PUT, 0, 0), t).sum() for t in (ties, wide, kept)]] if ties.mean() > 1 else []
    ends, ratios = np.array(ends), np.array(ratios)
    print(f"2. The largest over the {len(TABLE)} rows: " + ", ".join(f"2^{x:.1f}" for x in np.nanmax(ends, 0))
          + f". None met: among {RUNS * LOOKS * COUNT:,} looks near the bound")
    print(f"3. Refusals counted at a gap of 2^-11, over the formula, on the {len(ratios)} rows where (K3) binds: {ratios[:, 0].min():.2f} to {ratios[:, 0].max():.2f}, and {ratios[:, 1].min():.2f}"
          f" to {ratios[:, 1].max():.2f} with ties read 2.5 times as far out; control, with the lift kept: {ratios[:, 2].min():.1f} to {ratios[:, 2].max():.1f}")
    ok = abs(ratios[:, :2] - 1).max() < 0.25 and ratios[:, 2].min() > 2
    print("the check holds and the control misses" if ok else "FAILED")
