#!/usr/bin/env python3
"""What a widened latent takes off the level of a joint test: the share for T honest scores, flat rests, bounds on sources
and the common multiplier of ideas/test-hidden/glaze-shaped.md, and the falls on the rows of Tables 1 and 2 of proofs/glaze-shaped.md.
Run: python3 glaze_shaped_share.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute on four cores)

A level is the one at which Q_a delta is 0.25 for 2^72 attempts, on Glaze's comb, by the integral of _glaze_widened.py. Scores are
real numbers with uncut latents, and the best t and the bounds leave out the dither (under 10^-5 nat). B_0 is Glaze's bound, and a
widened score has B^2 = (1 + t) B_0^2, or the B of its row. An order is that of the saddle point of the integral.
A rest is flat if its polynomials are constants, and B_flat is the longest shift of a flat rest that passes the key check.
The bound (b), on normal sources, is the log moment of a score on 256 values at B_flat and its best t, read as a level of T honest scores.
The bound (c), on all sources, is s log(integral of F^(1/s)) by Hoelder's inequality, where F is the mean over c of the s-th power of the
shifted normal density, for a flat rest and c uniform among all challenges of the weight, with no filter on their spread.
The mean over c is exact, and the mean over the centre is sampled as a difference from the mean over a sphere.
A common multiplier is an ideal count, one honest score at the bound B_0 sqrt(T) and no cheaters, so it bounds the gain from above.
Its squared length is 256 t / kappa^2, and this is least for a flat kappa, with tau kappa^2 = T B_0^2.
Two columns compare with the rule 0.086 / T of the note, and part 4 takes the example B_0 = 0.138.
Levels of honest scores are checked by an integral over the density of the sum, with a plain exponential.
"""
from math import comb, exp, log, log1p, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import ive
from scipy.stats import chi

from _glaze_widened import BUDGET, D_GLAZE, MARGIN, QA, ROWS, Total, cheater, honest_mgf, level

COUNT = 40000
check = lambda text, ok: print("ok  " if ok else "FAIL", text)
moment = lambda d, s, t, b: d / 2 * (s * log1p(t) - np.log(1 + s * t)) - s * b * b / 2 + s * s * (1 + t) * b * b / (2 * (1 + s * t))
least = lambda d, s, b: minimize_scalar(lambda t: moment(d, s, t, b), bounds=(0, 0.05), method="bounded", options=dict(xatol=1e-12)).fun


def honest(signers, b, t, d=257):
    """The level of honest scores with the moment L_d, and the order."""
    total = Total(signers, b, t, signers, moment=lambda s: signers * moment(d, s, t, b))
    x = total.level(signers)
    f = lambda s: signers * moment(d, s, t, b) - s * x - log(s * (s - 1))
    return x, minimize_scalar(f, bounds=(0.9 * total.order, 1.1 * total.order), method="bounded").x


def best(signers, b, d=257):
    """The best t for honest scores, with its level and order."""
    unit = 10 * b / (d * sqrt(signers))
    x = minimize_scalar(lambda x: honest(signers, b, x * unit, d)[0], bounds=(0.4, 1.4), method="bounded", options=dict(xatol=1e-3)).x
    return (x * unit, *honest(signers, b, x * unit, d))


def line(signers, reach):
    """At B_0 sqrt(T) = reach: the plain level and order, and the best t with its level and order."""
    b = reach / sqrt(signers)
    return (*honest(signers, b, 0.0), *best(signers, b))


def direct(signers, b, t, near, d=257):
    """The level from the density of the sum, which is normal or by Lemma W1 (b) noncentral chi-square, for delta = E (exp(sum - level) - 1)+."""
    v, d = signers * b * b, d * signers
    x = np.linspace(near - 0.1, near + 5 * sqrt(v), 100001)
    if t:
        c, u = v * (1 + t) / t ** 2, np.maximum(d * log1p(t) / t - v / t + v * (1 + t) / t ** 2 - 2 * x / t, 1e-9)
        density = np.exp(-(np.sqrt(u) - sqrt(c)) ** 2 / 2 + (d / 4 - 0.5) * np.log(u / c)) * ive(d / 2 - 1, np.sqrt(c * u)) / t
    else:
        density = np.exp(-(x + v / 2) ** 2 / (2 * v)) / sqrt(2 * np.pi * v)
    return brentq(lambda y: log(QA * (density * np.maximum(np.expm1(x - y), 0)).sum() * (x[1] - x[0]) / BUDGET), near - 0.1, near + 0.1)


def sources(s, b, tau, seed, places=256):
    """The bound (b) less the bound (c) on the log moment, its standard error, and the mean of M / S - 1 in standard errors.
    M is the mean of exp(s b <g, c> / sqrt(tau)) over challenges on the first places, and S its mean over rotations of g."""
    def sphere(r2):
        term, total = np.ones_like(r2), np.ones_like(r2)
        for j in range(1, 200):
            term = term * s * s * b * b * r2 / (4 * j * (127 + j))
            total += term
        return total
    r = np.linspace(6, 30, 4801)
    base, rng, off, rest = (chi.pdf(r, 256) * sphere(r * r) ** (1 / s)).sum() * (r[1] - r[0]), np.random.default_rng(seed), [], []
    for _ in range(COUNT // 5000):
        g = rng.normal(size=(256, 5000))
        e = np.zeros((tau + 1, 5000))
        e[0] = 1
        for w in np.cosh(s * b / sqrt(tau) * g[:places]):
            e[1:] += e[:-1] * w
        whole = sphere((g * g).sum(0))
        x = e[tau] / comb(places, tau) / whole - 1
        off.append(x)
        rest.append(whole ** (1 / s) * ((1 + x) ** (1 / s) - 1 - x / s))
    off, rest = np.concatenate(off), np.concatenate(rest)
    return least(256, s, b) - s * (log(base + rest.mean()) - b * b / 2), s * rest.std() / sqrt(COUNT) / base, off.mean() / off.std() * sqrt(COUNT)


def passes(r, square):
    """Glaze's key check on a flat rest with tau kappa^2 = square and Gamma = (1 - omega^2) kappa^2."""
    return square <= r.b0 ** 2 and square * (1 - r.omega2) <= r.b0 ** 2 - D_GLAZE ** 2


def row(job):
    seed, r = job
    signers, b0, t = r.signers, r.b0, r.t
    plain, wide = level(signers, b0, 0.0), level(signers, r.b, t)
    h0, h1 = level(signers, b0, 0.0, signers), level(signers, r.b, t, signers)
    flat, reach = sqrt(min(b0 ** 2, (b0 ** 2 - D_GLAZE ** 2) / (1 - r.omega2))), b0 * sqrt(signers)
    common, bound, (l0, _, _, l1, _) = best(1, reach), best(signers, flat, 256), line(signers, 0.5)
    again = [direct(signers, b0, 0.0, h0) - h0, direct(signers, r.b / sqrt(1 + t), t, h1) - h1, direct(signers, flat, bound[0], bound[1], 256) - bound[1],
             direct(1, reach, common[0], common[1]) - common[1], honest(1, reach, 0.0)[0] - h0]
    return dict(plain=plain, wide=wide, h0=h0, h1=h1, flat=flat, even=best(signers, b0)[1], bound=bound, line=1 - l1 / l0, common=common, again=again,
                more=[x - y - (signers - 1) * MARGIN for x, y in ((plain, h0), (wide, h1))], sources=sources(bound[2], flat, r.base.fmt.tau, seed))


if __name__ == "__main__":
    counts, reaches = (1, 2, 3, 4, 5, 7, 9, 11, 13, 17, 20, 200), (0.5, 0.2, 0.65)
    with Pool(4) as pool:
        lines = dict(zip([(n, x) for n in counts for x in reaches], pool.starmap(line, [(n, x) for n in counts for x in reaches])))
        rows = pool.map(row, enumerate(ROWS), 1)
    name = lambda r: "%s, Table %d" % (r.name, 1 if r.kind == "own" else 2)
    share = lambda n, x: 100 * (1 - lines[n, x][3] / lines[n, x][0])

    print("1. T honest scores at B_0 sqrt(T) = 0.5")
    print("T | level, plain and at the best t | best t | share of the level, % | T times the share | 8.6 / T | share at B_0 sqrt(T) = 0.2 and 0.65")
    for n in counts:
        l0, _, t, l1, _ = lines[n, 0.5]
        print("%d | %.4f, %.4f | %.5f | %.3f | %.2f | %.3f | %.3f, %.3f" % (n, l0, l1, t, share(n, 0.5), n * share(n, 0.5), 8.6 / n, share(n, 0.2), share(n, 0.65)))
    for x in sorted(reaches):
        z = (lines[1, x][0] + x * x / 2) / x
        print("at B_0 sqrt(T) = %.2f the plain level lies z = %.2f deviations over the mean of the sum, and z^2 / 1028 = %.4f" % (x, z, z * z / 1028))

    print("\n2. The rows, with T - 1 cheaters at the m_1 and B of the row")
    print("row | level, plain and widened | fall, nat | share of Glaze's printed level, % | over the share in part 1 at this T | 8.6 / T over the share | attempts times"
          " | fall for honest scores, nat and % | cheaters' excess beside the margin, plain and widened | margin over margin and excess, widened")
    for r, x in zip(ROWS, rows):
        fall, margin = x["plain"] - x["wide"], (r.signers - 1) * MARGIN
        part = 100 * fall / r.level0
        print("%s | %.4f, %.4f | %.4f | %.2f | %.2f | %.2f | %.3f | %.4f, %.3f | %.4f, %.4f | %.2f"
              % (name(r), x["plain"], x["wide"], fall, part, part / x["line"] / 100, 8.6 / r.signers / part, exp(-fall),
                 x["h0"] - x["h1"], 100 * (1 - x["h1"] / x["h0"]), *x["more"], margin / (margin + x["more"][1])))

    print("\n3. Flat rests, the bound on normal sources, and one multiplier for all signers")
    print("row | B_0 | omega^2 | B_flat^2 under B_0^2, % | fall of the level of honest scores, %: best t at D_0 = 0.016, bound"
          " | left open, %: beside this best t, beside the row | common multiplier: t, fall in %, attempts times, squared length")
    for r, x in zip(ROWS, rows):
        even, own, bound, one = (100 * (1 - y / x["h0"]) for y in (x["even"], x["h1"], x["bound"][1], x["common"][1]))
        x["open"] = bound - even, bound - own
        print("%s | %.4f | %.5f | %.2f | %.3f, %.3f | %.3f, %.3f | %.4f, %.2f, %.3f, %.0f"
              % (name(r), r.b0, r.omega2, 100 * (1 - (x["flat"] / r.b0) ** 2), even, bound, *x["open"], x["common"][0], one, exp(x["common"][1] - x["h0"]),
                 256 * x["common"][0] * r.base.fmt.tau / (r.signers * r.b0 ** 2)))
    none = [x for r, x in zip(ROWS, rows) if passes(r, r.b0 ** 2)]
    print("a flat rest has no pad on %d of %d rows, where the bound leaves at most %.3f%% of the level open beside the best t and %.3f%% beside the row;"
          " on the others at most %.2f%% and %.2f%%" % (len(none), len(rows), *(max(x["open"][j] for x in y) for y in (none, rows) for j in (0, 1))))
    r = next(r for r in ROWS if r.name == "65; 17 of 17")
    print("65; 17 of 17: a constant in the first place passes up to %.1f" % sqrt(r.b0 ** 2 * (1 - r.omega2) * float(r.base.draw_variances[0]) / r.base.fmt.tau))

    s = round(best(13, 0.138)[2], 1)
    print("\n4. Log moments of one score at B_0 = 0.138 and the order %.1f of 13 honest scores at the best t (%.1f at t = 0)" % (s, honest(13, 0.138, 0.0)[1]))
    print("Glaze %.4f, best t %.4f, bound (b) %.4f" % (moment(257, s, 0.0, 0.138), least(257, s, 0.138), least(256, s, 0.138)))

    print("\n5. All sources, for one signer at B_flat and the order of the bound (b), on %d samples for each row" % COUNT)
    print("row | order | gain of the bound (b) on the plain log moment | bound (b) less bound (c), standard error | this gap as a share of the level, %")
    for r, x in zip(ROWS, rows):
        (_, lv, s), (gap, error, _) = x["bound"], x["sources"]
        print("%s | %.1f | %.4f | %.1e, %.0e | %.5f" % (name(r), s, moment(256, s, 0.0, x["flat"]) - least(256, s, x["flat"]), gap, error, 100 * r.signers * gap / (s * lv)))

    print()
    for n in (1, 13):
        l0, _, t, l1, _ = lines[n, 0.5]
        a, b = direct(n, 0.5 / sqrt(n), 0.0, l0), direct(n, 0.5 / sqrt(n), t, l1)
        check("T = %d: the densities give the levels %.4f and %.4f, within 0.001 of part 1" % (n, a, b), abs(a - l0) < 1e-3 and abs(b - l1) < 1e-3)
    check("on each row they meet the plain and widened levels of honest scores, the bound (b) and the multiplier within 0.001, and one score at B_0 sqrt(T) has the plain level",
          max(abs(y) for x in rows for y in x["again"]) < 1e-3)
    worse = honest(13, 0.5 / sqrt(13), 3 * t)[0]
    check("control: 13 honest scores at three times the best t have the level %.4f, above the plain %.4f" % (worse, l0), worse > l0)
    check("a flat rest passes the key check just under B_flat and fails just over it", all(passes(r, 0.9999 * x["flat"] ** 2) and not passes(r, 1.0001 * x["flat"] ** 2) for r, x in zip(ROWS, rows)))
    r = ROWS[6]
    more = level(r.signers, r.b, r.t, moment=lambda s: honest_mgf(s, r.b, r.t) + (r.signers - 1) * (cheater(s, r.b, r.t) - s * MARGIN)) - rows[6]["h1"]
    check("%s: cheaters with no margin raise the level of honest scores by %.4f, the excess of part 2" % (r.name, more), abs(more - rows[6]["more"][1]) < 1e-4)
    check("the samples of M / S - 1 have a mean within four standard errors of 0, and each gap is positive", all(abs(x["sources"][2]) < 4 and x["sources"][0] > 0 for x in rows))
    gap, error, _ = sources(rows[6]["bound"][2], r.b0, 49, 99, 64)
    check("control: with challenges on the first 64 places only, the gap at %s is %.3f +- %.3f" % (r.name, gap, error), gap > 0.05)
