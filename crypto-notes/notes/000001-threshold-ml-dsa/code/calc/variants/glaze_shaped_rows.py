#!/usr/bin/env python3
"""Theorem W of proofs/glaze-shaped.md: the rows of Table 1 and the centred rows of Table 2, the loss, and the figures in its proof.
Run: python3 glaze_shaped_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

All is floating point. Rows, budget, level and tails are in _glaze_widened.py, and density, curvature and shift are the programs of
glaze_joined_rows.py. B is read as printed, and b / S lies under it by less than 3e-6. The ripple is read on a grid, with the smoothing
factor taken as 1, and the event B at the best point of a grid of s. Bounds in the tables are rounded up. An honest failure adds the
bounds 2^-185.3 for a long entry and 2^-189.7 for a long norm (proofs/glaze.md, Fixed point). The loss is log2 of the factors and powers
at an advantage of 2^-192, with the factor 1.0003 and with Lambda_s by the formula of Lemma 11 at the row's h_max, whose step to this
form is a sketch. It leaves out Lambda_grid, under 2^-16 nat on Table 1, and the powers of the smoothing factor, under 2^-31 nat.
Part 8 serves ideas/test-split/rime-capped-levers.md. It holds B at the row's value for all counts of attempts and leaves D_0 at 0.016.
"""
from fractions import Fraction
from math import comb, log2
from multiprocessing import Pool

from scipy import stats
from scipy.optimize import minimize_scalar

import glaze_joined_rows as joined
from _glaze_widened import *

H = lambda m: (9 ** m - 1) // 2
WEIGHT = ceil((0.00362 / UNIT - H(10)) / 4)
SLACK, OLD_SLACK = H(10) + 4 * WEIGHT, H(10) + 4 * int(re.search(r"SLACK_UNITS: i64 = [\d_]+ \+ 4 \* ([\d_]+);", gr.PARAMS).group(1).replace("_", ""))
LOW, HIGH, ENDS, BETA, R1 = J.LOW, J.HIGH, J.ENDS, J.BETA, J.R1
EPS = 2.0 ** -40.5
ORDER = sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * EPS * EPS))
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def scale(b):
    """m_0, the scale S and the integer b, for B in units of 10^-5."""
    m0 = -(-702 * b // 10 ** 6)
    s = Fraction(9 ** 6 * 6 * 2 ** 128 // (m0 * 12786308645202655660), 2 ** 64)
    return m0, s, math.floor(s * b / 10 ** 5)


def slack_part(b, t, slack):
    m0, s, _ = scale(round(b * 1e5))
    return J.slack_fails(b, float(s), m0, t, slack * UNIT, BITS)


failure = lambda b, t, slack: log2(sum(2.0 ** (x + 200) for x in (slack_part(b, t, slack), -185.3, -189.7))) - 200
rounding = lambda r, cut=0.01: r.signers - 1 - cut ** 2 / (2 * (r.signers - 1) * (HIGH[-1] * BETA * r.b * 2.0 ** -15) ** 2) / LN2


def third_part(r, level):
    """log2 of a floor on the chance that a round for f_3 accepts, from min(1, e^x) >= e^x - e^(2x)/4."""
    b, t, c, n = r.b, r.t, constant(r.b, r.t), r.signers
    least = min(c - t * lo * lo / 2 for lo in LOW)
    most = max(cheater(2.0, b, t, shells=([lo], [hi], [1.0]))[0].real for lo, hi in zip(LOW, HIGH))
    rad = np.concatenate([np.linspace(ENDS[0] - 6, ENDS[0], 3001), np.linspace(ENDS[-1], ENDS[-1] + 6, 3001)])
    w = stats.chi.logpdf(rad, 257)
    w = np.concatenate([w[:3001] - logsumexp(w[:3001]), w[3001:] - logsumexp(w[3001:])]) - LN2
    one, two = logsumexp(w + c - t * rad * rad / 2), logsumexp(w + 2 * (c - t * rad * rad / 2) + 4 * b * b * rad * rad / 514)
    both = lambda h: ((n - h) * least + one - level, (n - h) * most + two + (h - 1) * honest_mgf(2.0, b, t) + R1 * R1 - 2 * level)
    return min(log2(0.99 * (exp(e1) - exp(e2) / 4) - 2.0 ** -r.chain) for e1, e2 in map(both, r.honest))


samplers = lambda h, mask=1280: QA * (h * 2.0 ** -80.8 + comb(h, 2) * mask * 2.0 ** -105.1) + 2.0 ** -73.9
corollary = lambda h: samplers(h) / LN2 + 192 / 2 ** 14
loss = lambda z, h: z / LN2 + 2 * 192 / ORDER + 3 * h * 2.0 ** -13 / LN2 + log2(1.0003) + corollary(h)
terms = lambda r: log2(QA * (float(P) ** -4 + r.signers * 2.0 ** -169.9 + r.honest[-1] * (2.0 ** -165 + 2.0 ** -209) + 2.0 ** -190 + 2.0 ** -221) + 2.0 ** -165)


def figures(r):
    fall = r.fall
    lv, hs, n, total = up(r.level0 - fall, 3), r.honest, r.chain, Total(r.signers, r.b, r.t)
    at = lambda m1: level(r.signers, sqrt((1 + STEP * m1) * r.b0 ** 2 + r._replace(m1=m1).more), STEP * m1)
    best = minimize_scalar(at, bounds=(0.6 * r.m1, 1.4 * r.m1), method="bounded", options=dict(xatol=1))
    plain = Total(r.signers, r.b0, 0.0)
    return dict(level=lv, fall=fall, z=total.z_less_1(lv, n, hs), worst=max(hs, key=lambda h: sum(total.parts(lv, n, h))), parts=total.parts(lv, n, 1),
                again=(Total(r.signers, r.b, r.t, line=3.0).delta(lv), Total(r.signers, r.b, r.t, nodes=80).delta(lv)),
                lower=total.z_less_1(lv - 0.05, n, hs), split=total.split(lv, n, hs), old=total.cut(11, -12, hs), deep=total.deep(lv, hs),
                plain=(plain.z_less_1(r.level0, n, hs), plain.cut(11, -11, hs), failure(r.b0, 0.0, OLD_SLACK)), best=(best.x, at(r.m1) - best.fun),
                ripple=ripple(r.omega2, r.t, r.b, r.d0), fail=failure(r.b, r.t, SLACK), slack=slack_part(r.b, r.t, SLACK), fail_old=failure(r.b, r.t, OLD_SLACK),
                density=joined.density(r.b, r.t, 128), curve=joined.curvature(r.b, r.t, 128), shift=joined.shifted(r.b, r.t, 0.02), third=third_part(r, lv),
                rounding=rounding(r))


def capped(job):
    """The fall of the attempts, in %, at the best m_1 for this count of attempts."""
    r, bits = job
    b0, rule = r.b / 1e4, 9.2 * r.b / 1e4 / (257 * sqrt(r.t))
    at = lambda x: level(r.t, b0 * sqrt(1 + x * rule), x * rule, attempts=2.0 ** bits)
    return 100 * (1 - exp(minimize_scalar(at, bounds=(0.2, 1.4), method="bounded", options=dict(xatol=0.01)).fun - at(0.0)))


def integers(r):
    """m_0 on both forms, b, and the room in units of b by which a rest that passes Glaze's check passes the widened one."""
    (m0, s, b), (old_m0, _, old_b) = scale(round(r.b * 1e5)), r.base.derived
    need = max((1 + r.t) * old_b ** 2, (1 + r.t) * (old_b ** 2 - float(s * s) * D_GLAZE ** 2) + float(s * s) * r.d0 ** 2)
    return m0, old_m0, b, b - sqrt(need)


if __name__ == "__main__":
    # 17 of 25 on ML-DSA-65 with no centred row: B_0 and deviations under Table 3b of proofs/glaze.md, the level for the budget rounded up, a chain of 24
    far = Row("plain", gr.Row(gr.F65, gr.WIDE, 17, 25, 17, 135000, 25500, 1700, round(1000 * up(level(17, 0.17, 0.0), 2)), 24, 11), 370, D_GLAZE)
    small, counts = [listed()[no] for no in (3, 5, 17, 18, 20)], (25, 30, 40, 45, 72)
    with Pool(4) as pool:
        *found, beyond = pool.map(figures, ROWS + [far], 1)
        falls = pool.map(capped, [(r, bits) for r in small for bits in counts], 1)
    both, own, centred = list(zip(ROWS, found)), list(zip(OWN, found)), list(zip(CENTRED, found[len(OWN):]))
    top = lambda rows, key: max(x[key] for _, x in rows)
    print("1. The relation")
    move = max(HIGH[-1] * r.b * BETA * 2.1e-5 for r in ROWS)
    cut = max(scale(round(r.b * 1e5))[0] for r in ROWS) * HIGH[-1] * 1024 / 2 * UNIT
    check(WEIGHT <= 9 ** 10 and cut <= 3e-7 and move <= 8e-5 and SLACK * UNIT + 3e-7 + 8e-5 < 0.00371,
          "t moves in steps of %.2e; last weight %d, slack %d units, %.5f nat; cut %.1e, move by Lemma R %.1e, and their bounds with the slack %.7f"
          % (STEP, WEIGHT, SLACK, SLACK * UNIT, cut, move, SLACK * UNIT + 3e-7 + 8e-5))
    edges = W / 2 - P * UNIT / 2 - COMB.min(), P * UNIT / 2 - W / 2 - COMB.max()
    check(edges[0] <= -12.1 and edges[1] >= 11.4, "a chain of ones meets the window only at totals under %.4f or from %.3f on" % edges)
    for title, rows in (("2. Table 1", own), ("3. Table 2, centred rows", centred)):
        print(title + ": row | m_1 | t | B | level (Glaze) | n | K_b (Glaze) | Q_a (Z - 1) | log2 tails; eps[2]; event B; failure")
        for r, x in rows:
            check(x["z"] <= 0.28 < x["lower"] and x["split"] <= -190 and x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["fail"] <= -165,
                  "%s | %d | %.5f | %.5f | %.3f (%.3f) | %d | %d (%d) | %.3f | %d; %.2f; %d; %.1f"
                  % (r.name, r.m1, r.t, r.b, x["level"], r.level0, r.chain, round(block(x["level"])), round(block(r.level0)), up(x["z"], 3),
                     ceil(x["split"]), up(x["ripple"][0], 2), ceil(x["ripple"][1]), up(x["fail"], 1)))
    print("4. Beside the tables: row | omega^2; D_0; its share on B^2, % | fall of the level for Q_a delta = 0.25, nat and % | fall of the attempts at the printed levels, % | best m_1, level above the least | Q_a delta, delta', delta'' at h = 1; worst h"
          " | delta on another line, more nodes | control, level less 0.05 | at t = 0: Q_a (Z - 1), total past 11, failure")
    for r, x in both:
        check(max(abs(y / x["parts"][0] - 1) for y in x["again"]) < 1e-3 and x["best"][1] < 5e-4,
              "%s | %.5f; %.4f; %.2f | %.4f, %.2f | %.1f | %d, %.5f | %.4f, %.4f, %.4f; %d | %.4f, %.4f | %.2f | %.3f, %.1f, %.1f"
              % (r.name, math.floor(1e5 * r.omega2) / 1e5, r.d0, 100 * r.more / ((1 + r.t) * r.b0 ** 2), x["fall"], 100 * x["fall"] / r.level0,
                 100 * (1 - exp(x["level"] - r.level0)), round(x["best"][0]), max(x["best"][1], 0.0), *x["parts"], x["worst"], *x["again"], x["lower"], *x["plain"]))
    print("5. The proof: row | m_0 (Glaze); b; room in b | m_1 r^2 over P | density | log2 curvature sum | log2 ratio at a shift of 0.02; floor for f_3 | log2 rounding; terms K < -40"
          " | log2 of the slack's part of a failure; failure at the old slack; totals past 11 and -12 | h_max; loss, bits; of it Corollary 1 | log2 terms over Q_a")
    for r, x in both:
        (m0, old_m0, b, room), h = integers(r), r.honest[-1]
        x.update(square=r.m1 * (HIGH[-1] * 1024) ** 2 / P, loss=loss(x["z"], h), terms=terms(r))
        check(m0 == old_m0 and b < 2 ** 16 and room >= 0 and x["square"] < 0.015 and x["density"] <= 2.6 and x["curve"] < -42 and max(x["shift"], -x["third"]) < 12.4
              and x["deep"] < -240 and x["rounding"] < -300 and (r.kind != "own" or x["loss"] < 0.5 and x["terms"] < -90),
              "%s | %d (%d); %d; %.1f | %.4f | %.3f | %.1f | %.2f; %.2f | %d; %d | %.1f; %.1f; %d | %d; %s | %.2f"
              % (r.name, m0, old_m0, b, room, x["square"], x["density"], up(x["curve"], 1), up(x["shift"], 2), -up(-x["third"], 2), ceil(x["rounding"]), ceil(x["deep"]),
                 up(x["slack"], 1), up(x["fail_old"], 1), ceil(x["old"]), h, "%.4f; %.4f" % (x["loss"], corollary(h)) if r.kind == "own" else "-", x["terms"]))
    print("6. Largest values")
    for name, rows in (("Table 1", own), ("Table 2, centred rows", centred)):
        print("      %s: Q_a (Z - 1) %.4f; log2 of tails %.1f, rounding %.1f, their sum with event B %.1f, failure %.2f, curvature %.2f, shift %.2f, floor for f_3 %.2f, terms over Q_a %.2f; density %.3f"
              % (name, top(rows, "z"), top(rows, "split"), top(rows, "rounding"),
                 max(log2(sum(2.0 ** (y + 200) for y in (x["split"], x["rounding"], x["ripple"][1]))) - 200 for _, x in rows),
                 top(rows, "fail"), top(rows, "curve"), top(rows, "shift"), min(x["third"] for _, x in rows), top(rows, "terms"), top(rows, "density")))
    r, x = max(own, key=lambda y: y[1]["loss"])
    h = r.honest[-1]
    whole = x["loss"] + (0.016 - samplers(h)) / LN2
    check(x["loss"] < 0.5 < whole and ORDER < 2 ** 14,
          "the loss is largest at %s: %.4f bit, or %.4f at Q_a (Z - 1) = 0.276, with %.4f from Corollary 1 at h = %d, where Lambda_s is %.4f nat (%.4f bit at h = 7);"
          " best order %.0f; control, Lambda_s = 0.016 gives %.4f" % (r.name, x["loss"], loss(0.276, h), corollary(h), h, samplers(h), corollary(7), ORDER, whole))
    print("      Lambda_s at nine honest signers: %.4f nat on ML-DSA-65, %.4f on ML-DSA-87, at the price of an attempt in Lemma 11" % (samplers(9), samplers(9, 1792)))
    t = max(r.t for r in ROWS)
    check(t * (ENDS[-1] + 2.0 ** -12) * 2.0 ** -11 < 1.7e-5 and t * ENDS[-1] < 0.034 and t * ENDS[-1] * 2.0 ** -63.3 < 2.0 ** -68 and 1 + t < 1.0015,
          "largest t %.5f: rounding the radius moves the square by %.2e nat; t rho %.4f, times 2^-63.3 it is 2^%.1f"
          % (t, t * (ENDS[-1] + 2.0 ** -12) * 2.0 ** -11, t * ENDS[-1], log2(t * ENDS[-1]) - 63.3))
    power = (1 + 1.01 * 2.0 ** -22) ** 2 ** 14
    check(power < 1.004 and 1.004 * 1.001 / 2 < 0.51 and 1.004 * 2.8 < 3 and 2 ** 20 * log2(1 - 2.0 ** -12.4) < -279,
          "(1 + 1.01 2^-22)^(2^14) = %.5f; 2^20 rounds at 2^-12.4 fail with chance 2^%.1f" % (power, 2 ** 20 * log2(1 - 2.0 ** -12.4)))
    print("7. Controls")
    lines = [y.split() for y in open(os.path.join(J.HERE, "glaze_z.out")).read().splitlines()]
    stored = [(float(a[10]), float(b[3])) for a, b in zip(lines[5:17], lines[19:31])]
    check(all(abs(x["plain"][0] - z) < 5e-4 and abs(x["plain"][1] - w) < 1 for (_, x), (z, w) in zip(own, stored)) and len(stored) == len(own),
          "t = 0 returns Q_a (Z - 1) and the total past 11 of glaze_z.out on the twelve rows")
    x = beyond
    check(x["split"] > -190 and x["fail"] > -165, "17 of 25 on ML-DSA-65 with no centred row, B_0 = 0.170, m_1 = 370: B %.5f, level %.3f (%.2f), Q_a (Z - 1) %.3f,"
          " tails 2^%.1f, failure 2^%.1f, floor for f_3 2^%.2f" % (far.b, x["level"], far.level0, up(x["z"], 3), up(x["split"], 1), up(x["fail"], 1), -up(-x["third"], 2)))
    r, lv = CENTRED[1], centred[1][1]["level"]
    y = third_part(r._replace(base=r.base._replace(chain=30)), lv + 2), rounding(r, 0.007), Total(r.signers, r.b, r.t).deep(lv, r.honest, 4)
    check(y[0] < -12.4 and y[1] > -190 and y[2] > -240, "at 17 of 25 on ML-DSA-65 a level higher by 2 gives a floor of 2^%.1f for f_3, a cut of 0.007 on the roundings 2^%.0f,"
          " and the terms K < -4 have mass 2^%.0f" % y)
    for r in CENTRED:
        if r.d0 > D_GLAZE:
            y = r._replace(d0=D_GLAZE)
            e = ripple(y.omega2, y.t, y.b, y.d0)[0]
            check(e > -40.5, "at D_0 = 0.016, eps[2] is 2^%.2f at %s" % (e, r.name))
    by = {r.name: x for r, x in own}
    check(by["65; 14 of 20"]["fail_old"] > -165 and by["65; 14 of 20"]["plain"][2] < -165 and Total(14, OWN[7].b, OWN[7].t).cut(11, -11, OWN[7].honest) > -190,
          "at 14 of 20 the old slack gives a failure of 2^%.2f, and cuts at 11 and -11 on all attempts give 2^%.0f"
          % (by["65; 14 of 20"]["fail_old"], Total(14, OWN[7].b, OWN[7].t).cut(11, -11, OWN[7].honest)))
    narrow = joined.density(0.0388, 0.004, 128), joined.shifted(0.0388, 0.0004, 0.02), joined.curvature(0.003, 0.0004, 128)
    check(narrow[0] > 2.6 and narrow[1] > 12.4 and narrow[2] > -42, "B = 0.0388 gives a density of %.2f at t = 0.004 and a shift of 2^%.1f at t = 0.0004; B = 0.003 a curvature sum of 2^%.0f" % narrow)
    print("8. Centred rows at other counts of attempts: row | fall of the attempts at the best m_1, %, for " + ", ".join("2^%d" % x for x in counts))
    for i, r in enumerate(small):
        print("      65; %d of %d | %s" % (r.t, r.n, ", ".join("%.1f" % x for x in falls[len(counts) * i:len(counts) * (i + 1)])))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
