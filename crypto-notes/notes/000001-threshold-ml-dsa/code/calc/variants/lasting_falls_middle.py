#!/usr/bin/env python3
"""Two rows of the joined form of Glaze on small groups at the widths (0.7, 0.5): their conditions and their first signatures.
Run: python3 lasting_falls_middle.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on two cores)

The tests are those of glaze_groups_rows.py, part by part, with those that the tossed proof and the proof on samples read of a row. No lattice instance is priced here.
Controls: the tests pass on row 142 and return its printed figures, each changed row fails, and the counts return the printed first signatures of rows 142 and 149.
"""
from multiprocessing import Pool

import glaze_groups_rows as groups
import glaze_tossed_sizes as tossed
import group_keys_key as gk
from _lasting_samples_relation import NA, counts, ranges
from glaze_joined_prices import full
from glaze_joined_rows import BIG, TEST, TRIALS, centred
from lasting_falls_prices import *

MIDDLE = (700, 500)
NEW = [
    Grouped(157, F87, 17, 25, 17, 105000, 26000, 55000, 6450, 137, 1160000000, 128, 161, 2501, 13, 12, 974, 4096, 4, MIDDLE),
    Grouped(158, F87, 17, 25, 17, 105000, 25500, 50000, 6263, 131, 1133000000, 128, 161, 2429, 13, 11, 988, 4468, 5, MIDDLE),
]
CHANGED = [("B less 1%", dict(b5=round(0.99 * NEW[0].b5))), ("the level less 0.02", dict(level=NEW[0].level - 20)), ("the slack less 3%", dict(slack=round(0.97 * NEW[0].slack))),
           ("D_0 less 0.0008", dict(d0=NEW[0].d0 - 8)), ("the second width 0.52", dict(rho=(700, 520))), ("a bar of 1,000", dict(bar=1000))]
TRIAL, EPS, GRID, BITS_ = groups.TRIAL, groups.EPS, groups.GRID, groups.BITS


def tests(r, x, d, bits):
    """Four lines of verdicts and figures, as in glaze_groups_rows.py, and a fifth for the other proofs."""
    env, order, out = centred.S[3], sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * EPS * EPS)), []
    (m0, s, b), (v1, v2, v0), (c1, c2), h, k = r.derived, r.variances, r.sizes, r.honest[-1], r.key
    s1, s2, s0, omega = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2)
    w, many, unit = k.weights(r.signers), [r.m] + [comb(r.m, z) * k.omega[z] for z in k.alpha], 2 ** BITS_ * r.scale * math.lcm(*k.kappa.values())
    budget, narrow = [float(k.budget(a / 1000)) for a in r.rho], float(k.budget()) / 0.98
    draws = sum(c * (c1 * 2.0 ** bits[p] + c2 * 2.0 ** bits[q] + 2.0 ** -118.1) for c, p, q in zip(many, *groups.steps(r)))
    top = max(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a / 1000)) for p, c, _ in k.terms(r.signers)[1]) for a in r.rho)
    embed = (c1 + c2) * (sum(many[1:]) + 2 * r.m) * 2.001 * gk.theta(4)
    true = [sum(c * w[p] ** 2 * k.steps(p[0], a / 1000) for p, c, _ in k.terms(r.signers)[1]) / 4 ** GRID / Fraction(a, 1000) ** 2 for a in r.rho]
    thin, (ts, terms) = max(n / 2 * (0.5 + log(0.5)) for n in r.sizes) / LN2, k.terms(r.signers)
    exact = all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts))
    out.append((exact and max(budget) <= 1 < narrow and all((y * unit).denominator == 1 for y in w.values()) and r.scale <= 2520 and draws <= 2.0 ** -71.5 and top < 2 ** 63 and min(map(min, groups.steps(r))) > 4
                and embed < 2.0 ** -89 and max(true) < 1.0002 * r.rest and thin < -170 and r.floor <= 1000 * min(true) and r.rho[0] >= 700 and 2 <= r.h <= min(5, r.m) and r.m <= 9,
                "key: budget %.5f; %.5f | variance of a rest %.4f, floor %d | log2 draws %.1f, a weighted sum %.1f, Lambda_emb %.1f" % (*budget, true[1], r.floor, log2(draws), log2(top), log2(embed))))
    out.append((x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= 0.015 + 3 * x["key"][1] and x["tighter"] > 0.03
                and x["failure"][1] <= -165 < x["less"] and b <= 45200 and r.slack < 2 ** 32 and r.signers <= 2 * r.t - 1,
                "level: B %.5f; m_0 %d, b %d, N_1 %d | margin %.5f | Q_a (Z - 1) %.4f | a key fails %.4f +- %.4f, at 0.99 B %.2g | log2 honest failure %.2f"
                % (r.big_b, m0, b, r.n1, row_margin(r), x["z"], *x["key"], x["tighter"], x["failure"][1])))
    score = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
    out.append((x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30 and max(x["shift"], -x["third"]) <= 12.4
                and 1.004 * x["density"] * 1.05 <= 3 and score < 0.11 and 2 * x["theta"] <= r.big_b / 5 and r.omega2 < 0.096,
                "ripple: omega^2 %.5f | log2 eps[2] %.2f, event B %.0f | tails %.0f | ratios %.2f; %.2f" % (math.floor(1e5 * r.omega2) / 1e5, *x["ripple"], x["wrap"], x["shift"], -x["third"])))
    n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
    env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
    dg, e1, e2, _, _ = env["errors"](r)
    e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
    asked = h * QA * max(env["asked_price"]([r]), 2.0 ** -80.8) + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + 2.0 ** -71.5
    lz = h * QA / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
    loss = (x["z"] + 2.0 ** -13 * 3 * h + asked + lz + 2.0 ** -14 + embed) / LN2 + 2 * 192 / order + 192 / 2 ** 14 + log2(1.0003)
    lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
    word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
    short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
    lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
    entry, (c, p) = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
    rate = hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
    out.append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.1 and asked <= 0.021
                and r.big_b + r.wide * HIGH[-1] < 0.1 and s1 < 38800 and log2(s / 2 ** 64 * sqrt(1 + r.wide)) < 20.7 and log2(7 * 256) + 42 + 64 + log2(12 * r.signers) < 125.1
                and word < 124 and entry < 21 and lack < -23 and loss < 0.5 and c <= CAPS[0] and p <= CAPS[1] and r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)) and r.blocks == full(r, r.k) // r.k,
                "samplers: log2 eta_1 %.2f, eta_2 %.2f, n_0 %.2f | Lambda_s %.4f, Lambda_z %.4f | loss %.3f bit | bar %d of a mean %.0f" % (log2(e1), log2(e2), log2(n0), asked, lz, loss, r.bar, 1024 * rate)))
    added = QA * max(tossed.mass(r, j) * ((r.signers - j) * 2.0 ** TOSSED["test"] + 2.0 ** TOSSED["call"]) for j in r.honest)
    one = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7
    iota = QA * h / r.k * (one(r.t - 1, sum(counts(r)[:3])) + one(1, 20 * (r.t - 1)))
    weights_, low, bit = ranges(r)["slack"]
    out.append((added <= 0.0028 and loss + added / LN2 < 0.5 and r.n1 + 2 ** 15 <= NA and len(weights_) <= 16 and 3 * sum(weights_) + bit == 2 * r.slack and iota < 0.0033 and 6 <= r.chain <= 23,
                "other proofs: the tossed proof adds %.4f nat | N_1 + 2^15 = %d, %d limbs for the slack, %d listed values | proofs on samples add %.4f nat to iota_X" % (added, r.n1 + 2 ** 15, len(weights_), sum(counts(r)[:3]), iota)))
    return out


if __name__ == "__main__":
    rows = [by[142]] + NEW + [NEW[0]._replace(**c) for _, c in CHANGED]
    widths, wanted = sorted({v for r in rows for v in r.variances}), sorted({v for r in rows for p in groups.steps(r) for v in p})
    with Pool(2) as workers:
        jobs = workers.map(groups.whole, rows, 1)
        d = dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
        bits = dict(zip(wanted, workers.map(gk.divergence, wanted, 1)))
    seen = [tests(r, x, d, bits) for r, x in zip(rows, jobs)]
    print("1. The conditions")
    for r, lines in list(zip(rows, seen))[:1 + len(NEW)]:
        print("row %d, %s: deviations %d; %d; %d, m_1 %d, slack %d, D_0 %.4f, level %.3f, chain %d, block %d" % (r.no, r.name, r.dev1, r.dev2, r.dev0, r.m1, r.slack, r.d0 / 1e4, r.level / 1000, r.chain, r.k))
        for y in lines:
            check(*y)
    check("0.486 bit" in seen[0][3][1] and "b 43429" in seen[0][1][1] and "0.99938" in seen[0][0][1], "control: row 142 returns its printed budget 0.99938, b = 43,429 and loss 0.486")
    for (name, _), lines in zip(CHANGED, seen[1 + len(NEW):]):
        check(not all(ok for ok, _ in lines), "control: row %d with %s fails at: %s" % (NEW[0].no, name, ", ".join(t.split(":")[0] for ok, t in lines if not ok)))
    by.update({r.no: r for r in NEW})
    check(cell(plain(142, toss=True)).startswith("217; 503") and cell(least(142)).startswith("149; 185") and cell(six(142)).startswith("115; 159") and cell(least(149)).startswith("330; 281"),
          "controls: rows 142 and 149 return 217; 503, 149; 185, 115; 159 and 330; 281")
    print("2. A first signature, chance 0.99: row | plain | tossed | tossed, repeated | samples | samples, repeated | six levers | six levers, repeated")
    for no in (142, *[r.no for r in NEW], 143, 149):
        print("%d %s | %s" % (no, by[no].name, " | ".join(map(cell, (plain(no), plain(no, toss=True), plain(no, toss=True, rule=None), least(no), least(no, rule=None), six(no), six(no, None))))))
    print("all checks hold" if not failed else "A CHECK FAILS")
    sys.exit(1 if failed else 0)
