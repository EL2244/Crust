#!/usr/bin/env python3
"""The conditions that proofs/glaze-narrower-key.md reads: the levelled map of Lemma D1, the constants that read a width of the key, and the
figures of the rows on this key under the programs of the joined form, with the loss under Lemma D1. Each part has a control that must fail.
Run: python3 glaze_narrower_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about five minutes on two cores)
"""
from multiprocessing import Pool

from glaze_joined_rows import *
from _glaze_narrower import ADDED, SIGMA0, SIZES, WIDTHS, Levelled, classes, plain_map
import group_terms as gt

MINE = NARROWER + ADDED
both = lambda f, xs: sum(k * f(x) for k, x in zip(SIZES, xs))


def grid(job):
    widths, sigma0, t, n, probe = job
    maps = [plain_map(w / 1000, s, *classes(t, n)) for w, s in zip(widths, sigma0)]
    new = [Levelled(x) for x in maps]
    out = dict(old=both(lambda x: x.printed, maps), product=both(lambda x: x.product, new), series=both(lambda x: x.series, new), rate=min(x.rate for x in new),
               gap=[x.gap for x in maps], count=sum(c for _, c in classes(t, n)[1]))
    cut = lambda v, w: math.floor(v * w * w / 1e6 * 2 ** 16) / 2 ** 16 / (w * w / 1e6)
    low = [Levelled(plain_map(w / 1000, s, cut(classes(t, n)[0], w), [(cut(v, w), c) for v, c in classes(t, n)[1]])) for w, s in zip(widths, sigma0)]
    out["rounded"] = min(both(lambda x: x.product, low), max(both(lambda x: x.series, low), 0))
    if probe:
        out.update(true=2048 * new[1].worst(), old_true=2048 * maps[1].worst(), direct=abs(new[1].direct() - new[1].total).max(), second=2048 * new[1].series,
                   narrow=2048 * Levelled(plain_map(widths[1] / 1000, sqrt(maps[1].star - maps[1].gap / 64), *classes(t, n))).worst())
    return out


if __name__ == "__main__":
    widths = sorted({v for r in MINE for v in r.variances})
    cells = [(WIDTHS, SIGMA0, 7, 10, True), (WIDTHS, SIGMA0, 13, 19, False), (WIDTHS, SIGMA0, 17, 25, False)] + [(NARROW, (0.9995, 0.6622), t, n, False) for t, n in ((7, 10), (13, 19), (17, 25))]
    cells += [((700, 430), (0.6993, 0.4288), 17, 25, False), ((600, 420), (0.5991, 0.4188), 17, 25, False)]
    with Pool(2) as workers:
        maps = workers.map_async(grid, cells, 1)
        jobs = workers.map_async(figures, MINE, 1)
        d = dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
        maps, jobs = maps.get(), jobs.get()
    print("1. The step from the grid: key, T of N | gap^2 | Lambda_grid of Lemma E2 | of Lemma D1: by the product, by the series (floor 1e-12; the same within 1% at variances cut to 2^-16) | rate; log2 error of the map")
    step = {}
    for (w, s0, t, n, _), x in zip(cells, maps):
        best = min(x["product"], max(x["series"], 0) + 1e-12)
        err = 3840 * ((x["count"] + 2) * gt.DRAW / x["rate"] + (1 - x["rate"]) ** 4096)
        step[w, t, n] = best
        check(best <= (2 ** -11 if t == 7 else 2 ** -40) and err <= 2.0 ** -320 and x["rounded"] <= 1.01 * best + 1e-12 and min(x["gap"]) > 2 ** -10 and x["old"] > 1,
              "%s, %d of %d | %.5f, %.5f | %.3g | %.3g, %.2g; log2 of the better %.1f | %.3f; %.0f" % (w, t, n, *x["gap"], x["old"], x["product"], x["series"], log2(best), x["rate"], log2(err)))
    x = maps[0]
    check(x["true"] <= x["second"] + 1e-9 and x["direct"] < 1e-12 and x["old_true"] > 100 and x["narrow"] > 1,
          "second part at 7 of 10: true log-ratio %.3g under the series %.3g, which a direct sum returns within 1e-12; controls: the map of Lemma E2 reaches %.0f, and 1/64 of the gap %.3g"
          % (x["true"], x["second"], x["old_true"], x["narrow"]))

    small = [grid((w, s, 5, 7, False))["series"] for w, s in ((NARROW, (0.9995, 0.6622)), (WIDTHS, SIGMA0))]
    print("      5 of 7, by the series: %.3f on (1.0, 0.663) and %.1f on (0.7, 0.45)" % tuple(small))
    th = gt.gm.vartheta
    free = lambda x: sum(map(math.log1p, map(th, x.w[:-1] + [x.gap + x.prior - x.star, 4096 * x.base]))) - math.log1p(-th(4096 * x.base * x.gap / x.star))
    eight = [[gt.gm.Map(r["vp1"] / 256, gt.bare(r, 0)), gt.gm.Map(r["vp2"] / 256, gt.bare(r, 1))] for r in gt.rows(8)]
    rate = min(sqrt(2 * math.pi * y.gap) * (1 - th(y.star)) * y.total.min() / (1 + th(y.star)) / 1.3 for x in eight for y in x)
    print("      suite 8: largest gap^2 %.4f; a draw is kept with chance %.3f or more, so 4,096 trials fail at 2^%.0f" % (max(y.gap for x in eight for y in x), rate, log2(3840) + 4096 * log2(1 - rate)))
    check(max(y.gap for x in eight for y in x) <= 1 / 16 and log2(3840) + 4096 * log2(1 - rate) < -320 and max(both(free, x) for x in eight) <= 2 ** -11.6 and min(both(lambda y: y.printed, x) for x in eight) > 1.2, "Rime's suite 8, seven rows: log2 Lambda_grid of Lemma D1 by the product %s; control, Lemma E2 gives %.2f to %.2f"
          % (", ".join("%.1f" % log2(both(free, x)) for x in eight), min(both(lambda y: y.printed, x) for x in eight), max(both(lambda y: y.printed, x) for x in eight)))
    print("2. Constants that read a width")
    lay, key = centred.L, centred.load("glaze_key.py")
    mass, cases = lay["largest_mass"](0.49) * (1 + 2.0 ** -26) ** 2, lay["two_cases"](7, 8, 0.571)
    check(lay["seen_mass"](0.49) <= mass <= 0.571 and cases[2] <= -511 < lay["two_cases"](7, 8, 0.62)[2],
          "Lemma F: largest mass %.4f under 0.571, log2 of the two cases %.0f and %.0f, guess of t1 2^%.0f; control, a mass of 0.62 gives 2^%.0f; at a first width of 0.6 the mass is %.3f" % (mass, *cases, lay["two_cases"](7, 8, 0.62)[2], lay["seen_mass"](0.36)))
    key["KEYS"]["x"] = (WIDTHS, SIZES)
    for t, n in ((7, 10), (13, 19), (17, 25)):
        (alpha, noise), m, centre = keys.read(keys.ROWS[t, n]), n - t + 1, keys.recentred(t, n)
        vectors = [(alpha, 1)] + [(v, comb(m, g + 1)) for g, v in enumerate(noise)]
        dealt = key["sampler"](vectors + ([(keys.ALPHA_0, 1)] if centre else []), "x", True)
        made = key["sampler"](vectors + ([(keys.ALPHA_0 / m, m)] if centre else []), "x", True)[1]
        masks = log2(comb(m, 2) * (2048 + centre * 3840)) - 105.1
        each = [keys.ALPHA_0 / m * Fraction(w, 1000) ** 2 for w in WIDTHS]
        one = log2(2 * (m - 1)) + key["log2_vartheta"](float(each[1]) / 2)
        lam = log2(sum(2.0 ** (log2(2 * (m - 1) * k) + key["log2_vartheta"](float(v) / 2)) for k, v in zip(SIZES, each)) * 1.0001)
        move = max(Fraction(1, 2 ** 17) / (v * Fraction(450, 1000) ** 2) for v in [alpha] + noise)
        true = key["summed"](each[1], m) if centre else 0
        check(max(dealt[1], log2(2.0 ** made + 2.0 ** masks)) <= -78 and keys.budget(t, n, alpha, noise, centre) / (1 - move) <= 1 and (not centre or (lam <= -16 and one <= -26 and true <= 2.0 ** one)),
              "%d of %d: sampler 2^%.1f at worst, 2^%.1f for a deal, 2^%.1f with key generation; rounding moves a variance by %.0e; %s"
              % (t, n, *dealt, log2(2.0 ** made + 2.0 ** masks), move, "Lambda_0 2^%.1f, one coefficient 2^%.1f (exact sum 2^%.1f)" % (lam, one, log2(true)) if centre else "no recentring"))
    x = key["sampler"]([(Fraction(1), 1)], "x", True)
    k = np.arange(-6, 7)
    law = [np.exp(-k * k / (2 * (w / 1000) ** 2)) for w in WIDTHS]
    law = [p / p.sum() for p in law]
    check(x[1] <= -85 and key["summed"](Fraction(3, 10), 9) > 2.0 ** -10, "N = T: sampler 2^%.1f for the piece; true deviations %.4f and %.4f, and %.4f of the second part is not zero; control, nine draws at 0.3 differ from one"
          % (x[1], *(sqrt(p @ k ** 2) for p in law), 1 - law[1][6]))

    env, eps = centred.S[3], 2.0 ** -40.5
    trial = M * (2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, TEST["sigma"] * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]) + 2.0 ** -88
    order = sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * eps * eps))
    print("3. row | m_0; b; N_1 | margin | Q_a (Z - 1); on another line, more nodes | controls: level less 0.05, chain less 2 | a key fails; at 0.99 B | log2 honest failure; control, slack less 5%")
    second, third = [], []
    for r, x in zip(MINE, jobs):
        (m0, s, b), (v1, v2, v0), (c1, c2), h = r.derived, r.variances, r.sizes, r.honest[-1]
        s1, s2, s0, omega, goal = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 0.005 if r.signers > r.t else 0.015
        less = honest_failure(r, round(0.95 * r.slack))[1]
        check(x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= goal + 3 * x["key"][1] and x["tighter"] > 2 * goal
              and x["failure"][1] <= -165.1 < less and b <= 45200 and len(weights(2 * r.n1)) <= 22 and len(weights(2 * r.slack)) <= 33,
              "%d %s | %d; %d; %d | %.5f | %.4f; %.4f, %.4f | %.2f, %.3g | %.4f +- %.4f; %.2g | %.2f; %.1f"
              % (r.no, r.name, m0, b, r.n1, row_margin(r), x["z"], *x["again"], x["lower"], x["short"], *x["key"], x["tighter"], x["failure"][1], less))
        n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
        dg, e1, e2, _, _ = env["errors"](r)
        spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot
        each = env["asked_price"]([r])
        asked = h * QA * max(each, 2.0 ** -80.8) + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + 2.0 ** -73.9
        lz = h * QA / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + trial)
        loss = x["z"] / LN2 + 2 * 192 / order + 2.0 ** -13 * 3 * h / LN2 + (asked + lz) / LN2 + 192 / 2 ** 14 + log2(1.0003) + step.get((WIDTHS, r.t, r.n), 0) / LN2
        lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
        word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
        short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        entry, scale = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), log2(s / 2 ** 64 * sqrt(1 + r.wide))
        score = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
        second.append((x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -39.5
                       and max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= 3 and score < 0.11,
                       "%d | %.5f | %.2f; %.0f | %.0f; %.0f | %.0f | %.2f; %.2f | %.3f | %.1f"
                       % (r.no, math.floor(1e5 * r.omega2) / 1e5, *x["ripple"], x["wrap"], x["deep"], x["rounding"], x["shift"], -x["third"], x["density"], x["curve"])))
        c, p = layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
        third.append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44
                      and n0 <= 2.0 ** -81.1 and each <= 2.0 ** -80.4 and asked + lz <= 0.023 and word < 124 and entry < 21 and lack < -23 and scale < 20.7 and loss < 0.47 and c <= CAPS[0] and p <= CAPS[1],
                      "%d | %.0f; %.0f; %.0f | %.2f; %.2f; %.2f; %.2f | %.2f; %.1f; %.1f; %.1f | %.4f; %.4f | %.3f | %d; %d, %d"
                      % (r.no, s1, s2, s0, log2(e1), log2(e2), log2(n0), log2(each), scale, word, entry, lack, asked, lz, loss, r.blocks, c, p)))
    print("4. row | omega^2, down | log2 eps[2]; event B | log2 tails; terms K < -40 | log2 rounding past theta | log2 ratio for f_1 and f_2; for f_3 | density | log2 curvature sum")
    for y in second:
        check(*y)
    print("5. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; n_0; price of an attempt | log2 scale; largest word; largest entry of a rest; lack of kappa | Lambda_s; Lambda_z | loss, bits | blocks; ciphertexts, pairs")
    for y in third:
        check(*y)
    r, rng = ADDED[0], np.random.default_rng(4)
    twist, var = np.exp(-1j * np.pi * np.arange(256) / 256), np.repeat([float(v) for v in (r.variances[0], r.variances[2], r.variances[1])], [7, 1, 7])[:, None]
    need, least = [], 1.0
    for _ in range(20):
        x = np.concatenate([rng.choice(k, (1000, 7, 256), p=law[0]), rng.choice(k, (1000, 8, 256), p=law[1])], 1)
        g = (abs(np.fft.fft(x * twist)[..., ::2]) ** 2 / var).sum(1)
        need, least = need + [needs(g, r) / r.big_b ** 2], min(least, g.min())
    need = np.concatenate(need)
    plain = lambda y: (needs(sum(w * rng.standard_gamma(a, (20000, 128)) for a, w in gamma_weights(y)), y) > y.big_b ** 2).mean()
    check(need.max() < 1 and (need > 0.8).any(), "N = T: 20,000 pieces from the discrete Gaussians need at most %.2f of B^2 (control, at 0.8 of it %d fail); least Gamma 2^%.1f" % (need.max(), (need > 0.8).sum(), log2(least)))
    wide = plain(r._replace(no=206))
    check(wide > 0.5 and row_ripple(r, d0=153)[0] > -40.5, "controls: a piece of widths (1.0, 0.663) fails the check of row 226 with chance %.2f, and eps[2] is 2^%.1f at a D_0 less 0.0008" % (wide, row_ripple(r, d0=153)[0]))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
