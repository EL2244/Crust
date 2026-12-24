#!/usr/bin/env python3
"""The conditions on the classes and rows of proofs/glaze-renewal.md: Glaze on small groups with variances times w, a dithered rest and up to T' honest signers.
Run: python3 renewal_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about ten minutes on two cores)

The tests are those of glaze_groups_rows.py and groups_tail_rows.py, read over all counts of honest signers from T' - T + 1 to T' and over the rests of all N places.
Controls: the programs return the printed figures of rows 143 and 162, and each changed row fails. No lattice instance is priced here.
"""
from multiprocessing import Pool

import glaze_groups_prices as groups
import glaze_joined_rows as rows
import group_keys_key as gk
from _lasting_samples_relation import NA, counts, ranges
from _renewal_rows import *
from glaze_joined_rows import BIG, TEST, TRIALS, centred, check, failed, honest_failure

TRIAL, EPS, LOSS = 2.0 ** -87.3, 2.0 ** -40.5, 0.58
bits, spread = functools.cache(gk.divergence), functools.cache(lambda v: centred.divergence((v, 0)))
sampled = rows.key_fails
rows.key_fails = lambda r: sampled(r) if getattr(r, "mode", "ahead") == "ahead" else (lambda b: (0.0, 0.0))
vector = lambda r, a, b: r.sizes[0] * 2.0 ** bits(a) + r.sizes[1] * 2.0 ** bits(b) + 2.0 ** -118.1


def hidden(r):
    """With no place read: the copies whose set has at most m members, the dithers, and the price of their exact draws with the noises of the parts."""
    k, part, dither = r.key, r.m ** 2 * NOISE * 4 ** GRID, DITHER * 4 ** GRID * (math.lcm(r.scale, *range(1, r.m + 1)) // r.scale) ** 2
    copies = {z: comb(r.n, z) * k.omega[z] for z in k.alpha}
    draws = sum(c * vector(r, *[k.steps(z, a / 1000) for a in r.rho]) for z, c in copies.items()) + r.n * vector(r, part, part) + r.honest_rests * vector(r, dither, dither)
    return sum(copies.values()), draws, sum(r.sizes) * (sum(copies.values()) + r.honest_rests + 2 * r.n) * 2.001 * gk.theta(4)


def key(r):
    k = r.key
    w, unit, (ts, terms) = k.weights(r.signers), 2 ** BITS * math.lcm(r.scale, *range(1, r.m + 1)) * math.lcm(*k.kappa.values()), k.terms(r.signers)
    share = [max(float(pi(k, x, a / 1000)) for a in r.rho) for x in (r.t - 1, 12, 8, 4, 0)]
    top = max(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a / 1000)) for p, c, _ in terms) for a in r.rho) + unit // r.scale * gk.most(DITHER * 4 ** GRID)
    true = [sum(c * w[p] ** 2 * k.steps(p[0], a / 1000) for p, c, _ in terms) / 4 ** GRID / Fraction(a, 1000) ** 2 for a in r.rho]
    exact = all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts)) and all((y * unit).denominator == 1 for y in w.values())
    copies, draws, embed = hidden(r)
    least_ = min(k.steps(z, a / 1000) for z in k.alpha for a in r.rho)
    return (exact and share[0] * r.w / 100 <= 1 < share[0] * r.w / 100 / 0.98 and top < 2 ** 63 and r.floor <= 1000 * min(true) and max(true) < 1.0002 * r.rest and least_ > 5000 and draws < 2.0 ** -53 and embed < 2.0 ** -69,
            "%d | %s | %.4f; %d | %d; %d | %.1f | %d; %.1f; %.1f" % (r.no, ", ".join("%.4f" % x for x in share), max(true), r.floor, least_, max(k.steps(z, 0.7) for z in k.alpha), log2(top), copies, log2(draws), log2(embed)))


def verdict(r, x):
    """Ahead: the chance that a run fails its check. Spared: the tail over the rests of all places."""
    if r.mode == "ahead":
        goal = 0.005 if r.signers > r.t else 0.015
        return x["key"][0] <= goal + 3 * x["key"][1] and x["tighter"] > 2 * goal, "a run fails with %.4f, at 0.99 B %.2g" % (x["key"][0], x["tighter"])
    d, c, m = fail(r) + lift(r), cut(r) + lift(r), log2(r.honest_rests)
    total, less, coarse = np.logaddexp2.reduce([m + d, m + c, m - 199]), fail(r._replace(b5=round(0.98 * r.b5))), cut(r._replace(m0=r.m0 - 3))
    return (total < -92 and less > -asked(r) and coarse > -asked(r) and r.m0 < 128,
            "factor %.2f, delta %.1f, a cut %.1f, eps_chk %.2f; B less 2%% %.1f, m_0 less 3 %.1f" % (FACTOR * 2 ** lift(r), d, c, total, less, coarse))


def row(r):
    env, order = centred.S[3], sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * EPS * EPS))
    x, less = rows.figures(r), honest_failure(r, round(0.95 * r.slack))[1]
    (m0, s, b), (v1, v2, v0), (c1, c2), h = r.derived, r.variances, r.sizes, r.honest[-1]
    s1, s2, s0, omega, tau = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 3
    _, draws, embed = hidden(r) if isinstance(r, Renewed) else (0, 2.0 ** -71.5, 2.0 ** -89)
    n0 = c1 * spread(v1) + (c2 - 256) * spread(v2) + 256 * spread(v0) + 2 * 2.0 ** -118.1
    env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
    dg, e1, e2, _, _ = env["errors"](r)
    e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
    own = h * QA * max(env["asked_price"]([r]), 2.0 ** -80.8) + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + draws
    lz = h * QA / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
    loss = (x["z"] + 2.0 ** -13 * tau * h + own + lz + 2.0 ** -14 + embed) / LN2 + 2 * 192 / order + 192 / 2 ** 14 + log2(1.0003)
    lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
    word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
    score, entry = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P, log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau))
    (c, p), rate = layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2], hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
    short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
    lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
    tests_ = dict(target=lack < -23, widen=r.big_b + r.wide * HIGH[-1] < 0.18, first=s1 < 38800, numerators=log2(7 * 256) + 42 + 64 + log2(12 * r.signers) < 125.3, blocks=r.blocks == full(r, r.k) // r.k,
                  level=x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / max(x["parts"][0] + x["parts"][1] + x["parts"][2], 1e-9) - 1) for y in x["again"]) < 2e-3, slack=x["failure"][1] <= -165 < less and r.slack < 2 ** 32,
                  ripple=x["ripple"][0] <= -40.5 and x["ripple"][1] < -195, tails=x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30,
                  ratios=max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= tau, score=score < 0.11 and 2 * x["theta"] <= r.big_b / 5 + 1e-12, omega=r.omega2 < 0.096,
                  widths=s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6, samplers=e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.1,
                  words=word < 124 and entry < 21 and b <= 45200, loss=loss < LOSS, caps=c <= CAPS[0] and p <= CAPS[1], bar=r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)), sizes=r.signers <= 2 * r.t - 1)
    text = "%d; %d | %.4f; %.2f, %.3g | %.5f | %.2f; %.1f | %.2f; %.0f | %.0f; %.0f | %.2f; %.2f | %.4f | %.2f; %.2f; %.2f | %.4f; %.4f | %.3f" % (
        m0, b, x["z"], x["lower"], x["short"], row_margin(r), x["failure"][1], less, *x["ripple"], x["wrap"], x["deep"], x["shift"], -x["third"], r.big_b + r.wide * HIGH[-1], log2(e1), log2(e2), log2(n0), own, lz, loss)
    return [a for a, ok in tests_.items() if not ok], text, x, loss


def forms(r, loss):
    """What the tossed proof and the proof on samples read of a row."""
    mass, more = max(groups.tossed.mass(r, y) for y in r.honest), groups.added(r)
    one = lambda v, count: count * (24 * v + 1) * 2.0 ** -99.7
    iota, (weights_, low, bit) = QA * r.honest[-1] / r.k * (one(r.t - 1, sum(counts(r)[:3]) + 18) + one(1, 25 * (r.t - 1))), ranges(r)["slack"]
    return (mass <= 180 and more <= 0.03 and loss + more / LN2 < LOSS + 0.02, r.n1 + 2 ** 15 <= NA and len(weights_) <= 16 and 3 * sum(weights_) + bit == 2 * r.slack and iota < 0.007 and 6 <= r.chain <= 16,
            "G %.1f, %.4f nat; N_1 + 2^15 = %d, iota %.4f" % (mass, more, r.n1 + 2 ** 15, iota))


def whole(r):
    bad, text, x, loss = row(r)
    return key(r), (bad, text), verdict(r, x), forms(r, loss)


def changed(r):
    return [bool(row(r._replace(**c))[0]) for c in (dict(level=r.level - 20), dict(slack=round(0.97 * r.slack)), dict(bar=r.bar + 30))]


if __name__ == "__main__":
    found = load()
    every = list(found.values())
    with Pool(2) as workers:
        jobs, more = workers.map(whole, every, 1), workers.map(changed, [every[0], every[-1]], 1)
    print("1. row | T, N, T', h, w, mode | deviations | B, m_1, slack / 10^6, D_0, level, chain, block, bar, blocks; format 87, widths (0.7, 0.45), comb of 128, D = 2,520; m_0 stands in part 3")
    for r in every:
        print("%d | %s | %d; %d; %d | %.5f, %d, %d, %.4f, %.3f, %d, %d, %d, %d" % (r.no, r.name, r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.d0 / 1e4, r.level / 1000, r.chain, r.k, r.bar, r.blocks))
    print("   Classes. T, N, h | alpha_1 .. alpha_m, each times w | for each size the weights gamma(2, 2), gamma(3, 2), gamma(3, 3) in units of 2^-24, as far as they occur")
    for t, n, h in sorted({(r.t, r.n, r.h) for r in every}):
        k, sizes = wide_key(t, n, h, 100), sorted({r.signers for r in every if (r.t, r.n, r.h) == (t, n, h)})
        print("   %d, %d, %d | %s | %s" % (t, n, h, " ".join("%g" % a for a in k.alpha.values()), "; ".join("%d: %s" % (s, " ".join(str(y * 2 ** BITS) for p, y in k.weights(s).items() if p[1] > 1)) for s in sizes)))
    print("2. The key; (1) holds exactly. row | share of the budget at T - 1, 12, 8, 4 and 0 read places, worst part | variance of a rest over rho^2; floor | least and largest variance of a copy in squared steps"
          " | log2 of a weighted sum | with no place read: copies; log2 of the draws; of Lambda_emb")
    for x in jobs:
        check(*x[0])
    print("3. row | m_0; b | Q_a (Z - 1); level less 0.05, chain less 2 | margin | log2 honest failure; slack less 5% | eps[2]; B | tails; K < -40 | ratios | B + t rho | eta_1; eta_2; n_0 | Lambda_s; Lambda_z | loss, bits")
    for r, x in zip(every, jobs):
        check(not x[1][0], "%d | %s%s" % (r.no, x[1][1], "".join(" [%s]" % y for y in x[1][0])))
    print("4. row | the check | the tossed proof; samples: holds or not")
    for r, x in zip(every, jobs):
        check(x[2][0], "%d | %s | %s; %s: %s" % (r.no, x[2][1], "yes" if x[3][0] else "no", "yes" if x[3][1] else "no", x[3][2]))
    print("5. Controls")
    old, thin = row(ROWS[3]), TAILS[1]
    check(not old[0] and abs(old[3] - 0.477) < 0.001 and abs(fail(thin) + 116.0) < 0.1 and abs(cut(thin) + 119.4) < 0.1, "row 143 passes with a loss of %.3f (printed 0.477), and row 162 returns %.1f and %.1f (printed -116.0 and -119.4)" % (old[3], fail(thin), cut(thin)))
    check(all(map(all, more)), "rows %d and %d fail at the level less 0.02, at the slack less 3%% and at a bar 30 higher" % (every[0].no, every[-1].no))
    seen = [float(pi(KEYS[17, 25, h], 16, 0.663)) for h in (3, 4, 5)]
    check(all(abs(a - b) < 6e-5 for a, b in zip(seen, (0.99935, 0.99934, 0.99930))), "at 16 read places the shares are the printed budgets: %s" % ", ".join("%.5f" % a for a in seen))
    wide = found[max(found, key=lambda n: found[n].b5)]
    wide = wide._replace(b5=round(1.25 * wide.b5), m1=round(1.25 * wide.m1), level=round(1.25 * wide.level), chain=wide.chain + 4)
    check(bool(row(slacked(wide))[0]), "at 1.25 times the largest B these conditions fail: %s" % ", ".join(row(slacked(wide))[0]))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
