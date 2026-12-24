#!/usr/bin/env python3
"""The conditions that proofs/glaze-counted.md reads on each row: the key and its budget, the level, the slack, the ripple, the tails, the samplers
and the loss. Controls that must fail stand in parts 1, 2 and 5; those for the shared programs are in glaze_joined_rows.py and glaze_centred_rows.py.
Parts 2 to 4 print the exponents, costs and loss of a row rounded up, beside parts of a sum, recounts and controls at the nearest digit. Parts 1 and 5 print the nearest digit.
Run: python3 glaze_counted_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

Q_e counts the attempts of marked pools and Q_r the releases. In both forms the ripple reads Q_r and its event B reads Q_e. All other
terms with a count read Q_e in the early form and 2^72 in the late form. The programs are those of glaze_joined_rows.py and group_keys_key.py.
"""
from multiprocessing import Pool

import group_keys_key as gk
from _glaze_counted import *
from glaze_joined_rows import BIG, TEST, TRIALS, centred, check, curvature, density, failed, honest_failure, shifted, third_part

ORDER, TRIAL, MOST = 2 ** 14, 2.0 ** -87.3, {"early": 0.32, "late": 0.30}
ceil = lambda x, digits=1: math.ceil(x * 10 ** digits) / 10 ** digits


def figures(r):
    budget, hs, level = Level(r), list(r.honest), r.level / 1000
    theta, tails, fails = r.big_b * sqrt(r.t - 1) / 40, [budget.tails(level, r.chain, h) for h in hs], key_fails(r)
    return dict(z=budget.total(level, r.chain, hs), parts=budget.parts(level, r.chain, 1), lower=budget.total(level - 0.05, r.chain, [1]), short=budget.total(level, r.chain - 2, [1]),
                again=(Level(r, line=2.0).total(level, r.chain, [1]), Level(r, nodes=80).total(level, r.chain, [1])), first=budget.total(level, r.chain, [1]),
                wrap=max(x[0] for x in tails), deep=max(x[1] for x in tails), theta=theta,
                rounding=r.t - 1 - theta ** 2 / (2 * (r.t - 1) * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2,
                shift=shifted(r.big_b, r.wide, 2 * theta), third=third_part(r), density=density(r.big_b, r.wide, r.comb), curve=curvature(r.big_b, r.wide, r.comb),
                ripple=rippled(r), failure=honest_failure(r)[1], less=honest_failure(r, round(0.95 * r.slack))[1], key=fails(r.big_b), tighter=fails(r.big_b * 0.99)[0], price=price(r))


def steps(r):
    """The variances of the noise of a part and of the copies, in squared steps, for each part of the key."""
    return [[r.m ** 2 * sc.W * 4 ** sc.GRID] + [k.steps(z, w / 1000) for z in k.alpha] for k, w in zip(r.keys, r.rho)]


if __name__ == "__main__":
    widths, wanted = sorted({v for r in ROWS for v in r.variances}), sorted({v for r in ROWS for p in steps(r) for v in p})
    with Pool(4) as workers:
        jobs = workers.map_async(figures, ROWS, 1)
        d = dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
        bits = dict(zip(wanted, workers.map(gk.divergence, wanted, 1)))
        jobs = jobs.get()
    env, out = centred.S[3], [[] for _ in range(4)]
    for r, x in zip(ROWS, jobs):
        (m0, s, b), (v1, v2, v0), (c1, c2), h, k = r.derived, r.variances, r.sizes, r.honest[-1], r.keys[0]
        s1, s2, s0, omega, room = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 72 - log2(r.listed)
        # the key
        one, two, w = [a + y for a, y in zip(copies(r), releases(r))], max(a + y for a, y in zip(copies(r), releases(r, 2))), k.weights(r.t)
        counts = [r.m] + [sc.C(r.m, z) * k.omega[z] for z in k.alpha]
        draws = sum(c * (c1 * 2.0 ** bits[p] + c2 * 2.0 ** bits[q] + 2.0 ** -118.1) for c, p, q in zip(counts, *steps(r)))
        unit = 2 ** sc.BITS * r.scale * math.lcm(*k.kappa.values())
        top = max(sum(c * abs(w[p]) * unit * gk.most(y.steps(p[0], a / 1000)) for p, c, _ in k.terms(r.t)[1]) for y, a in zip(r.keys, r.rho))
        embed = (c1 + c2) * (sum(counts[1:]) + 2 * r.m) * 2.001 * gk.theta(4)
        thin = max(n / 2 * (0.5 + log(0.5)) for n in r.sizes) / LN2
        out[0].append((max(one) <= 1 < two and all((y * unit).denominator == 1 for y in w.values()) and r.scale == k.scale <= 2520 and r.omega2 <= min(1 - ETA, 0.096)
                       and draws <= 2.0 ** -73.9 and r.rho[0] >= 1000 and top < 2 ** 63 and min(map(min, steps(r))) > 4 and embed < 2.0 ** -85 and thin < -170,
                       "%d %s | %d; %d; %d | %s | %.4f + %.4f; %.4f + %.4f | %.3f | %.4f; %.4f | %.2f | %.0f; %.0f | %.2f; %.2f | %d | %.1f; %.1f; %.1f | %s"
                       % (r.no, r.name, r.pools, r.blocks * r.k, r.ledger, " ".join(str(w[z, 1] * unit) for z in k.alpha), copies(r)[0], releases(r)[0], copies(r)[1], releases(r)[1], two,
                          *r.factors, k.leak()[0], v1, v2, log2(r.marked), log2(r.released), sum(counts[1:]), log2(draws), log2(top), log2(embed), " ".join("%.2f" % y for y in k.leak()[1]))))
        # level, key check and slack
        out[1].append((x["z"] <= MOST[r.form] < min(x["lower"], x["short"]) and max(abs(y / x["first"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= 0.015 + 3 * x["key"][1]
                       and x["tighter"] > 0.03 and x["failure"] <= -165 + room < x["less"] and b <= 45200 and r.slack < 2 ** 32 and m0 >= 4,
                       "%d | %d; %d; %d; %d | %.5f | %.3f; %.4f, %.4f, %.4f; %.4f, %.4f | %.2f, %.3g | %.4f +- %.4f; %.2g | %.1f; %.1f"
                       % (r.no, m0, b, r.n1, round(constant(r.big_b, r.wide) / UNIT), row_margin(r), ceil(x["z"], 3), *x["parts"], *x["again"], x["lower"], x["short"], *x["key"], x["tighter"], ceil(x["failure"]), x["less"])))
        # ripple and tails
        beta, eps = 2.0 ** -CUT_B, 2.0 ** x["ripple"][0]
        cost = lambda count: count * (2.0 ** x["ripple"][1] + (1 + 1.01 * beta) ** ORDER * (0.501 * ORDER * eps * eps + (3 if r.comb == 128 else 8) * h * 2.0 ** -77))
        ripple_cost, heavy = cost(r.released), log2((MOST[r.form] * math.e / 32) ** 32 + 4 * r.listed * 2.0 ** -240 + 32 * 2.0 ** -279)
        terms = log2(r.listed * (h * 2.0 ** x["failure"] + 2.0 ** -190 + 2.0 ** -169.9 * r.t + (1 + r.t / r.k) / P ** 4) + r.marked * 2.0 ** x["ripple"][1] + 2.0 ** -165)
        score = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
        out[2].append((eps <= 2.0 ** -25.7 <= beta / 200 and cost(2 ** 64) > 0.5 and heavy <= -165.5 and x["ripple"][1] <= -195 + 72 - log2(r.marked) and ripple_cost <= 0.01 and 2.0 ** x["wrap"] + 2.0 ** x["rounding"] + h * 2.0 ** -371 <= 2.0 ** -190 and x["deep"] <= -240 and x["rounding"] <= -200
                       and x["curve"] < -20 and max(x["shift"], -x["third"]) <= 12.4 and x["density"] <= (2.8 if r.comb == 128 else 7.5) and terms <= -89.8 and score < 0.11 and r.t <= 17 and eps >= 2.0 ** -90,
                       "%d | %.5f | %.1f; %.0f; %.3f | %.0f; %.0f | %.5f; %.0f | %.1f; %.1f | %.3f | %.1f | %.4f | %.1f; %.2f"
                       % (r.no, math.floor(1e5 * r.omega2) / 1e5, ceil(x["ripple"][0]), ceil(x["ripple"][1], 0), ceil(ripple_cost, 3), ceil(x["wrap"], 0), ceil(x["deep"], 0), x["theta"], ceil(x["rounding"], 0),
                          ceil(x["shift"]), ceil(-x["third"]), x["density"], ceil(x["curve"]), score, ceil(heavy), ceil(terms, 2))))
        # samplers, key check and loss
        n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
        dg, e1, e2, _, _ = env["errors"](r)
        spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        e1, e2, each = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot, env["asked_price"]([r])
        asked = h * r.listed * max(each, 2.0 ** -80.8) + comb(h, 2) * r.listed * c1 * 2.0 ** -105.1 + 2.0 ** -73.9
        lz = h * r.listed / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
        loss = (x["z"] + ripple_cost + asked + lz + 2.0 ** -14 + embed) / LN2 + 2 * 192 / ORDER + log2(1.0003)
        lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
        word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
        short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        entry, (c, p) = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
        rate = hints(r.fmt, r.rule, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
        out[3].append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.4 and each <= 2.0 ** -80.7
                       and s / 2 ** 64 * sqrt(1 + r.wide) < 2 ** 20.2 and r.big_b + HIGH[-1] * r.wide < 0.18 and s1 < 51430 and word < 123 and entry < 21 and lack < -23 and loss < 0.5 and c <= CAPS[0] and p <= CAPS[1] and r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)),
                       "%d | %.0f; %.0f; %.0f | %.1f; %.1f; %.1f; %.1f | %.2f; %.1f; %.1f; %.1f | %.3f | %.3f | %d, %d | %d; %.0f | %.0f; %d; %.3f"
                       % (r.no, s1, s2, s0, ceil(log2(e1)), ceil(log2(e2)), ceil(log2(n0)), ceil(log2(each)), ceil(log2(s / 2 ** 64 * sqrt(1 + r.wide)), 2), ceil(word), ceil(entry), ceil(lack), ceil(asked + lz, 3), ceil(loss, 3), c, p, r.bar, 1024 * rate,
                          x["price"]["calls"], r.ledger // r.fmt.tau, x["price"]["used"])))
    heads = ("1. row | pools; attempts of a pool; U | weights for one signer, times 2^24 D kappa | copies + releases on the first part; on the second | control, two lives | variance of a rest over rho^2, by part"
             " | sum of w | sigma^2 by part | log2 Q_e; Q_r | inner copies | log2: draws of the key; a weighted sum; Lambda_emb | t p(t)",
             "2. row | m_0; b; N_1; C_t in units | margin | count times Z - 1: sum; its parts at one honest signer; on another line, more nodes | controls: level less 0.05, chain less 2"
             " | a key fails; at 0.99 B | log2 honest failure; control, slack less 5%",
             "3. row | omega^2, down | log2 eps[2]; event B at 2^-18; Lambda_r at order 2^14 | log2 tails; terms K < -40 | theta; log2 rounding past it | log2 ratio for f_1 and f_2; for f_3 | density"
             " | log2 curvature sum | m_0 r n_1 + m_1 r^2 over P | log2: the cost of heavy draws; all terms over attempts (control, the ripple at 2^64 releases costs over 0.5 nat)",
             "4. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; n_0; price of an attempt | log2 S sqrt(1 + t); largest word of the key check; largest entry of a rest; what kappa may lack"
             " | Lambda_s with the trials | loss, bits | ciphertexts, pairs | bar; mean passes of 1,024 | calls of a pool; U / tau; share of the blocks used")
    for head, lines in zip(heads, out):
        print(head)
        for y in lines:
            check(*y)
    print("5. Steering with 64 centrings and 12 moves, and controls")
    least, loop = (1 - (1 - 0.208) ** 4096) / (256 * 0.208), lambda rounds, pi: rounds * log2(1 - pi * (1 - 1 / Q) ** 2048 / 4096)      # an image has no coefficient q - 1
    fresh = lambda k: 15 + 12 * log2(512 * k + 1) + 256 * (k - 1) * log2(129 / 2048)
    check(loop(2 ** 25, least) < -221 < loop(2 ** 24, least) and loop(2 ** 28, 1 / 256) < -369 and fresh(6) < -4900,
          "least mass of a pick %.5f; 2^25 rounds fail at 2^%.1f (control, 2^24: 2^%.1f); 2^28 rounds at any share 2^%.1f; a given string is an input with chance 2^%.0f on ML-DSA-65"
          % (least, loop(2 ** 25, least), loop(2 ** 24, least), loop(2 ** 28, 1 / 256), fresh(6)))
    by = {r.no: r for r in ROWS}
    late, held = Level(by[171]._replace(form="late")).total(by[171].level / 1000, by[171].chain, [1]), [r for r in ROWS if r.d0]
    less = [rippled(r, r.d0 - 8) for r in held]
    check(late > 1e6 and all(y[0] > -25.7 or y[1] > -123 - log2(r.marked) for r, y in zip(held, less)),
          "controls: row 171 read at 2^72 attempts gives %.3g; with D_0 less 0.0008 eps[2] is %s" % (late, ", ".join("2^%.1f" % y[0] for y in less)))
    bare = [rippled(r._replace(b5=r.b5 // 2)) for r in ROWS if not r.d0]
    check(all(y[0] > -25.7 for y in bare), "control: at half of B the rows with D_0 = 0 have eps[2] of %s" % ", ".join("2^%.1f" % y[0] for y in bare))
    old = Counted(0, F65, 17, 25, 17, 115000, 25000, 50000, 11540, 0, 0, 128, 160, 2952, 14, 20, 0, 819, 3, "early", 1, 31600, ("50.49 173.5 204.8",) * 2, (290, 23, 21), (52452, 13199, 14526), WIDE, (3, 6))
    again = Budget(17, 0.1154, 0.0, 0.0038, 128, 14, line=-6.5).total(2.952, 14, [1]) * 16384 * comb(25, 17) / QA
    check(abs(max(copies(old)) - 0.7959) < 2e-4 and abs(max(releases(old)) - 0.2010) < 2e-3 and abs(old.factors[0] - 0.977) < 1e-3 and abs(again - 0.233) < 0.003,
          "controls: row 4 of glaze-set-counts.md returns %.4f + %.4f (printed 0.7959 + 0.2010), %.3f (0.977) and %.3f (0.233)" % (max(copies(old)), max(releases(old)), old.factors[0], again))
    x = spectra(F65)
    mean = served(F65, 585, 0.65, round(585 * 0.65 * x.mean()))
    check(x.max() <= peak(F65) and mean < 0.95 < served(F65, 585, 0.65, 22000),
          "admissible challenges stay under %d at each root (largest seen %.0f); control, a ledger at the mean stops a pool after %.2f of its blocks" % (peak(F65), x.max(), mean))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
