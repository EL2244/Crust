#!/usr/bin/env python3
"""The conditions that the joined form of Glaze reads on rows for 2^44 attempts of each party: level, key check, slack, ripple, tails, samplers,
loss and the tossed layout. Parts 1 and 2, on keys, are in glaze_sized_keys.py. Parts 3, 4, 6 and 7 have controls that must fail, part 5 has none, and part 7 also returns printed figures.
Run: python3 glaze_sized_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about ten minutes on two cores)

Pools with h honest members hold Q^(h) attempts, with sum_h h Q^(h) <= m 2^44, so a term x(h) for each attempt is read as m 2^44 max_h x(h)/h.
"""
from multiprocessing import Pool

from _glaze_sized import *
from glaze_joined_rows import BIG, TEST, TRIALS, centred, check, curvature, density, failed, honest_failure, shifted, third_part

TRIAL = 2.0 ** -87.3
rise = lambda x, digits=1: math.ceil(x * 10 ** digits) / 10 ** digits


def figures(r):
    budget, hs, level = Level(r), list(r.honest), r.level / 1000
    theta, tails, fails = r.big_b * sqrt(r.t - 1) / 40, [budget.tails(level, r.chain, h) for h in hs], key_fails(r)
    return dict(z=budget.total(level, r.chain, hs), parts=budget.parts(level, r.chain, hs[0]), lower=budget.total(level - 0.05, r.chain, hs), short=budget.total(level, r.chain - 2, hs),
                again=(Level(r, line=2.0).total(level, r.chain, hs), Level(r, nodes=80).total(level, r.chain, hs)), wrap=max(x[0] for x in tails), deep=max(x[1] for x in tails),
                theta=theta, rounding=r.t - 1 - theta ** 2 / (2 * (r.t - 1) * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2, shift=shifted(r.big_b, r.wide, 2 * theta),
                third=third_part(r), density=density(r.big_b, r.wide, r.comb), curve=curvature(r.big_b, r.wide, r.comb), ripple=rippled(r), failure=honest_failure(r)[1],
                less=honest_failure(r, round(0.95 * r.slack))[1], key=fails(r.big_b), tighter=fails(r.big_b * 0.99)[0],
                bare=rippled(r._replace(d0=r.d0 - 8) if r.d0 else r._replace(b5=r.b5 // 5)))


if __name__ == "__main__":
    widths = sorted({v for r in ROWS for v in r.variances})
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        jobs, d = workers.map(figures, ROWS, 1), dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
    env, out, x7 = centred.S[3], [[] for _ in range(4)], layout_of(*TOSSED)
    for r, x in zip(ROWS, jobs):
        (m0, s, b), (v1, v2, v0), (c1, c2), goal = r.derived, r.variances, r.sizes, 0.005 if r.signers > r.t else 0.015
        s1, s2, s0, omega = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2)
        draws, end = (2.0 ** -71.5, 2.0 ** -14 + 2.0 ** -89) if r.h else (2.0 ** -73.9, 2.0 ** -11)  # bounds that glaze_sized_keys.py checks
        out[0].append((x["z"] <= MOST < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= goal + 3 * x["key"][1] and x["tighter"] > 2 * goal
                       and x["failure"] <= goal_f(r) < x["less"] and b <= 45200 and r.slack < 2 ** 32 and m0 >= 4 and r.signers <= 2 * r.t - 1,
                       "%d %s | %.2f; %.2f | %d; %d; %d; %d; %d | %.5f | %.3f; %.4f, %.4f, %.4f | %.2f, %.3g | %.4f +- %.4f; %.2g | %.1f; %.1f" % (r.no, r.name, log2(r.most), log2(r.released), m0, b, r.n1,
                       round(constant(r.big_b, r.wide) / UNIT), int(1000 * r.rest), row_margin(r), rise(x["z"], 3), *x["parts"], x["lower"], x["short"], *x["key"], x["tighter"], rise(x["failure"]), x["less"])))
        cost, heavy = ripple_cost(r, x["ripple"]), log2((MOST * math.e / 32) ** 32 + 4 * r.most * 2.0 ** -240 + 32 * 2.0 ** -279)
        terms = log2(r.units * 2.0 ** x["failure"] + r.most * (2.0 ** -190 + 2.0 ** -169.9 * r.signers + (1 + r.t / r.k) / P ** 4 + 2.0 ** x["ripple"][1] + 2.0 ** -221) + 2.0 ** -165)
        score, bad = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P, x["bare"][0] > -CUT_B - log2(200) or ripple_cost(r, x["bare"]) > RIPPLE or x["bare"][1] + log2(r.most) > -96
        out[1].append((-90 <= x["ripple"][0] <= -CUT_B - log2(200) and cost <= RIPPLE and bad and heavy <= -165.5 and 2.0 ** x["wrap"] + 2.0 ** x["rounding"] + r.honest[-1] * 2.0 ** -371 <= 2.0 ** -190
                       and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -20 and max(x["shift"], -x["third"]) <= 12.4 and x["density"] <= (2.8 if r.comb == 128 else 7.5)
                       and terms <= -89.8 and score < 0.12 and r.t <= 17 and r.omega2 < 0.096,
                       "%d | %.5f | %.1f; %.0f; %.4f; %.1f | %.0f; %.0f; %.0f | %.1f; %.1f | %.2f | %.1f | %.3f | %.1f; %.2f" % (r.no, math.floor(1e5 * r.omega2) / 1e5, rise(x["ripple"][0]), rise(x["ripple"][1], 0), rise(cost, 4),
                       x["bare"][0], rise(x["wrap"], 0), rise(x["deep"], 0), rise(x["rounding"], 0), rise(x["shift"]), rise(-x["third"]), x["density"], rise(x["curve"]), score, rise(heavy), rise(terms, 2))))
        n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
        dg, e1, e2, _, _ = env["errors"](r)
        spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        e1, e2, each = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot, env["asked_price"]([r])
        asked = r.units * (max(each, 2.0 ** -80.8) + (r.honest[-1] - 1) / 2 * c1 * 2.0 ** -105.1) + draws
        lz = max(r.units / r.k, 2 ** 11) * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
        loss = (x["z"] + cost + asked + lz + end) / LN2 + 2 * 192 / ORDER + log2(1.0003)
        lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
        word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
        short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        entry, (c, p) = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
        rate, slope = hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0], r.big_b + HIGH[-1] * r.wide
        out[2].append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -80.5 and each <= 2.0 ** -80
                       and s / 2 ** 64 * sqrt(1 + r.wide) < 2 ** 20.9 and slope < 0.18 and s1 < 51430 and word < 123 and entry < 21 and lack < -23 and loss < 0.5 and c <= CAPS[0] and p <= CAPS[1]
                       and r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)),
                       "%d | %.0f; %.0f; %.0f | %.1f; %.1f; %.1f; %.1f | %.2f; %.1f; %.1f; %.1f; %.3f | %.1f | %.3f | %d, %d | %d; %.0f" % (r.no, s1, s2, s0, rise(log2(e1)), rise(log2(e2)), rise(log2(n0)), rise(log2(each)),
                       rise(log2(s / 2 ** 64 * sqrt(1 + r.wide)), 2), rise(word), rise(entry), rise(lack), slope, rise(log2(asked + lz)), rise(loss, 3), c, p, r.bar, 1024 * rate)))
        nats, term = freed(r, x7, CUT_X)
        h = max(r.honest, key=lambda h: mass(r, h, CUT_X)[1] / h)
        out[3].append((nats <= 0.03 and term <= -102, "%d | %d; %.2f; %.1f | %.4f | %.1f | %.3f" % (r.no, h, *mass(r, h, CUT_X), rise(nats, 4), rise(term), rise(loss + nats / LN2, 3))))
    heads = ("3. row | log2: attempts; releases | m_0; b; N_1; C_t in units; v | margin | count times Z - 1: sum; parts at the least h | controls: level less 0.05, chain less 2 | a key fails; at 0.99 B"
             " | log2 honest failure; control, slack less 5%",
             "4. row | omega^2, down | log2 eps[2]; event B at 2^-18; Lambda_r at order 2^14; control, eps[2] at D_0 less 0.0008 or at a fifth of B | log2: tails; terms K < -40; roundings | log2 ratios for f_1, f_2; f_3"
             " | density | log2 curvature sum | products over P | log2: heavy draws; all terms over attempts",
             "5. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; n_0; an attempt | log2 scale; word; entry; lack of kappa; B + t rho | log2 Lambda_s with the trials | loss, bits | ciphertexts, pairs | bar; mean of 1,024",
             "6. The tossed proof at the cut 2^%d. row | worst h; x_0; G | nats added | log2 of the added term | loss, bits" % CUT_X)
    for head, lines in zip(heads, out):
        print(head)
        for y in lines:
            check(*y)
    s, beta, q, eta, log_n = TOSSED
    words = lb(2 ** log_n, q - 1) + 64 * log2((q - 1) / 2 ** log_n)
    fewer = [layout_of(s, beta, q - 1, eta, log_n), layout_of(s, beta, q, eta - 1, log_n)]
    check(x7["hashed"] <= -192.6 and x7["masks"] == 4 and words < -400 and s * x7["shape"]["rows"] >= 817 and up(131, s) * 2 <= x7["shape"]["rows"] and all(max(freed(r, y, CUT_X)[0] for r in ROWS) > 0.03 for y in fewer),
          "layout: %d rows of %d, %d layers of %d columns, d_0 %d, 2^%d leaves, %d tests, %d positions; log2: test %.1f, positions %.1f, combinations %.1f, points %.1f, hashed %.1f, a closed leaf %.0f, 64 words fall short %.0f;"
          " %.0f B (%s), %.2f of the joined hashing; controls, one position or one test less add %.2g and %.2g nat"
          % (x7["shape"]["rows"], s, beta, x7["shape"]["nc"], x7["shape"]["d0"], log_n, eta, q, x7["test"], x7["call"], *x7["errors"][1:3], x7["hashed"], -s * log2(P), words, x7["size"],
             ", ".join("%s %.0f" % y for y in x7["shape"]["parts"].items()), x7["hashes"], *(max(freed(r, y, CUT_X)[0] for r in ROWS) for y in fewer)))
    print("7. Controls")
    old = {r.no: Sized(*r, r.widths, 0, 72 - log2(r.m / r.honest[0]), 1) for r in joined.ROWS}
    seen = [Level(old[n]).total(old[n].level / 1000, old[n].chain, list(old[n].honest)[:1]) for n in (203, 213, 214)]
    check(all(abs(a - b) < 1e-3 for a, b in zip(seen, (0.246, 0.255, 0.256))) and round(layout_of(15, 4, 10, 9, 13)["size"]) == 16398 and abs(mass(old[213], 9, -90)[1] - 173) < 1,
          "at 2^72 attempts the programs return %.3f, %.3f and %.3f on rows 203, 213 and 214 (printed 0.246, 0.255, 0.256), a tossed proof of 16,398 B and G = 173 on row 213" % tuple(seen))
    by = {r.no: r for r in ROWS}
    far = Level(by[44]._replace(lq=72 - log2(9))).total(by[44].level / 1000, by[44].chain, [1])
    check(far > 1e6 and ripple_cost(by[41], jobs[0]["ripple"], 2.0 ** 64) > 1, "row 44 read at 2^72 attempts gives %.2g, and the ripple of row 41 at 2^64 releases costs over one nat" % far)
    fails = {r.no: x["key"][0] for r, x in zip(ROWS, jobs)}
    check(all(len({(by[a].rho, by[a].h) for a in x}) == 1 and sum(fails[a] for a in x) < 0.032 for x in LISTS), "lists of one class, and the chance that their key fails: "
          + ", ".join("%s %.3f" % (x, sum(fails[a] for a in x)) for x in LISTS))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
