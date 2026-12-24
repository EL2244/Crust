#!/usr/bin/env python3
"""Finer constants for Glaze on samples and levers (proofs/glaze-menu.md, section 5): the new comb, the finer relation and prices, on trial rows with the smaller reserve for each rest, which no menu lists.
Run: python3 glaze_menu_constants.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about six minutes on two cores)

Rows are on ML-DSA-65, 17 of 25, groups of nine. For each size the five rows take the base, then omega^2 = 1/128, the new comb, mu = 0.55 and the finer relation, at one set of widths.
Controls: printed figures of the bases return, and level, chain, key check, slack, D_0, the test, the cuts, the comb, the openings of the coin and the dual count fail on a changed value. The other conditions have no such run, and the rows under heading 6 of the output only print prices.
"""
import random
from multiprocessing import Pool

import _lasting_program as program
from _glaze_menu_constants import *
from _menu_finer_relation import changed, core, plays
from glaze_joined_rows import centred, check, curvature, density, failed, honest_failure, shifted, third_part

FITTED = [
    (17, 0, 125000, 31000, 60000, 14495, 216, 2148000000, 64, 0, 4387, 18, 15, 836),
    (17, 1, 125000, 31000, 60000, 14290, 216, 2119000000, 64, 228, 4325, 18, 14, 836),
    (17, 2, 125000, 31000, 60000, 14256, 216, 2115000000, 60, 206, 4315, 18, 14, 836),
    (17, 3, 125000, 31000, 60000, 14256, 216, 2115000000, 60, 206, 4274, 18, 22, 836),
    (17, 4, 125000, 31000, 60000, 14256, 216, 1010000000, 60, 206, 4242, 18, 13, 836),
    (18, 0, 122500, 30000, 60000, 11979, 172, 1795000000, 64, 0, 3697, 16, 16, 900),
    (18, 1, 122500, 30000, 60000, 11738, 172, 1761000000, 64, 160, 3622, 16, 10, 900),
    (18, 2, 122500, 30000, 60000, 11718, 172, 1758000000, 60, 144, 3616, 16, 10, 900),
    (18, 3, 122500, 30000, 60000, 11718, 172, 1758000000, 60, 144, 3581, 16, 7, 900),
    (18, 4, 122500, 30000, 60000, 11718, 172, 874000000, 60, 144, 3555, 16, 9, 900),
    (19, 0, 122500, 29500, 55000, 10689, 146, 1615000000, 64, 0, 3370, 15, 11, 926),
    (19, 1, 122500, 29500, 55000, 10441, 146, 1580000000, 64, 130, 3290, 15, 7, 926),
    (19, 2, 122500, 29500, 55000, 10425, 146, 1578000000, 60, 117, 3285, 15, 10, 926),
    (19, 3, 122500, 29500, 55000, 10425, 146, 1578000000, 60, 117, 3253, 15, 10, 926),
    (19, 4, 122500, 29500, 55000, 10425, 146, 808000000, 60, 117, 3230, 15, 10, 926),
    (21, 0, 117500, 28500, 60000, 9324, 119, 1427000000, 64, 0, 3061, 15, 8, 964),
    (21, 1, 117500, 28500, 60000, 9038, 119, 1388000000, 64, 100, 2968, 14, 7, 964),
    (21, 2, 117500, 28500, 60000, 9036, 119, 1388000000, 60, 90, 2968, 14, 7, 964),
    (21, 3, 117500, 28500, 60000, 9036, 119, 1388000000, 60, 90, 2938, 14, 7, 964),
    (21, 4, 117500, 28500, 60000, 9036, 119, 741000000, 60, 90, 2919, 14, 7, 964),
    (25, 0, 115000, 28000, 55000, 7411, 66, 1169000000, 64, 0, 2628, 13, 5, 980),
    (25, 1, 115000, 28000, 55000, 7118, 66, 1130000000, 64, 74, 2524, 13, 5, 980),
    (25, 2, 115000, 28000, 55000, 7118, 66, 1130000000, 60, 67, 2524, 13, 5, 980),
    (25, 3, 115000, 28000, 55000, 7118, 66, 1130000000, 60, 67, 2499, 13, 4, 980),
    (25, 4, 115000, 28000, 55000, 7118, 66, 657000000, 60, 67, 2485, 13, 4, 980),
]
STEPS = {}
for s, i, *cols in FITTED:
    r = fine(start(0, F65, s, 9, "17"), **({"shape": 128} if i else {}), **(FINER if i == 4 else {}))
    STEPS.setdefault(s, []).append(lift(r, mu=0.55 if i > 2 else MOST)._replace(**dict(zip(Sized._fields[5:17], cols))))
TOP, NORM_A, HEAVY = 45200, 8197, 37
TEST = plays.test(66, 32, 14, 2, 7, 1.1, 10436, 0.7 * sqrt(P), 391)
rise = lambda x, digits=1: math.ceil(x * 10 ** digits) / 10 ** digits
coins = lambda x: 1 - 2 * x * x / 64 ** 2 / LN2
sphere = lambda u: float(mp.log(mp.betainc(mp.mpf(1) / 2, 128, mp.mpf(u) ** 2, 1, regularized=True), 2))


def fails(r, slack=None):
    """log2 of the chance that an honest witness misses a range."""
    if r.con.a == 12:
        return honest_failure(r, slack)[1]
    mp.mp.dps, b = 60, r.derived[2]
    edge = (((2 ** 23 * r.n1 + 2 ** 22) / (b * NORM_A) - 7.743 - 2 ** (15 - 16.2)) / 2 ** 15 * NORM_A - sqrt(257) / 2) / 8192
    return log2(sum(2.0 ** (x + 200) for x in (gap_fails(r, slack), sphere(edge), 1 - 2 * 7.743 ** 2 / LN2, -189.7, coins(19997 * 2 ** 23 / (b * NORM_A))))) - 200


def figures(r):
    budget, hs, level = Level(r), list(r.honest), r.level / 1000
    theta, tails, key = r.big_b * sqrt(r.t - 1) / 40, [budget.tails(level, r.chain, h) for h in hs], key_fails(r)
    return dict(z=budget.total(level, r.chain, hs), lower=budget.total(level - 0.05, r.chain, hs), short=budget.total(level, r.chain - 2, hs), wrap=max(x[0] for x in tails), deep=max(x[1] for x in tails),
                rounding=r.t - 1 - theta ** 2 / (2 * (r.t - 1) * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2, shift=shifted(r.big_b, r.wide, 2 * theta), third=third_part(r),
                density=density(r.big_b, r.wide, r.comb) * r.comb / len(COMBS[r.comb]), curve=curvature(r.big_b, r.wide, r.comb), ripple=rippled(r), bare=rippled(r._replace(d0=r.d0 - 8)) if r.d0 else None,
                failure=fails(r), less=fails(r, round(0.95 * r.slack)), key=key(r.big_b), tighter=key(r.big_b * 0.99)[0], dual=dual_rest(r.fmt, r.variances, float(r.omega2) / 2),
                cells=cells_of(r, first=(18, 22, 26), sure=(20,)))


def priced(x): return cells_of(settle(x[1]), first=(22,), later=(7.5,), sure=())


if __name__ == "__main__":
    r17, rows = STEPS[17][4], [r for s in STEPS for r in STEPS[s]]
    tried = [("as it stands", r17), ("a floor at 0.7 of the mean", fine(r17, floor=0.7)), ("W = 2.8", fine(r17, w=2.8)), ("W = 4.2", fine(r17, w=4.2)), ("a key fails with 0.05", lift(r17, fail=0.05)),
             ("omega from the diagonal", fine(r17, shape=True)), ("comb of 128", r17._replace(comb=128)), ("dither of 2^-16", fine(r17, r1=16)), ("14 and 16 bits, 45 more values", fine(r17, a=14, rot=16, r1=17, values=45)),
             ("21 sign, as it stands", STEPS[21][4]), ("21 sign, comb of 32", STEPS[21][4]._replace(comb=32)), ("25 sign, as it stands", STEPS[25][4]), ("25 sign, comb of 32", STEPS[25][4]._replace(comb=32)),
             ("25 sign, comb of 16", STEPS[25][4]._replace(comb=16))]
    on87 = fine(start(0, F87, 17, 6, "17"))._replace(dev1=102500, dev2=25000, dev0=55000, m1=90, k=4, b5=5700, comb=128)
    tried += [("ML-DSA-87, narrower key, groups of six, base", on87), ("the same with omega, comb and mu", lift(fine(on87, shape=128), mu=0.55)._replace(comb=60)), ("and the relation", lift(fine(on87, shape=128, **FINER), mu=0.55)._replace(comb=60))]
    widths = sorted({v for r in rows for v in r.variances})
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        jobs, d, kills = workers.map(figures, rows, 1), dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1))), workers.map(priced, tried, 1)
    print("1. Smoothing")
    old, void = dual(F65, (32 * 1183 ** 2, 1183 ** 2, 1183 ** 2), 1.0), dual(F65, r17.variances, 1 / 256)
    narrow = dual_rest(F65, [v / 40 for v in r17.variances], 1 / 256)
    check(abs(old + 353.86) < 0.01 and void > 0 and narrow > 0, "controls: Rime's count returns 2^%.2f (printed -353.86); at omega^2 Sigma_0 / 2 alone it is void, 2^%.0f, and so is the new one at Sigma_0 / 40, 2^%.0f" % (old, void, narrow))
    wide87 = [dual_rest(F87, start(0, F87, s, 6, "17").variances, 2.0 ** -11) for s in (17, 25)]
    check(max(wide87) < -4000, "ML-DSA-87 at the widths for 17 and 25 signers and omega^2 = 2^-10: 2^%.0f and 2^%.0f" % tuple(wide87))
    print("2. The comb")
    plain = lambda c, x: log2(2 * float(np.exp(log_c(c) - joined.PHI ** 2 * x * x / 2).sum()))
    for c, at in ((64, 0.026), (60, 0.0205), (32, 0.042), (16, 0.085)):
        e = np.sort(np.array(COMBS[c]) * UNIT)
        print("      %d points%s: ripple 2^%.1f at %.4f, 2^%.1f at 0.0205; C %.6f, C' %.4f, least gap %.5f, ends %.4f and %.4f" % (len(e), ", new" * (c != 64), plain(c, at), at, plain(c, 0.0205), np.exp(e).mean() / (2 * LN2), SUP[c],
              np.diff(np.append(e, e[0] + LN2)).min(), e[0], e[-1]))
    COMBS[61] = [x + 1000 * (i == 20) for i, x in enumerate(COMBS[60])]
    check(abs(plain(64, 0.026) + 40.6) < 0.1 and plain(60, 0.0205) < -32.8 and plain(61, 0.0205) > -30, "the printed comb returns 2^-40.6; control, one point moved by 1,000 units gives 2^%.1f" % plain(61, 0.0205))
    program.COMB[60] = COMBS[60]
    program.FORMS[60] = [[program.moebius([pow(t[i], e, P) for t in [program.moebius(COMBS[60][4 * b:4 * b + 4]) for b in range(16)]]) for i in range(4)] for e in (1, 2)]
    two = changed("lasting_samples_levers", "_two_low_bits", [("monomials(n, 3), monomials(n + 3, 4 if points == 128 else 3)", "monomials(n, 2), monomials(n + 2, 4)"), ("for i in range(1, 8)]", "for i in range(1, 4)]")], 'if __name__ == "__main__":')
    two.coin, rng = coin, random.Random(5)
    for n, t in ((12, 1), (18, 1), (18, 0)):
        runs = [two.played_coin(n, 60, t, (k, j), rng) for k in range(n + 1) for j in range(k % 4, 64, 4)]
        lies = [two.played_coin(n, 60, t, (3, 5), rng, x) for x in list(range(coin(n, 60, t, True)[1] + 1)) + [("square", i) for i in range(n + 6)]]
        check(all(x[0] and x[1:3] == coin(n, 60, t, True)[1::2] and x[3] == 0 and x[5] for x in runs) and all(x[3] == x[4] != 0 for x in lies),
              "in the clear, chain %d, tree %d: %d coins are true with %d masks in %d rounds (the printed comb has %d in %d), and %d false openings leave the weighted error" % (n, t, len(runs), *runs[0][1:3], *coin(n, 64, t, True)[1::2], len(lies)))
    print("3. The finer relation")
    x, br = TEST, TOP * NORM_A
    a, b = plays.test(64, 32, 14, 2, 7, 1.1, 10436, 0.7 * sqrt(P), 391), plays.test(59, 32, 14, 2, 9, 1.1, 7651, 0.7 * sqrt(P), 391)
    check(x["error"] <= -197.5 and x["clip"] <= -80.5 and 4 * x["sigma"] < 2 ** 25 and a["error"] > -192.6 and abs(b["error"] + 195.9) < 0.05,
          "the test (66; 32; 14; 2) on the length 10,436 at d <= 7: error 2^%.1f, clip 2^%.1f, %.2f trials, entries of 26 bits; controls, 64 rows 2^%.1f, and the printed test 2^%.1f" % (x["error"], x["clip"], 2 / x["kept"], a["error"], b["error"]))
    cuts = lambda dd, nb=20000: (dd * (479 * br + 2 ** 17 * (1200000 + 1)) / P, dd * (454 * br + 2 ** 23 * (nb + 2)) / P)
    mp.mp.dps = 200
    event = log2(2.0 ** (coins(454) + 200) + 2.0 ** (sphere(0.92) + 200) + 2.0 ** (1 - 2 * 12 ** 2 / LN2 + 200)) - 200
    check(max(cuts(49)) < 1 < min(cuts(64)) and cuts(49, 2 ** 15)[1] > 1 and (2 ** 15 * (0.92 + 2 ** -15.6) + 12 + 454) / 64 < 479 and event < -144,
          "cuts on the event: %.4f P and %.4f P; it fails with 2^%.1f; controls, d = 8 gives %.2f and %.2f, and eight plain limbs on n_b %.2f" % (*cuts(49), event, *cuts(64), cuts(49, 2 ** 15)[1]))
    rest = max(core.greedy(g, 2)[1] for g in range(NORM_A ** 2 - 8183 ** 2 + 1))
    check(rest <= 63 and NORM_A ** 2 + TOP ** 2 // 49 + 5478 <= 10436 ** 2 and 3 * sum(core.ranges(r17)["nb"][0]) == 39999, "roots leave at most %d of the gap of the norm; the length is 10,436 at most; n_b runs from -20,000 to 19,999; %d values" % (rest, sum(core.counts(r17)[:3])))
    env, out = centred.S[3], [[], [], []]
    for r, x in zip(rows, jobs):
        (m0, s, b), (v1, v2, v0), (c1, c2), i = r.derived, r.variances, r.sizes, STEPS[r.signers].index(r)
        s1, s2, omega, cost, c = sqrt(v1), sqrt(v2), sqrt(r.omega2), ripple_cost(r, x["ripple"]), x["cells"]
        out[2].append((True, "%d, %d | %s | %s | %s" % (r.signers, i, "; ".join(map(show, c["again"])), show(c["sure"][0]), "; ".join(map(show, c["often"])))))
        heavy = log2((r.opt.mu * math.e / HEAVY) ** HEAVY + 4 * r.most * 2.0 ** -240 + HEAVY * 2.0 ** -279)
        terms = log2(r.units * 2.0 ** x["failure"] + r.most * (2.0 ** -190 + 2.0 ** -169.9 * r.signers + 16 * 2.0 ** event + 1 / P ** 4 + 2.0 ** x["ripple"][1] + 2.0 ** -221) + 2.0 ** -165)
        out[0].append((x["z"] <= r.opt.mu < min(x["lower"], x["short"]) and x["key"][0] <= r.opt.fail + 3 * x["key"][1] and x["tighter"] > 2 * r.opt.fail and x["failure"] <= goal_f(r) < x["less"] and b <= TOP and r.n1 + 2 ** 15 <= 1200000
                       and -90 <= x["ripple"][0] <= -CUT_B - log2(200) and cost <= RIPPLE and (not r.d0 or ripple_cost(r, x["bare"]) > RIPPLE) and heavy <= -165.5 and max(x["wrap"], x["rounding"]) <= -195 and x["deep"] <= -240
                       and x["curve"] < -20 and max(x["shift"], -x["third"]) <= 12.4 and x["density"] <= (18 if r.comb == 60 else 7.5) and terms <= -89.8 and x["dual"] < -4000,
                       "%d, %d | %d; %d; %d | %.5f; %d; %d; %d; %.4f; %.3f; %d; %d | %d; %d | %.5f; %.3f; %.2f, %.3g | %.4f | %.1f; %.1f | %.1f; %.0f; %.4f | %.0f; %.1f; %.1f; %.1f | %.1f; %.2f; %.0f"
                       % (r.signers, i, r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.comb, r.d0 / 1e4, r.level / 1000, r.chain, r.k, m0, b, r.margin, rise(x["z"], 3), x["lower"], x["short"], x["key"][0],
                          rise(x["failure"]), x["less"], rise(x["ripple"][0]), rise(x["ripple"][1], 0), rise(cost, 4), rise(x["wrap"], 0), rise(x["shift"]), rise(-x["third"]), x["density"], rise(heavy), rise(terms, 2), rise(x["dual"], 0))))
        n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
        dg, e1, e2, _, _ = env["errors"](r)
        e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        each = env["asked_price"]([r]) + 1.001 * env["shifts"](0, 2.0 ** -43)[1]
        small = r.units * (each + 4 * c1 * 2.0 ** -105.1) + 2.0 ** -71.5 + r.units / r.k * 4 / TEST["kept"] * (2.0 ** TEST["clip"] / (2 - TEST["kept"]) + 2.0 ** -87.1)
        loss = (x["z"] + cost + small + 2.0 ** -14 + 2.0 ** -89) / LN2 + 2 * 192 / ORDER + log2(1.0003)
        lattice, room = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi), sqrt(2 * math.pi) / sqrt(16.0 ** -2 + 1 / (omega * s2) ** 2)
        out[1].append((lattice < room and v1 >= 64 * r.fmt.smooth ** 2 and v2 >= 2 * r.fmt.smooth ** 2 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -43 and each <= 2.0 ** -79 and r.big_b + HIGH[-1] * r.wide < 0.18 and loss < (0.83 if i > 2 else 0.5),
                       "%d, %d | %.0f | %.1f; %.1f | %.1f; %.1f; %.1f | %.1f | %.3f" % (r.signers, i, omega * s2, lattice, room, rise(log2(e1)), rise(log2(e2)), rise(log2(each)), rise(log2(small)), rise(loss, 3))))
    for head, lines in zip(("4. size, step | deviations | B; m_1; slack / 10^6; comb; D_0; level; chain; block | m_0; b | margin; mu; controls, level less 0.05 and chain less 2 | a key fails | log2 honest failure; control, slack less 5%"
                            " | log2 eps, event B; Lambda_r | log2: tails; ratios; density | log2: 37 heavy draws; terms over attempts; mean dual sum",
                            "5. size, step | omega sigma_2 | smoothing of the integers: needed; at hand | log2 eta_1; eta_2; an attempt | log2 of samplers and trials | loss, bits",
                            "6. size, step | first signature, pools repeat, within 18; 22; 26 rounds | chance 0.99 within 20 | a set that signs often, within 7.5; 10"), out):
        print(head)
        for y in lines:
            check(*y)
    x = cells_of(fine({r.no: r for r in ROWS}[44]), first=(22, 26), sure=())
    check([show(y).split(" (")[0] for y in x["again"] + x["often"]] == ["485; 317", "452; 308", "449; 235", "398; 221"], "control: row 44 returns its printed cells")
    print("7. Priced beside the last rows, at their widths and blocks: first signature within 22 rounds | often, within 7.5")
    for (name, _), y in zip(tried, kills):
        print("      %s: %s | %s" % (name, show(y["again"][0]), show(y["often"][0])))
    exact = Level(r17)
    exact.up = honest_mgf(exact.z, r17.big_b, r17.wide)
    at = lambda budget: least(20, 9000, lambda y: budget.total(y / 1000, 80, [1]) <= 0.55) / 1000
    print("      the level with no cut of the chain is %.3f, and %.3f if cheaters had exactly honest scores; past the count the loss is 0.9 bit at 2^%.2f attempts" % (at(Level(r17)), at(exact), 44 + log2((0.9 - 0.01 - 0.032) * LN2 / 0.55)))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
