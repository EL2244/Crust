#!/usr/bin/env python3
"""The conditions of the tail form of Glaze on groups: the tail of the key check, the cut, and what the joined form reads of each row. Parts 1 to 4 each have a control that must fail, and part 5 prints figures with no check.
Run: python3 groups_tail_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about six minutes)

The keys are those of glaze_groups_rows.py, which checks them. The programs for level, slack, ripple, tails and samplers are those of glaze_joined_rows.py.
"""
import glaze_groups_prices as groups
import glaze_joined_rows as joined
import group_keys_key as gk
from _groups_tail import *
from glaze_joined_rows import BIG, TEST, TRIALS, centred, check, failed, honest_failure

TRIAL, EPS = 2.0 ** -87.3, 2.0 ** -40.5
joined.key_fails = lambda r: (lambda b: (0.0, 0.0))

if __name__ == "__main__":
    print("1. row | mode | m_0; b; unit of kappa times the root of the mean | eps over the root of the mean | log2 delta (K3, K4); asked | log2 of a cut; asked | log2 eps_chk | controls: B less 2%, m_0 less 3")
    for r in TAILS:
        mean, (d, both), c, m = roots(r)[0], fail(r, True), cut(r), log2(r.honest_rests)
        pair = np.logaddexp2.reduce([a - min(-2 * d / (1 + x), 199) for a, x in pairs(r.key)])
        total = np.logaddexp2.reduce([m + d if r.mode == "spared" else pair, m + c, m - 199])
        less, coarse = fail(r._replace(b5=round(0.98 * r.b5)), fine=3000, keep=1), cut(r._replace(m0=r.m0 - 3))
        check(total < -92 and less > -asked(r) and coarse > -93 - m and r.m0 < 128 and r.derived[2] <= 45200,
              "%d | %s | %d; %d; %.0f | %.4f | %.1f (%.1f, %.1f); %.1f | %.1f; %.1f | %.2f | %.1f, %.1f" % (r.no, r.mode, r.m0, r.derived[2], limits(r)[0] * sqrt(mean),
              eps(r, 1, parts(r)[3], log(512)) / sqrt(mean), d, both[0][0], both[1][0], -asked(r), c, -93 - m, total, less, coarse))
    print("2. The coupling and a short rest")
    least = min(r.key.steps(z, w / 1000) for r in TAILS for z in r.key.alpha for w in r.rho)
    values = 2 * 3840 * max(r.key.counts()[1] for r in TAILS)
    factor = lambda v: exp(values * gk.theta(v * least / (least + v)))
    short = max(n / 2 * (x - 1 - log(x)) * -1 / LN2 for n in (1792, 2048) for x in [(sqrt(0.5) + 0.01) ** 2])
    check(2 * 1.009 * 1.04 < FACTOR < 2 * 1.009 * factor(0.8) and factor(1) < 1.04 and short < -200, "least variance of a copy %d, values in two rests 2^%.1f, factor %.3f, in all %.3f; control, a normal value of variance 0.8: %.2f; a short part 2^%.0f"
          % (least, log2(values), factor(1), 2 * 1.009 * factor(1), factor(0.8), short))
    print("3. row | Q_a (Z - 1); controls, level less 0.05, chain less 2 | margin | log2 honest failure; slack less 5% | eps[2]; B | tails | ratios | eta_1; eta_2; n_0 | Lambda_s; Lambda_z | loss, bits | bar; mean passes | log2 error of a target; G; Q_a (Z' - Z)")
    env, order = centred.S[3], sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * EPS * EPS))
    for r in TAILS:
        x, less = joined.figures(r), honest_failure(r, round(0.95 * r.slack))[1]
        (m0, s, b), (v1, v2, v0), (c1, c2), h, k = r.derived, r.variances, r.sizes, r.honest[-1], r.key
        s1, s2, s0, omega, tau = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 3
        counts = [r.m] + [comb(r.m, z) * k.omega[z] for z in k.alpha]
        embed = (c1 + c2) * (sum(counts[1:]) + 2 * r.m) * 2.001 * gk.theta(4)
        d = {v: centred.divergence((v, 0)) for v in r.variances}
        n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
        dg, e1, e2, _, _ = env["errors"](r)
        e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        each = env["asked_price"]([r])
        own = h * QA * max(each, 2.0 ** -80.8) + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + 2.0 ** -71.5
        lz = h * QA / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
        loss = (x["z"] + 2.0 ** -13 * tau * h + own + lz + 2.0 ** -14 + embed) / LN2 + 2 * 192 / order + 192 / 2 ** 14 + log2(1.0003)
        lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
        word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
        score, entry = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P, log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau))
        (c, p), rate = layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2], hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
        short_ = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short_ / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        mass, more = max(groups.tossed.mass(r, y) for y in r.honest), groups.added(r)
        check(lack < -23 and mass < 13 and more <= 0.0021 and loss + more / LN2 < 0.49 and r.big_b + r.wide * HIGH[-1] < 0.18 and s1 < 38800 and log2(7 * 256) + 42 + 64 + log2(12 * r.signers) < 125.3
              and r.blocks == groups.plain(r, r.k)["size"] // r.k and x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["failure"][1] <= -165 < less and r.slack < 2 ** 32
              and x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30
              and max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= tau and score < 0.11 and 2 * x["theta"] <= r.big_b / 5 and r.omega2 < 0.096
              and s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.1
              and own <= 0.021 and word < 124 and entry < 21 and loss < 0.5 and c <= CAPS[0] and p <= CAPS[1] and r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)),
              "%d | %.4f; %.3f, %.3g | %.5f | %.2f; %.1f | %.2f; %.0f | %.0f; %.0f | %.2f; %.2f | %.2f; %.2f; %.2f | %.4f; %.4f | %.3f | %d; %.0f | %.1f; %.1f; %.4f" % (r.no, x["z"], x["lower"], x["short"], row_margin(r), x["failure"][1], less,
              *x["ripple"], x["wrap"], x["deep"], x["shift"], -x["third"], log2(e1), log2(e2), log2(n0), own, lz, loss, r.bar, 1024 * rate, lack, mass, more))
    print("4. The program in integers against the tail of the key check, and the bound against samples")
    r, rng = TAILS[1], np.random.default_rng(1)
    dev = np.repeat(np.sqrt(parts(r)[2][[0, 1]]) * r.scale, [7, 8])[:, None]
    seen = []
    for i in range(160):
        x = rng.standard_normal((15, 256)) * dev
        if i % 4 == 1:
            x += 0.35 * dev * np.cos(np.pi * (2 * rng.integers(128) + 1) * np.arange(256) / 256 + rng.random((15, 1)) * 6.3)
        if i % 4 == 2:
            x = (x + 0.3 * np.concatenate([-x[:, -1:], x[:, :-1]], 1)) / sqrt(1.09)
        x = np.rint(x * sqrt(rng.uniform(0.9, 1.0) / sufficient(x, r)[1])).astype(np.int64)
        seen.append((sufficient(x, r), key_check(x, r)))
    good, lifts = [b for a, b in seen if a[0]], [b[2] for a, b in seen if b[2] and b[2][2] <= 364]
    check(len(good) > 20 and all(b[0] == "pass" for b in good) and any(b[0] != "pass" for a, b in seen) and max(y[0] for y in lifts) <= 83 and max(y[1] for y in lifts) < 82,
          "rests near the bars: %d of 160 meet the conditions and all of these pass; %d others pass, %d fail, %d were cut; with no cut the raise is %d at most and the error at a root %.0f"
          % (len(good), sum(b[0] == "pass" for a, b in seen) - len(good), sum(b[0] != "pass" for a, b in seen), sum(bool(b[2]) and b[2][2] > 364 for a, b in seen), max(y[0] for y in lifts), max(y[1] for y in lifts)))
    wrong = r._replace(b5=round(1.03 * r.b5))
    check(any(sufficient(x, wrong)[0] and key_check(x, r)[0] != "pass" for x in (np.rint((lambda y: y * sqrt(1.0 / sufficient(y, r)[1]))(rng.standard_normal((15, 256)) * dev)).astype(np.int64) for _ in range(12))),
          "control: the conditions at 1.03 B admit a rest that the program refuses")
    out = []
    for share in (0.8, 0.84, 0.88):
        y = r._replace(b5=round(share * r.b5))
        out.append((share, log2(key_fails(y)(y.big_b)[0] / y.rests), fail(y)))
    check(all(a < b < a + 20 for _, a, b in out), "B times, log2 of a failure by importance sampling on the check, and the bound: " + "; ".join("%.2f, %.1f, %.1f" % z for z in out))
    mean, unit = roots(r)[0], limits(r)[0]
    g = np.sqrt(sum(w * rng.standard_gamma(a, (200000, 128)) for a, w in zip(parts(r)[0], parts(r)[1] * parts(r)[2])))
    top = unit * abs(g @ np.cos(np.pi * np.outer(2 * np.arange(128) + 1, np.arange(1, 128)) / 256)).max(1) / 128
    out = [(a, log2((top > a).mean()), cut(r, a)) for a in (105, 120, 135)]
    check(all(a < b for _, a, b in out), "a coefficient of kappa over a bar, log2 by 200,000 samples, and the bound: " + "; ".join("%d, %.1f, %.1f" % z for z in out))
    import _groups_tail as tail
    own, plain, forward = fail(r), cut(r._replace(m0=ceil(4017 * r.b5 / 10 ** 6))), eps(r, 1.5, parts(r)[3], 120) / sqrt(mean)
    tail.RAISE = 32
    small = TAILS[3]
    print("5. Row %d: a cut at the scale of the joined form 2^%.0f; eps under the coupling %.4f (row 164: %.4f); delta 2^%.1f, and 2^%.1f with a raise of 32" % (r.no, plain, forward, eps(small, 1.5, parts(small)[3], 120) / sqrt(roots(small)[0]), own, fail(r)))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
