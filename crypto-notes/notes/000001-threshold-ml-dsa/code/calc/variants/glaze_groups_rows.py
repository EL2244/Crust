#!/usr/bin/env python3
"""The conditions that the joined form of Glaze reads on a key on small groups: the key and its budget, the level, the key check over all sets,
the slack, the ripple, the tails, the samplers, the loss on rows and on lists, the sizes of words, the slope and the widening of a response. They serve Tables 2 and 3 of
proofs/glaze-groups.md, the text after them and its rules on widths. The tails, the samplers and the sizes in parts 1, 4 and 8 have no control that must fail, and each of the others has one.
Run: python3 glaze_groups_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

The programs are those of glaze_joined_rows.py and group_keys_key.py. The loss has no grid step, and takes the factor of the embedding. On a list it reads
each constant at the worst listed row, as Theorem A does. The widening counts the rounding of a part and of a rest as a uniform error.
"""
from multiprocessing import Pool

import _glaze_joined as joined
import group_keys_key as gk
from _glaze_groups import *
from glaze_joined_rows import BIG, TEST, TRIALS, centred, check, failed, figures, honest_failure

TRIAL, EPS = 2.0 ** -87.3, 2.0 ** -40.5
steps = lambda r: [[r.m ** 2 * NOISE * 4 ** GRID] + [r.key.steps(z, w / 1000) for z in r.key.alpha] for w in r.rho]


ORDER = sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * EPS * EPS))
Spent = namedtuple("Spent", "z h tau each k embed first")  # Q_a (Z - 1), h_max, the factor of the comb, the price of an attempt, K_b, Lambda_emb, values in a response


def whole(r):
    return dict(figures(r), less=honest_failure(r, round(0.95 * r.slack))[1])


embedding = lambda r: sum(r.sizes) * (r.key.counts()[3] + 2 * r.m) * 2.001 * gk.theta(4)


def attempt(r, d):
    """The divergence of the draw of n_0, from that of one value at each variance, and the price of the samplers of an attempt."""
    (v1, v2, v0), (c1, c2), env = r.variances, r.sizes, centred.S[3]
    env["n0"][r] = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
    return env["n0"][r], env["asked_price"]([r])


def loss_of(rows):
    """Lambda_s, Lambda_z and the loss in bits at 2^-192, with each constant at its worst row."""
    z, h, tau, each, _, embed, first = map(max, zip(*rows))
    asked = h * QA * max(each, 2.0 ** -80.8) + comb(h, 2) * QA * first * 2.0 ** -105.1 + 2.0 ** -71.5
    lz = h * QA / min(x.k for x in rows) * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + TRIAL)
    return asked, lz, (z + 2.0 ** -13 * tau * h + asked + lz + 2.0 ** -14 + embed) / LN2 + 2 * 192 / ORDER + 192 / 2 ** 14 + log2(1.0003)


def numerators(r, bar=2 ** 21):
    """The largest numerator in step 1 of KeyCheck (specs/glaze-centred.md, section 3) on entries under the bar. No coefficient of a sum passes the sum of
    squares, and the denominators of the three variances are T', 12 T' and 12 T'."""
    return max(256 * count * (bar - 1) ** 2 * 2 ** 64 * den for count, den in ((r.fmt.l, r.signers), (1, 12 * r.signers), (r.fmt.k - 1, 12 * r.signers)))


@functools.cache
def reach(v):
    """The largest size that Rime's sampler returns at the variance v: the last size of its table on the top level, and all fair bits alike."""
    levels = centred.rime.ladder(v, 1)
    return (max(y for y, n in enumerate(centred.rime.weights(v, 1)) if n) << len(levels)) + sum(c << l for l, c in enumerate(levels)) // 2


def large(k, size, rho, most):
    """The largest sum of the terms of sets of over g_0 parties in one rest, in steps of the grid times weights in units of 1 / (D kappa-bar), copy by copy."""
    unit = math.lcm(*range(1, k.m + 1)) * math.lcm(*k.kappa.values())
    terms = [(len(z), w * unit) for (z, _), w in k.rest(0, range(size), k.weights(size)).items() if len(z) > k.g0]
    assert all(w.denominator == 1 for _, w in terms)
    return max(int(sum(abs(w) * most(k.steps(z, a / 1000)) for z, w in terms)) for a in rho)


def widening(r, members, noise=NOISE):
    """The variance of the key less the rests of a set, by part and copy by copy, and the share by which c times this vector widens the sum of the nonces
    on the first part, on the centred polynomial and on the others."""
    k = r.key
    left = {((i,), (i,)): Fraction(1, k.m) for i in range(r.n)}
    for i in members:
        for copy, w in k.rest(i, members, k.weights(r.signers)).items():
            left[copy] = left.get(copy, 0) - w
    a, b = (float(sum(w * w * k.steps(len(z), x / 1000) for (z, _), w in left.items())) / 4 ** GRID + r.n * (noise + 1 / 12) + r.signers / (12 * r.scale ** 2) for x in r.rho)
    v1, v2, v0 = (r.signers * float(v + 256) for v in r.variances)
    return (a, b), [sqrt(1 + r.fmt.tau * x / v) - 1 for x, v in ((a, v1), (b, v0), (b, v2))]


if __name__ == "__main__":
    widths, wanted = sorted({v for r in ROWS for v in r.variances}), sorted({v for r in ROWS for p in steps(r) for v in p})
    with Pool(4) as workers:
        jobs = workers.map_async(whole, ROWS, 1)
        d = dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
        bits = dict(zip(wanted, workers.map(gk.divergence, wanted, 1)))
        jobs = jobs.get()
    env, out, spent, goals = centred.S[3], [[] for _ in range(4)], {}, {}
    for r, x in zip(ROWS, jobs):
        (m0, s, b), (v1, v2, v0), (c1, c2), h, k = r.derived, r.variances, r.sizes, r.honest[-1], r.key
        s1, s2, s0, omega, goal = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 0.005 if r.signers > r.t else 0.015
        # the key
        w, counts, unit = k.weights(r.signers), [r.m] + [comb(r.m, z) * k.omega[z] for z in k.alpha], 2 ** BITS * r.scale * math.lcm(*k.kappa.values())
        budget, narrow = [float(k.budget(a / 1000)) for a in r.rho], float(k.budget()) / 0.98
        draws = sum(c * (c1 * 2.0 ** bits[p] + c2 * 2.0 ** bits[q] + 2.0 ** -118.1) for c, p, q in zip(counts, *steps(r)))
        top = max(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a / 1000)) for p, c, _ in k.terms(r.signers)[1]) for a in r.rho)
        embed = embedding(r)
        true = [sum(c * w[p] ** 2 * k.steps(p[0], a / 1000) for p, c, _ in k.terms(r.signers)[1]) / 4 ** GRID / Fraction(a, 1000) ** 2 for a in r.rho]
        thin, wide = max(n / 2 * (0.5 + log(0.5)) for n in r.sizes) / LN2, [sqrt(r.n * (float(k.alpha[1]) * (a / 1000) ** 2 / r.m ** 2 + NOISE + 1 / 12)) for a in r.rho]
        ts, terms = k.terms(r.signers)
        exact = all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts)) and any(t * sum((w[p] + (p == (2, 2)) * Fraction(1, 2 ** BITS)) * col[a] for p, _, col in terms) != 1 for a, t in enumerate(ts))
        out[0].append((exact and max(budget) <= 1 < narrow and all((y * unit).denominator == 1 for y in w.values()) and r.scale <= 2520 and draws <= 2.0 ** -71.5 and top < 2 ** 63
                       and min(map(min, steps(r))) > 4 and embed < 2.0 ** -89 and max(true) < 1.0002 * r.rest and thin < -170 and r.floor <= 1000 * min(true),
                       "%d %s | %.5f; %.5f; %.3f | %d; %d | %.4f; %.4f; %d | %d; %d | %d | %.1f; %.1f; %.1f | %.1f; %.1f"
                       % (r.no, r.name, *budget, narrow, *(min(y[1:]) for y in steps(r)), *true, r.floor, r.scale, unit // 2 ** BITS // r.scale, sum(counts[1:]), log2(draws), log2(top), log2(embed), *wide)))
        # level, key check and slack
        less = x["less"]
        out[1].append((x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= goal + 3 * x["key"][1]
                       and x["tighter"] > 2 * goal and x["failure"][1] <= -165 < less and b <= 45200 and r.slack < 2 ** 32 and r.signers <= 2 * r.t - 1,
                       "%d | %d; %d; %d; %d | %.5f | %.4f; %.4f, %.4f, %.4f; %.4f, %.4f | %.2f, %.3g | %.4f +- %.4f; %.2g | %.2f, %.2f; %.1f"
                       % (r.no, m0, b, r.n1, round(constant(r.big_b, r.wide) / UNIT), row_margin(r), x["z"], *x["parts"], *x["again"], x["lower"], x["short"], *x["key"], x["tighter"], *x["failure"][:2], less)))
        # ripple and tails
        tau, score = 3 if r.comb == 128 else 8, (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
        out[2].append((x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30
                       and max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= tau and score < 0.11 and 2 * x["theta"] <= r.big_b / 5 and r.omega2 < 0.096,
                       "%d | %.5f | %.2f; %.0f | %.0f; %.0f | %.5f; %.0f | %.2f; %.2f | %.3f | %.1f | %.4f"
                       % (r.no, math.floor(1e5 * r.omega2) / 1e5, *x["ripple"], x["wrap"], x["deep"], x["theta"], x["rounding"], x["shift"], -x["third"], x["density"], x["curve"], score)))
        # samplers, key check, loss, pool and bar
        (n0, each), env["info"][r] = attempt(r, d), (s1, s2, omega, r.big_b)
        dg, e1, e2, _, _ = env["errors"](r)
        spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot
        spent[r.no], goals[r.no] = Spent(x["z"], h, tau, each, r.k, embed, c1), goal
        asked, lz, loss = loss_of([spent[r.no]])
        lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
        word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
        short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        entry, (c, p) = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
        rate = hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
        out[3].append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.1
                       and asked <= 0.021 and word < 124 and entry < 21 and lack < -23 and loss < 0.5 and c <= CAPS[0] and p <= CAPS[1] and r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)),
                       "%d | %.0f; %.0f; %.0f | %.2f; %.2f; %.2f; %.2f | %.2f; %.1f; %.1f; %.1f | %.4f; %.4f | %.3f | %d; %d, %d | %d; %.0f"
                       % (r.no, s1, s2, s0, log2(e1), log2(e2), log2(n0), log2(each), log2(s / 2 ** 64 * sqrt(1 + r.wide)), word, entry, lack, asked, lz, loss, r.blocks, c, p, r.bar, 1024 * rate)))
    heads = ("1. The key; each line also tests that (1) holds exactly at its size, and fails with one weight moved by 2^-24. row | budget with each variance less four squared steps, by part; control, variances less 2% | least variance of a copy in squared steps, by part | variance of a rest over rho^2, by part; the figure for the floor, in thousandths"
             " | D; common denominator over 2^24 D | inner copies | log2: draws of the key; a weighted sum; Lambda_emb | deviation of the key, by part",
             "2. row | m_0; b; N_1; C_t in units | margin | Q_a (Z - 1): sum; its parts; on another line, more nodes | controls: level less 0.05, chain less 2 | a key fails; at 0.99 B"
             " | log2 honest failure: slack, all; control, slack less 5%",
             "3. row | omega^2, down | log2 eps[2]; event B | log2 tails; terms K < -40 | theta; log2 rounding past it | log2 ratio for f_1 and f_2; for f_3 | density | log2 curvature sum"
             " | m_0 r n_1 + m_1 r^2 over P",
             "4. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; n_0; price of an attempt | log2 S sqrt(1 + t); largest word of the key check; largest entry of a rest; what kappa may lack"
             " | Lambda_s; Lambda_z | loss, bits | blocks; ciphertexts, pairs | bar; mean passes of 1,024")
    for head, lines in zip(heads, out):
        print(head)
        for y in lines:
            check(*y)
    print("5. The first width, the shares, lists and controls")
    lay = centred.L
    mass = lay["largest_mass"](0.49) * (1 + 2.0 ** -90)
    check(lay["seen_mass"](0.49) <= mass <= 0.571 and lay["two_cases"](7, 8, mass)[2] <= -511 < lay["two_cases"](7, 8, 0.6)[2],
          "Lemma F: at a deviation of 0.7 the largest mass is %.4f, log2 of the two cases %.0f and %.0f, a guess of t_1 2^%.0f; control, a mass of 0.6 gives 2^%.0f"
          % (mass, *lay["two_cases"](7, 8, mass), lay["two_cases"](7, 8, 0.6)[2]))
    root = lambda w: np.logaddexp2(*lay["two_cases"](7, 8, lay["seen_mass"](w * w))[:2]) / 2
    check(root(0.666) + 1 <= -511 < root(0.665), "the count of Lemma H2 on the true largest mass, log2 of the root of the sum: %.1f at a first width of 0.665, which misses -511;"
          " control, %.1f at 0.666, which meets it with a bit left for Hoelder's step" % (root(0.665), root(0.666)))
    prime = 2 ** 20 - 3
    check(all(math.gcd(prime, r.scale) == 1 and r.n < prime for r in ROWS), "the scales and all differences of points are units modulo 1,048,573; a value below it from 20 bits is drawn again with chance 2^%.1f" % log2(3 / 2 ** 20))
    by, fails = {r.no: r for r in ROWS}, {r.no: x["key"][0] for r, x in zip(ROWS, jobs)}
    named = lambda nos: " with ".join(map(str, nos))
    check(all(len({(by[n].t, by[n].n, by[n].h, by[n].rho) for n in nos}) == 1 and sum(fails[n] - goals[n] for n in nos) < 0.002 for nos in LISTS),
          "lists of one class, and the chance that their key fails: " + ", ".join("%s %.3f" % (named(nos), sum(fails[n] for n in nos)) for nos in LISTS))
    held = [r for r in ROWS if r.d0]
    less, one = [row_ripple(r, d0=r.d0 - 8)[0] for r in held], [row_ripple(r, h=1)[0] for r in ROWS if r.signers > r.t]
    check(min(less + one) > -40.5, "controls: eps[2] at a D_0 less 0.0008 is %s, and with one factor where all sign %s" % tuple(", ".join("2^%.1f" % y for y in z) for z in (less, one)))
    r, draw = by[SMALL], np.random.default_rng(3)
    r = r._replace(b5=round(0.97 * r.b5))
    plain = lambda more: r.rests * np.mean([(needs(sum(w * draw.standard_gamma(a, (50000, 128)) for a, w in gamma_weights(r, more)), r) > r.big_b ** 2).mean() for _ in range(8)])
    x, y, z = plain(1.0), plain(1.02), key_fails(r)(r.big_b)[0]
    check(abs(x / z - 1) < 0.15 < abs(y / z - 1), "controls: at 0.97 B on row %d plain sampling of 400,000 rests gives %.2f for the union bound and the program %.2f; at 2%% more variance %.2f" % (SMALL, x, z, y))
    old = [(KEYS[17, 25, h].variance(17), float(KEYS[17, 25, h].budget(0.663))) for h in (3, 4, 5)]
    check(all(abs(a - b) < 6e-4 and abs(c - e) < 6e-5 for (a, c), b, e in zip(old, (3.598, 3.035, 2.736), (0.99935, 0.99934, 0.99930))), "controls: the keys return the printed 3.598, 3.035, 2.736 and 0.99935, 0.99934, 0.99930")
    check(min(KEYS[7, 10, h].budget(0.45) for h in (2, 3)) > 1, "control: at 7 of 10 the printed variances give the budgets %.5f and %.5f at the width 0.45" % tuple(KEYS[7, 10, h].budget(0.45) for h in (2, 3)))
    print("6. list | the rows that give Z, the price of an attempt and K_b | Q_a (Z - 1); Lambda_s; Lambda_z | loss, bits | control, the level of the first of these rows less 0.002")
    for nos in LISTS:
        top = [max(nos, key=f) for f in (lambda n: spent[n].z, lambda n: spent[n].each, lambda n: -spent[n].k)]
        r, x = by[top[0]], loss_of([spent[n] for n in nos])
        lower = spent[r.no]._replace(z=row_budget(r).total(r.level / 1000 - 0.002, r.chain, r.honest))
        y = loss_of([lower if n == r.no else spent[n] for n in nos])[2]
        check(max(loss_of([spent[n]])[2] for n in nos) <= x[2] < 0.49 < y, "%s | %d; %d; %d | %.4f; %.4f; %.4f | %.3f | %.3f" % (named(nos), *top, spent[r.no].z, *x, y))
    print("7. row | log2 of the numerators in step 1 of the key check | log2 of the part of a rest from sets of over g_0 parties, less the factor 2^24 | B + t rho at the largest radius"
          " | deviation of the key less the rests, by part | widening of the summed nonces in %: first part; centred polynomial; others")
    for r in ROWS:
        part, slope = large(r.key, r.signers, r.rho, reach), r.big_b + r.wide * HIGH[-1]
        (x, more), other = widening(r, range(r.signers)), widening(r, sorted(range(r.n), key=lambda i: 7 * i % r.n)[:r.signers])[0]
        check(log2(numerators(r)) < 125.1 and part < 2 ** 27 and slope < 0.1 and max(more) < 1e-4 and x == other,
              "%d | %.2f | %s | %.4f | %.1f; %.1f | %.5f; %.5f; %.5f" % (r.no, log2(numerators(r)), "%.2f" % log2(part) if part else "none", slope, *map(sqrt, x), *(100 * y for y in more)))
    most = max(map(numerators, joined.ROWS + joined.NARROWER))
    check(log2(most) < 125.1, "on the rows of proofs/glaze-joined.md the numerators reach 2^%.2f, on rows %s" % (log2(most), " and ".join(str(r.no) for r in joined.ROWS + joined.NARROWER if numerators(r) == most)))
    r, far = max(ROWS, key=lambda r: r.signers), next(r for r in joined.ROWS if r.no == 213)
    x = (log2(numerators(r, 2 ** 22)), log2(large(key_of(17, 25, 4), 17, NARROW, gk.most)), far.big_b + far.wide * HIGH[-1], max(widening(r, range(r.signers), NOISE * r.m ** 2)[1]))
    check(x[0] > 127 and x[1] > 27 and 0.1 < x[2] < 0.18 and x[3] > 1e-4, "controls: entries under 2^22 give numerators of 2^%.2f, past a signed word of 128 bits; the rounder bound on a draw in part 1,"
          " 262 times a power of two, gives 2^%.2f for large sets on fours at (1.0, 0.663); row 213 of the joined form has the slope %.3f; noises that are not divided by m widen by %.3f%%" % (*x[:3], 100 * x[3]))
    print("8. A whole deal by samplers on uniform words. row | log2: coefficients drawn; divergence of all draws, under the 2^-50 that Lemma H2 asks in Lean")
    for r in ROWS:
        counts = [r.n] + [comb(r.n, z) * r.key.omega[z] for z in r.key.alpha]
        draws = sum(c * (r.sizes[0] * 2.0 ** bits[p] + r.sizes[1] * 2.0 ** bits[q] + 2.0 ** -118.1) for c, p, q in zip(counts, *steps(r)))
        check(draws <= 2.0 ** -59.3, "%d | %.1f; %.2f" % (r.no, log2(sum(counts) * sum(r.sizes)), log2(draws)))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
