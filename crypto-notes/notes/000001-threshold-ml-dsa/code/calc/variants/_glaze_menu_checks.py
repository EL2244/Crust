"""The conditions that SZ (section 3), the file on sized samples (Table 2) and Theorem H read on a row or a class of a menu. conditions(r) gives the figures and the names of the conditions that fail."""
import group_keys_key as gk
import lasting_samples_relation as rel
from _glaze_menu import *
from _glaze_menu import Level
from _group_keys import BITS, GRID
from _group_keys import W as NOISE
from _lasting_samples_relation import counts
from glaze_joined_rows import centred, curvature, density, honest_failure, shifted, third_part

late, TOP = lasting.late, 45200
TRIAL = rel.test(rel.ROWS_G, rel.S_G, rel.G_G, rel.BIG, rel.DMAX, rel.REACH, rel.RX, 0.7 * sqrt(P), 391)
COINS = 1 - 2 * ((2 ** 15 - 2) * 2 ** 20 / (TOP * NORM)) ** 2 / 256 / LN2
divergence, bits = functools.cache(lambda v: centred.divergence((v, 0))), functools.cache(gk.divergence)
rise = lambda x, digits=1: math.ceil(x * 10 ** digits) / 10 ** digits


def key_figures(fmt, rho, h, tune, sizes=range(17, 26)):
    """A class at 17 of 25: budgets, least squared steps, log2 of draws, of the largest weighted sum and of Lambda_emb, the rest by size, and what fails."""
    k, c1, c2, m = stored(h, tune), 256 * fmt.l, 256 * fmt.k, 9
    unit, rs = 2 ** BITS * 2520 * math.lcm(*k.kappa.values()), [w / 1000 for w in rho]
    counts_ = [m] + [comb(m, z) * k.omega[z] for z in k.alpha]
    steps = [[m * m * NOISE * 4 ** GRID] + [k.steps(z, w) for z in k.alpha] for w in rs]
    draws = sum(c * (c1 * 2.0 ** bits(p) + c2 * 2.0 ** bits(q) + 2.0 ** -118.1) for c, p, q in zip(counts_, *steps))
    top, exact, whole, true = 0, True, True, {}
    for s in sizes:
        w, (ts, terms) = k.weights(s), k.terms(s)
        top = max(top, *(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a)) for p, c, _ in terms) for a in rs))
        exact = exact and all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts))
        whole = whole and all((y * unit).denominator == 1 for y in w.values())
        true[s] = [float(sum(c * w[p] ** 2 * k.steps(p[0], a) for p, c, _ in terms) / 4 ** GRID / Fraction(str(a)) ** 2) for a in rs]
    x = dict(budget=[float(k.budget(a)) for a in rs], least=min(min(y[1:]) for y in steps), draws=log2(draws), top=log2(top), embed=log2((c1 + c2) * (sum(counts_[1:]) + 2 * m) * 2.001 * gk.theta(4)),
             rest={s: k.variance(s) for s in sizes}, counts=k.counts(), copies={s: sum(y[1] for y in k.terms(s)[1]) for s in sizes}, spread=[sqrt(25 * (float(k.alpha[1]) * a * a / m ** 2 + NOISE + 1 / 12)) for a in rs])
    tests = dict(exact=exact, whole=whole, budget=max(x["budget"]) <= 1, steps=x["least"] > 1800, draws=x["draws"] <= -71.5, sums=x["top"] < 63, embed=x["embed"] < -89,
                 rests=all(max(true[s]) < 1.0002 * x["rest"][s] and int(1000 * x["rest"][s]) <= 1000 * min(true[s]) for s in sizes), fewer=max(x["copies"].values()) == x["copies"][17])
    return dict(x, fails=[a for a, b in tests.items() if not b])


def conditions(r, nodes=True):
    b, hs, level, env = Level(r), list(r.honest), r.level / 1000, centred.S[3]
    (m0, s, big), (v1, v2, v0), (c1, c2), tails = r.derived, r.variances, r.sizes, [b.tails(level, r.chain, h) for h in r.honest]
    s1, s2, s0, omega, theta = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), r.big_b * sqrt(r.t - 1) / 40
    z, fails, ripple_ = b.total(level, r.chain, hs), key_fails(r, seed=2), rippled(r)
    again = Level(r, nodes=80).total(level, r.chain, hs) if nodes else z
    fail = log2(2.0 ** (honest_failure(r)[1] + 200) + 2.0 ** (COINS + 200)) - 200
    wrap, deep = max(x[0] for x in tails), max(x[1] for x in tails)
    rounding = r.t - 1 - theta ** 2 / (2 * (r.t - 1) * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2
    cost, heavy = ripple_cost(r, ripple_), log2((r.opt.mu * math.e / 32) ** 32 + 4 * r.most * 2.0 ** -240 + 32 * 2.0 ** -279)
    terms = log2(r.units * 2.0 ** fail + r.most * (2.0 ** -190 + 2.0 ** -169.9 * r.signers + 2 / P ** 4 + 2.0 ** ripple_[1] + 2.0 ** -221) + 2.0 ** -165)
    n0 = c1 * divergence(v1) + (c2 - 256) * divergence(v2) + 256 * divergence(v0) + 2 * 2.0 ** -118.1
    env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
    dg, e1, e2, _, _ = env["errors"](r)
    spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
    e1, e2, each = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot, env["asked_price"]([r])
    calls, values = r.units / r.k, sum(counts(r)[:3])
    asked = r.units * (max(each, 2.0 ** -80.8) + (r.honest[-1] - 1) / 2 * c1 * 2.0 ** -105.1) + 2.0 ** -71.5
    trials = max(2 ** 11, calls) * 2 * rel.BIG / TRIAL["kept"] * (2.0 ** TRIAL["clip"] / (rel.BIG - TRIAL["kept"]) + 2.0 ** -87.3)
    iota = calls * 2.0 ** -99.7 * ((20 * (r.t - 1) + 1) * values + 21 * 20 * (r.t - 1))
    loss = (z + cost + asked + trials + 2.0 ** -14 + 2.0 ** -89) / LN2 + 2 * 192 / ORDER + log2(1.0003)
    lattice, flat = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi), 1 / r.fmt.tau + sqrt(254) / r.fmt.spread
    scale, word = log2(s / 2 ** 64 * sqrt(1 + r.wide)), log2(big * sqrt(flat / (1 - omega ** 2))) + 108
    lack = log2(2.0 ** scale * 2 ** 9 * ((765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * flat) / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
    x = dict(z=z, lower=b.total(level - 0.05, r.chain, hs), short=b.total(level, r.chain - 2, hs), key=fails(r.big_b), tighter=fails(0.99 * r.big_b)[0], fail=fail, ripple=ripple_, cost=cost, wrap=wrap, deep=deep,
             shift=shifted(r.big_b, r.wide, 2 * theta), third=-third_part(r), terms=terms, e1=log2(e1), e2=log2(e2), each=log2(each), loss=loss, values=values, slope=r.big_b + HIGH[-1] * r.wide,
             entry=log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau)), marks=max(-64 + log2(20 * a * c) for a, c in ((747, r.signers * (r.signers - 1)), (values + 20, r.signers * (r.t - 1)))))
    score = (m0 * rel.HI[-1] * (rel.NA + 2 ** 15) + r.m1 * rel.HI[-1] ** 2 + r.slack) / P
    rate = r.rate[0] * r.rate[2][0]
    tests = dict(level=z <= r.opt.mu and abs(again / z - 1) < 1e-3, key=x["key"][0] <= r.opt.fail + 3 * x["key"][1], failure=fail + log2(r.units) <= -89.9, scale=big <= TOP and r.slack < 2 ** 32 and 4 <= m0 < 2 ** 7 and r.m1 < 2 ** 11,
                 size=r.t <= r.signers <= min(r.n, 2 * r.t - 1), ripple=-90 <= ripple_[0] <= -CUT_B - log2(200) and cost <= RIPPLE, heavy=heavy <= -165.5,
                 tails=2.0 ** wrap + 2.0 ** rounding + r.honest[-1] * 2.0 ** -371 <= 2.0 ** -190 and deep <= -240 and rounding <= -200, curve=curvature(r.big_b, r.wide, r.comb) < -20,
                 loops=max(x["shift"], x["third"]) <= 12.4, density=density(r.big_b, r.wide, r.comb) <= (2.8 if r.comb == 128 else 7.5), terms=terms <= -89.8, omega=r.omega2 < 0.096,
                 widths=s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and s1 < 51430, samplers=e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -80.5 and each <= 2.0 ** -80,
                 check=scale < 20.9 and word < 123 and x["entry"] < 21 and lack < -23, slope=x["slope"] < 0.18, samples=r.n1 + 2 ** 15 <= rel.NA and score < 0.13 and iota < 2.0 ** -35 and trials < 2.0 ** -38 and x["marks"] < -40.8,
                 served=late.served(r.chain, r.comb, True) and late.served(r.chain, r.comb, False), bar=r.bar <= 1024 * rate - 3 * sqrt(1024 * rate * (1 - rate)))
    return dict(x, fails=[a for a, c in tests.items() if not c])
