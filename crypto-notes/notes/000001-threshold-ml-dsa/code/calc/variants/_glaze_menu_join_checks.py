"""The conditions on a row with any of the levers of proofs/glaze-menu.md. conditions(r, cells) gives the figures and the names of the conditions that fail."""
from _glaze_menu_join import *
import _glaze_menu_checks as checks
import glaze_menu_constants as finer
from glaze_joined_rows import centred, density, honest_failure

checks.Level, checks.rippled, checks.ripple_cost, checks.counts = sized.Level, sized.rippled, sized.ripple_cost, constants.counts
checks.honest_failure = lambda r: (None, finer.fails(r))
PLAIN, EVENT = checks.TRIAL, -144


def conditions(r, cells=()):
    hosted, fine_, k = isinstance(r, host.Hosted), r.con.a > 12, r.fmt.k
    checks.TRIAL = finer.TEST if fine_ else PLAIN
    x = gridded.conditions(r, cells) if cells else checks.conditions(r)
    leaves, share, hs, b = (r.leaves, r.share) if hosted else (1, 1), None, list(r.honest), sized.Level(r)
    leaves, share = leaves
    _, offsets, moves, _ = r.opt.rule if r.opt.rule[0] == "wide" else (0, 14, 10, 0)
    (v1, v2, v0), (c1, c2), om = r.variances, r.sizes, float(r.omega2)
    draws = 32 if r.opt.mu <= MOST else 37
    heavy = log2((r.opt.mu * math.e / draws) ** draws + 4 * r.most * 2.0 ** -240 + draws * 2.0 ** -279)
    tails = [b.tails(r.level / 1000, r.chain, h) for h in range(max(hs[0] - hosted, 1), min(hs[-1], b.s) + 1)]
    wrap, deep = (max(t[i] for t in tails) for i in (0, 1))
    rounding = r.t - 1 - (r.big_b * sqrt(r.t - 1) / 40) ** 2 / (2 * (r.t - 1) * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2
    guess = log2(hs[-1] * leaves) + moves - 383
    fresh = 2 * log2(leaves) + offsets + moves * log2(512 * k + 1) + 256 * sum(log2(1 / 16 + 1 / n) for n in (cells[:-1] or [2048] * (k - 1)))
    terms = log2(2.0 ** x["terms"] + r.units * (leaves - 1) * 2.0 ** x["fail"] + fine_ * r.most * (r.t - 1) * 2.0 ** EVENT)
    lattice, room = sqrt(v1 / v2) * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi), sqrt(2 * math.pi) / sqrt(16.0 ** -2 + 1 / (om * v2))
    y = dict(dual=constants.dual(r.fmt, r.variances, om), heavy=heavy, wrap=wrap, deep=deep, guess=guess, fresh=fresh, terms=terms, rounds=(26 if hosted else 13) + moves, dense=density(r.big_b, r.wide, r.comb) * r.comb / len(COMBS[r.comb]))
    y["queries"] = y["rounds"] + moves + 1 + log2(leaves) + log2(r.most)
    y["plateau"] = y["queries"] + 18 - 203.8
    tests = dict(loop=not hosted or 2.0 ** (26 - 16.74) / r.big / LN2 >= 221, counts=min(cells or [340]) >= 340, smooth=y["dual"] <= (constants.GOOD if k == 6 else -404) if r.con.shape else om * v1 >= 32 * r.fmt.smooth ** 2 - 1e-3, reserve=om * 2 * share <= 1 and om < 0.096 and om * v2 >= 1200 ** 2, shape=v2 <= v0 <= v1 <= 6.2 ** 2 * v2 and lattice < room and v1 < 51430 ** 2,
                 heavy=heavy <= -165.5, dense=y["dense"] <= {128: 2.8, 64: 7.5, 60: 18}[r.comb], plans=r.chain in eng.wired.SUMS and bool(eng.programs(r.chain, r.comb, eng.ALL)), guess=guess <= -195,
                 tails=wrap <= -191 and deep <= -240 and rounding <= -200, fresh=fresh <= (-4860 if k == 6 else -6900), terms=terms <= -89.8, failure=x["fail"] + log2(r.units * leaves) <= -89.9,
                 controls=min(x["lower"], x["short"]) > r.opt.mu and x["tighter"] > 2 * r.opt.fail)
    if hosted:
        own = [v / Fraction(share) for v in r.variances]
        n0, values = sum(c * checks.divergence(v) for c, v in zip((c1, c2 - 256, 256), own)), 133 + leaves * (257 + host.LIMBS) + 20 * (r.t - 1)
        y.update(big=r.big, nu=r.nu, zeta=r.zeta, tried=r.tried, keep=r.keep, iota=log2(r.units / r.k * values * (20 * (r.t - 1) + 1)) - 99.7, mark=-64.7 + log2(20 * values * (r.t - 1)))
        each = max(2.0 ** x["each"], n0)
        if cells:
            dev, d = np.sqrt(np.array([float(own[1])] * (k - 1) + [float(own[2])]) + 256), np.array([Q // n for n in cells])
            y["level_host"] = 256 * float(gridded.grid.cap((dev / d) ** 2).sum())
            cut = log2(256 * (2 * d / dev * stats.norm.pdf(12) + 2 * stats.norm.sf(12)).sum())
            tests["ranges"] = 14.1 < log2(own[0]) / 2 < 15.5 and 6000 < dev.min() and log2(dev.max()) < 14.4 and int((12 * dev / d).max()) + 2 <= 19 and cut <= -92
            each = 2.0 ** x["attempt"] + 1.001 * gridded.TRIES / x["rate"] * c1 * checks.divergence(own[0])
        y["loss"] = x["loss"] + r.units * leaves * each / LN2
        tests.update(host=host.host_cost(r.nu, r.zeta, r.big) <= r.room < host.host_cost(r.nu, r.zeta, r.big - 0.1) and r.nu <= 0.3 and r.zeta < 0.2 and log(r.big) <= 2.1 and leaves <= 28 and r.big * exp(-host.BAND) > 1 and host.clipped(r.nu, r.zeta, r.big * exp(-host.BAND)) <= 2.0 ** -15 and values < 2 ** 13 and y["iota"] < -33 and y["mark"] < -41,
                     tries=y.get("level_host", 0) + log(9 / 8) <= log(gridded.TRIES))
    tests["loss"] = y.get("loss", x["loss"]) < (0.5 if r.opt.mu <= MOST else 0.83)
    tests["trials"] = "samples" not in x["fails"] or fine_ and x["marks"] < -40.8 and r.n1 + 2 ** 15 <= 1200000 and r.units / r.k * 4 / finer.TEST["kept"] * (2.0 ** finer.TEST["clip"] / (2 - finer.TEST["kept"]) + 2.0 ** -87.1) < 2.0 ** -33
    dropped = {"samples", "heavy", "widths", "density", "served", "tails", "terms", "failure"}
    return dict(x, **y, fails=[a for a in x["fails"] if a not in dropped] + [a for a, c in tests.items() if not c])
