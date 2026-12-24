#!/usr/bin/env python3
"""Twins of the rows of the joined menus, on which an honest witness holds for each challenge that a coordinator may send, and the counts of proofs on ready pools (proofs/glaze-menu-rounds.md).
Run: python3 menu_rounds_rows.py [--fit]   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about fifteen minutes on two cores)

A twin keeps all columns of its base but slack, level, chain, block and the kind of relation. The script checks all conditions of proofs/glaze-menu.md on it, with a miss summed over all challenges.
Controls: the printed slack, a slack less 5%, a level less 0.05, a shorter chain and a smaller B fail, and so do eight limbs for n_b on two rows and the finer relation on all.
"""
from multiprocessing import Pool

import mpmath as mp

from _glaze_menu_join_checks import checks, conditions, finer
from _lasting_samples_relation import NA, ranges
from _menu_rounds import *
from _menu_rounds_new import SHORT
from sized_samples_rows import hit

NB, NB_TOP, FAR, TOP = 36000, 2155, 12.6, 45200
rise = checks.rise
SHORTS = {n: ROWS[n]._replace(no=n + 5000, con=ROWS[n].con._replace(w=w / 10), level=y, chain=z) for n, (w, y, z) in SHORT.items()}
printed = lambda r: r.no % 1000 + {0: 0, 1: 100, 5: 200}[r.no // 1000]
space = lambda r: log2(comb(256, r.fmt.tau)) + r.fmt.tau
whole = lambda x: log2(sum(2.0 ** (y + 200) for y in x)) - 200
sphere = lambda u: float(mp.log(mp.betainc(128, mp.mpf(1) / 2, 0, 1 - mp.mpf(u) ** 2, regularized=True), 2))
TESTS = {"plain": checks.TRIAL, "wide": checks.TRIAL, "finer": finer.TEST, "wide finer": finer.plays.test(70, 32, 14, 2, 6, 1.1, 10436, 0.7 * sqrt(P), 391)}
trial = lambda r: (lambda t: 4 / t["kept"] * (2.0 ** t["clip"] / (2 - t["kept"]) + 2.0 ** -87.1))(TESTS[kind(r)])
draws = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7


def miss(r, slack=None, nb=None):
    """log2 of the parts of a miss: the slack, n_b and the coins under n_1 by a union over all challenges, the coordinate of the direction, and the norm."""
    b, (a, rot, norm) = r.derived[2], (13, 15, 8197) if r.con.a > 12 else (12, 13, NORM)
    nb, cut, coin = nb or (2 ** 15 if a > 12 else NB), 2 ** (a + rot - 5), 2 ** (rot - 9)
    edge = (((cut * (NA - nb) + cut // 2) / (b * norm) - FAR - 2 ** (rot - 16.2)) / 2 ** rot * norm - sqrt(257) / 2) / 2 ** a
    return space(r) + constants.gap_fails(r, slack), space(r) + 1 - 2 * ((nb - 2) * cut / (b * norm * coin)) ** 2 / LN2, space(r) + 1 - 2 * FAR ** 2 / LN2, sphere(edge), -189.7


def fit(a):
    no, con = a
    r = ROWS[no]._replace(con=ROWS[no].con._replace(**con))
    r = sized.levelled(r._replace(slack=10 ** 6 * least(100, 4294, lambda x: miss(r, x * 10 ** 6)[0] <= -90.35 - log2(r.units))), r.opt.mu)
    ks = sorted({max(2, round(r.k * f)) for f in (0.35, 0.5, 0.6, 0.75, 1, 1.25)} | {r.k + 1})
    cost = lambda y: (lambda z: sum(sum(blend(z, m)["cost"]) / w for m, w in ((3.2, 2), (4.0, 1))))(sweep(y, True, FULL._replace(nodes=(2, 3)), links=(4, 8), step=0.2))
    best_ = min((r._replace(k=k) for k in ks if k >= r.k or k >= 3 and sized.padded(r._replace(k=k)).d0 <= r.d0), key=cost)
    return no, r.slack // 10 ** 6, r.level, r.chain, best_.k


def figures(r):
    """The conditions of the file on menus, with each attempt proved once, and on a twin with the miss over all challenges."""
    base, wide = ROWS[r.no % 1000], kind(r).startswith("wide")
    leaves = r.leaves if hosted(r) else 1
    checks.honest_failure = (lambda y: (None, whole(miss(y)))) if wide else (lambda y: (None, finer.fails(y)))
    x = conditions(r, CELLS[base.no])
    early, late_, _ = stages(r, min(8, r.k))
    nats = r.units * trial(r), r.units * (draws(r.t - 1, early + late_) + draws(1, 20 * (r.t - 1)))
    guest = draws(r.t - 1, 140 + leaves * 269 + 20 * (r.t - 1)) / r.k if hosted(r) else 0
    terms = log2(2.0 ** x["terms"] - wide * r.units * (leaves - 1) * 2.0 ** x["fail"])
    y = dict(x, event=(r.con.a > 12) * r.most * (r.t - 1) * 2.0 ** -144, trials=log2(nats[0]), proofs=log2(nats[1]), each_=max(nats[1] / r.units, guest), terms=terms, values=early + late_ + 20, loss=x["loss"] + (nats[0] + nats[1]) / LN2,
             mark=-64.7 + log2(20 * ((early + late_ + 20) * (r.signers - hosted(r)) + hosted(r) * (160 + leaves * 269)) * (r.t - 1)), host=log2(r.units * guest) if guest else -99)
    tests = dict(failure=x["fail"] + log2(r.units * (1 if wide else leaves)) <= -89.9, terms=terms <= -90.0, nats=max(nats) < 2.0 ** -27, mark=y["mark"] < -41, loss=y["loss"] < (0.5 if r.opt.mu <= MOST else 0.82))
    if wide:
        spec, same = ranges(r)["slack"], ("dev1", "dev2", "dev0", "b5", "m1", "comb", "d0", "bar", "opt", "derived", "omega2", "variances", "wide", "rest")
        y.update(parts=miss(r), less=(miss(r, base.slack)[0], miss(r, 0.95 * r.slack)[0]), eight=miss(r, nb=2 ** 15)[1], limbs=len(spec[0]), fine=miss(r._replace(con=r.con._replace(a=13, rot=15)), nb=20000)[1])
        tests.update(same=all(getattr(r, n) == getattr(base, n) for n in same), slack=hit(r.slack, spec) and hit(-r.slack, spec) and not hit(r.slack + 1, spec) and r.slack < 2 ** 32,
                     control=min(y["less"][kind(r) != "wide":]) + log2(r.units) > -89.9 and y["fine"] + log2(r.units) > -89.9, score=(r.derived[0] * checks.rel.HI[-1] * (NA + NB) + r.m1 * checks.rel.HI[-1] ** 2 + r.slack) / P < 0.13)
    return dict(y, fails=[a for a in x["fails"] if a not in ("failure", "terms", "loss") + ("trials",) * wide] + [a for a, c in tests.items() if not c])


if __name__ == "__main__":
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        if sys.argv[1:]:
            for y in workers.imap(fit, [(n, WIDE_FINE if "fine" in sys.argv[1] else WIDE_SA) for n in (list(map(int, sys.argv[2:])) or ROWS)]):
                print(y, flush=True)
            sys.exit()
        rows = list(TWINS.values()) + list(ROWS.values()) + list(SHORTS.values()) + [PRICED[n] for n in (2461, 2453, 3453, 3455, 3457)]
        found = dict(zip([r.no for r in rows], workers.map(figures, rows, 1)))
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    limbs = [4 ** i for i in range(8)] + [NB_TOP]
    sides = lambda nb: (81 * (582 * TOP * NORM + 2 ** 16 * (NA + 1)) / P, 81 * (850 * TOP * NORM + 2 ** 20 * nb + 2 ** 19 + 16 * 2 ** 15) / P)
    check(3 * sum(limbs) == 2 * NB and NB_TOP <= 4 ** 8 and max(sides(NB)) < 0.961 and sides(44000)[1] > 1 and abs(sides(2 ** 15)[1] - 0.9435) < 1e-3,
          "nine limbs reach [-36,000, 36,000]; the cuts on the event take %.3f P and %.3f P (eight limbs %.3f, printed under 0.95; control, a range of 44,000 gives %.3f)" % (*sides(NB), sides(2 ** 15)[1], sides(44000)[1]))
    fine_ = lambda dd, nb: dd * (454 * TOP * 8197 + 2 ** 23 * (nb + 2)) / P
    t = TESTS["wide finer"]
    check(fine_(49, 20000) < 1 < fine_(49, 20100) and fine_(36, 2 ** 15) < 0.97 and t["error"] < -196.4, "the finer relation: its second cut takes %.4f P and passes P at a range of 20,100; at d <= 6 eight plain limbs take %.3f P, and 70 rows err with 2^%.1f at a clip of 2^%.1f" % (fine_(49, 20000), fine_(36, 2 ** 15), t["error"], t["clip"]))
    print("1. wide twin of its base, signers | slack / 10^6; level; chain; block (base) | limbs | mu; loss, bits | log2 of a miss: slack, n_b, coins, coordinate, norm | over all attempts: terms; controls: the printed slack, 5% less, n_b on eight limbs, the finer range | log2: eps; tails; ratios | fails")
    for no, r in list(TWINS.items()) + [(y.no, y) for y in rows if y.no in PRICED]:
        x, b = found[r.no], ROWS[r.no % 1000]
        check(not x["fails"], "%s, %d | %d (%d); %.3f (%.3f); %d (%d); %d (%d) | %d | %.3f; %.3f | %s | %.2f; %s | %.1f; %.0f; %.1f | %s" % (NAMES[r.no] + ", priced only" if r.no in PRICED else "%d of %d" % (printed(r), b.no), r.signers, r.slack // 10 ** 6, b.slack // 10 ** 6, r.level / 1e3, b.level / 1e3, r.chain, b.chain, r.k, b.k,
              x["limbs"], rise(x["z"], 3), rise(x["loss"], 3), ", ".join("%.1f" % rise(y) for y in x["parts"]), rise(x["terms"], 2), ", ".join("%.0f" % (y + log2(r.units)) for y in (*x["less"], x["eight"], x["fine"])),
              rise(x["ripple"][0]), rise(x["wrap"], 0), rise(max(x["shift"], x["third"])), x["fails"] or "none"))
    check([n for n, r in TWINS.items() if found[r.no]["eight"] + log2(r.units) > -91] == [484, 487], "eight limbs for n_b miss the union on rows 484 and 487 only")
    print("2. each attempt proved once, row | values in a call | log2 nats at 2^44: trials; samples of proofs | log2 of a false mark in a call | terms | loss")
    for r in rows:
        if r.no not in PRICED:
            x = found[r.no]
            check(not x["fails"], "%d | %d | %.1f; %.1f | %.1f | %.2f | %.3f" % (printed(r), x["values"], rise(x["trials"]), rise(x["proofs"]), rise(x["mark"]), rise(x["terms"], 2), rise(x["loss"], 3)))
    listed = [r for r in rows if r.no not in PRICED]
    rest = 2.0 ** 64 * (draws(31, 69 + 12 + 128) + draws(1, 31 * 5)) + 2 ** 10 * 32 * (2 ** -24.3 + draws(31, 8207))
    iota, session = 2.0 ** 72 * max(found[r.no]["each_"] for r in listed) + rest, -64.7 + log2(20 * (113 * 25 * 24 + 133 * 25 * 16))
    check(iota < 0.005 and session < -41, "3. at 2^72 attempts in all: trials %.4f nat at most, iota %.4f; log2 of a false mark in a session of a ready pool %.1f; log2 nats for the samples of a host at 2^44 %.1f" % (2.0 ** 72 * max(trial(r) for r in listed), iota, rise(session), rise(max(found[r.no]["host"] for r in listed))))
    for name, nos in JOINED.items():
        xs = [found[n] for n in nos] + [found[n + 1000] for n in nos] + [found[n + 5000] for n in nos if n in SHORTS]
        worst = max(x["loss"] - (x["z"] + x["cost"]) / LN2 for x in xs) + (max(x["z"] for x in xs) + max(x["cost"] for x in xs)) / LN2
        terms = log2(max(2.0 ** x["terms"] - x["event"] for x in xs) + max(x["event"] for x in xs))
        check(worst < (0.82 if name == "L" else 0.5) and terms <= -90, "4. menu %s with its twins, each constant at the worst row: loss %.3f bit; terms 2^%.2f; Lambda_r %.5f" % (name, rise(worst, 3), rise(terms, 2), rise(max(x["cost"] for x in xs), 5)))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
