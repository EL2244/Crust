#!/usr/bin/env python3
"""Short twins of the joined menus, with the short session (Table P2 of proofs/glaze-menu-rounds.md): their conditions, which Lemma RP3 reads.
Run: python3 menu_rounds_new_prices.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about two minutes)

Controls: a short twin fails at a lower level, a shorter chain and the window of its base.
"""
from multiprocessing import Pool

from _glaze_menu_join_checks import conditions
from _menu_rounds_new import *

CELLS = {x[0]: x[5] for x in LISTED}


def job(no):
    r = short_twin(no)
    b, hs = sized.Level(r), list(r.honest)
    wide_ = sized.Level(r._replace(con=ROWS[no].con))
    return conditions(r, CELLS[no]), conditions(ROWS[no], CELLS[no]), b.total(r.level / 1000, r.chain - 1, hs), wide_.total(r.level / 1000, r.chain, hs)


if __name__ == "__main__":
    ok = []
    def check(holds, text_): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text_, flush=True)
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        found = dict(zip(SHORT, workers.map(job, SHORT, 1)))
    print("short twins: base | window; level; chain | attempts over the base | mu; loss | log2: terms; tails; terms K < -40 | cuts, nats | count times Z - 1 at a level less 0.05, a chain less one and the window of 3.5")
    comb_ = COMBS[60]
    for n in SHORT:
        (x, base, fewer, wide_), r, mu = found[n], short_twin(n), ROWS[n].opt.mu
        cuts = r.con.w / 2 - P * UNIT / 2 - min(comb_) * UNIT, P * UNIT / 2 - r.con.w / 2 - max(comb_) * UNIT
        same = all(x[a] == base[a] for a in ("fail", "cost", "terms", "key", "dual", "fresh")) and r.derived == ROWS[n].derived and getattr(r, "big", 0) == getattr(ROWS[n], "big", 0)
        check(not x["fails"] and same and min(x["lower"], fewer, wide_) > mu and cuts[0] <= -12.1 and cuts[1] >= 11.4 and x["loss"] < (0.82 if n == 463 else 0.5), "%d | %.1f; %.3f; %d | %.3f | %.3f; %.3f | %.2f; %.0f; %.0f | %.2f; %.2f | %.2f, %.1f, %.2f" % (
            n, r.con.w, r.level / 1000, r.chain, exp((r.level - ROWS[n].level) / 1000) * (1 - exp(-3.5)) / (1 - exp(-r.con.w)), ceil(1e3 * x["z"]) / 1e3, ceil(1e3 * x["loss"]) / 1e3, ceil(100 * x["terms"]) / 100, ceil(x["wrap"]), ceil(x["deep"]), *cuts, x["lower"], fewer, wide_))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
