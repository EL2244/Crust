#!/usr/bin/env python3
"""Rows with a wide slack, on which an honest witness holds for each challenge that a coordinator may send (proofs/glaze-samples-eager.md, section 4).
Run: python3 corner_eager_proofs_rows.py [--fit]   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes on two cores)

Each row keeps all columns of its base but slack, level and chain. The script checks the conditions of proofs/glaze-sized.md and proofs/glaze-sized-samples.md that read these three.
Controls: the printed slack, a slack less 5% and a level less 0.05 must fail.
"""
from multiprocessing import Pool

import mpmath as mp

from _corner_eager import *
from _lasting_samples_relation import HI, NA, ranges
from glaze_joined_rows import shifted, third_part
from sized_samples_rows import hit

S, LN2 = sized, math.log(2)
space = lambda r: log2(comb(256, r.fmt.tau)) + r.fmt.tau
slack = lambda r, x=None: space(r) + S.slack_fails(r.big_b, r.derived[1] / 2 ** 64, r.derived[0], r.wide, (x or r.slack) * S.UNIT)


def miss(r, x=None):
    """log2 of the parts of a miss: the slack and n_b by a union over all challenges, the coins under n_1 likewise, the coordinate of the direction, and the norm."""
    b, far = r.derived[2], 12.6
    edge = (((2 ** 20 * (NA - 2 ** 15) + 2 ** 19) / (b * S.NORM) - far - 2 ** (13 - 16.2)) / 2 ** 13 * S.NORM - sqrt(257) / 2) / 4096
    return (slack(r, x), space(r) + 1 - 2 * ((2 ** 15 - 2) * 2 ** 20 / (b * S.NORM)) ** 2 / 256 / LN2, space(r) + 1 - 2 * far ** 2 / LN2,
            float(mp.log(mp.betainc(128, mp.mpf(1) / 2, 0, 1 - mp.mpf(edge) ** 2, regularized=True), 2)), -189.7)


whole = lambda x: log2(sum(2.0 ** (y + 200) for y in x)) - 200


def fit(r):
    y = S.levelled(r._replace(slack=10 ** 6 * S.least(100, 4294, lambda x: slack(r, x * 1e6) <= S.goal_f(r) - 0.02)))
    return r.no, y.slack // 10 ** 6, y.level, y.chain


def holds(r):
    base, budget, hs, level = BASE[r.no - 300], S.Level(r), list(r.honest), r.level / 1000
    z, lower, tails = budget.total(level, r.chain, hs), budget.total(level - 0.05, r.chain, hs), [budget.tails(level, r.chain, h) for h in hs]
    parts, ratios, score = miss(r), (shifted(r.big_b, r.wide, r.big_b * sqrt(r.t - 1) / 20), -third_part(r)), (r.derived[0] * HI[-1] * (NA + 2 ** 15) + r.m1 * HI[-1] ** 2 + r.slack) / P
    terms = log2(r.units * 2.0 ** whole(parts) + r.most * (2.0 ** -190 + 2.0 ** -169.9 * r.signers + 1 / P ** 4 + 2.0 ** S.rippled(r)[1] + 2.0 ** -221) + 2.0 ** -165)
    spec, loss = ranges(r)["slack"], (z + S.ripple_cost(r, S.rippled(r)) + 2.0 ** -33 + (2.0 ** -14 + 2.0 ** -89 if r.h else 2.0 ** -11)) / LN2 + 2 * 192 / S.ORDER + log2(1.0003)
    ok = (loss < 0.5 and hit(r.slack, spec) and hit(-r.slack, spec) and not hit(r.slack + 1, spec) and z <= S.MOST < lower and terms <= -90.1 and -89.8 < log2(r.units) + min(slack(r, base.slack), slack(r, 0.95 * r.slack)) and max(x[0] for x in tails) < -200 and max(x[1] for x in tails) <= -240 and max(ratios) <= 12.4
          and r.slack < 2 ** 32 and score < 0.13 and late.served(r.chain, r.comb, True) and late.served(r.chain, r.comb, False) and 4 <= r.chain <= 23)
    return ok, "%d %s | %d (%d); %d (%d); %d (%d) | %d | %.5f | %.3f; %.2f | %s | %.2f; %.0f, %.1f | %.0f; %.0f | %.1f; %.1f | %.3f | %.3f" % (r.no, r.name, r.slack // 10 ** 6, base.slack // 10 ** 6, r.level, base.level, r.chain, base.chain,
        len(ranges(r)["slack"][0]), S.row_margin(r), math.ceil(1e3 * z) / 1e3, lower, ", ".join("%.1f" % x for x in parts), terms, slack(r, base.slack), slack(r, 0.95 * r.slack), max(x[0] for x in tails), max(x[1] for x in tails), *ratios, score, math.ceil(1e3 * loss) / 1e3)


if __name__ == "__main__":
    with Pool(2) as workers:
        if sys.argv[1:]:
            print(workers.map(fit, [BASE[n] for n in (68, 91, 92, 93, 94, 64, 65, 54, 63, 62, 61, 44, 49, 57, 95, 58, 45, 43, 42, 41)], 1))
            sys.exit()
        out = workers.map(holds, SENT, 1)
    print("row | slack in 10^6 units; level; chain (base) | limbs | margin | count times Z - 1; at a level less 0.05 | log2 of a miss: slack, n_b, coins under n_1, coordinate, norm | log2: all terms over attempts; the slack part at the printed slack, and at 5% less"
          " | log2: tails; terms K < -40 | log2 ratios of the loops | score over P | loss, bits")
    for ok, text in out:
        print("ok  " if ok else "FAIL", text)
    print("rows with no wide row, log2 of the union on n_b over all attempts: " + ", ".join("%d %.1f" % (r.no, x) for r in S.ROWS for x in [miss(r)[1] + log2(r.units)] if x > -91))
    print("all conditions and controls hold" if all(x[0] for x in out) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(x[0] for x in out) else 1)
