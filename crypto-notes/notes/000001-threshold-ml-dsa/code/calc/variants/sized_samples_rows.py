#!/usr/bin/env python3
"""What proofs/glaze-lasting-samples.md reads of a row or a count, on the rows for 2^44 attempts of each party (proofs/glaze-sized-samples.md).
Run: python3 sized_samples_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

Ranges, honest failure and runs of the relation take the programs of lasting_samples_relation.py. Controls: 33 parties, a slack less 5%, the printed 2^-165 on row 44 and the plays must fail.
"""
import _glaze_sized as sized
import lasting_samples_relation as rel
from lasting_samples_relation import *

ROWS, top = sized.ROWS, 45200
coins = 1 - 2 * ((2 ** 15 - 2) * 2 ** 20 / (top * NORM)) ** 2 / 256 / LN2
hit = lambda v, s: (lambda d: all(0 <= t <= 3 for t in d) and v - s[1] - sum(t * w for t, w in zip(d, s[0])) in (0, s[2]))(spell(v, s))
draws = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7
fits = lambda r: r.derived[2] <= top and r.fmt.tau in (49, 60) and r.n1 + 2 ** 15 <= NA and r.derived[0] < 2 ** 7 and r.m1 < 2 ** 11 and r.n <= 32 and late.served(r.chain, r.comb, True) and late.served(r.chain, r.comb, False)

if __name__ == "__main__":
    rng, test_ = np.random.default_rng(1), rel.test(ROWS_G, S_G, G_G, BIG, DMAX, REACH, RX, 0.7 * sqrt(P), 391)
    mp.mp.dps = 80
    print("1. row | b; N_1 + 2^15; m_0 | limbs of the slack; values | log2: honest failure, and over all attempts | score over P, at the ranges of a cheater | nats: samplers of samples; trials | log2: event E; finite draws; a false mark in a session of 64 groups and in a call")
    for r in ROWS:
        s, fail = ranges(r)["slack"], log2(2.0 ** (base.honest_failure(r)[1] + 200) + 2.0 ** (coins + 200)) - 200
        score = (r.derived[0] * HI[-1] * (NA + 2 ** 15) + r.m1 * HI[-1] ** 2 + r.slack) / P
        calls, values = r.units / r.k, sum(counts(r)[:3])
        iota = calls * (draws(r.t - 1, values) + draws(1, 20 * (r.t - 1)))
        trials = max(2 ** 11, calls) * 2 * BIG / test_["kept"] * (2.0 ** test_["clip"] / (BIG - test_["kept"]) + 2.0 ** -87.3)
        marks = [-64.7 + log2(20 * a * b) for a, b in ((48 + 3 + 640, r.signers * (r.signers - 1)), (values + 20, r.signers * (r.t - 1)))]      # 2^-64.7 for a place and column, by Lemma X2
        check(fits(r) and all(hit(int(v), s) for v in [s[1], -s[1], *rng.integers(s[1], -s[1], 500)]) and not hit(1 - s[1], s) and fail + log2(r.units) <= -89.9 and score < 0.13 and iota < 2.0 ** -35 and trials < 2.0 ** -38 and max(marks) < -41,
              "%d | %d; %d; %d | %d; %d | %.1f; %.1f | %.3f | %.1f; %.1f | %.0f; %.0f; %.1f, %.1f" % (r.no, r.derived[2], r.n1 + 2 ** 15, r.derived[0], len(s[0]), values, fail, fail + log2(r.units), score, log2(iota), log2(trials),
                                                                                              log2(r.most * r.signers) - 405, log2(2.0 ** 64 + r.units) - 299, *marks))
    by = {r.no: r for r in ROWS}
    less = base.honest_failure(by[44], round(0.95 * by[44].slack))[1] + log2(by[44].units)
    check(not fits(by[44]._replace(n=33)) and less > -89.9 and base.honest_failure(by[44])[1] > -165,
          "controls: 33 parties are refused; a slack less 5%% fails over all attempts at 2^%.1f; row 44 misses the printed 2^-165 for one attempt (2^%.1f)" % (less, base.honest_failure(by[44])[1]))
    print("2. Runs at full size on dealt tags")
    trials, good = [], True
    for no in (41, 42, 43, 44, 45, 49, 57, 58, 54, 64, 65, 68, 74):
        for force in (None, 0, 62):
            st = scene(by[no], rng)
            if force is not None:
                st["j"] = [(min(force, 31) - st["shift"][0]) % 32, (force - 31 - st["shift"][1]) % 32]
            w, x = witness(st, rng, **({} if force is None else dict(slack=by[no].slack * (1 if force else -1))))
            good = good and accepted(w, st, rng) and sum(map(len, w.values())) == sum(counts(by[no])[:3])
            trials.append(x["trials"])
    check(good, "%d honest witnesses pass on 13 rows, in low and top shells and at both ends of the slack, after %.1f trials on average" % (len(trials), np.mean(trials)))
    for no in (49, 65):
        held = []
        for text, make, ease in plays(by[no]):
            seed = int(rng.integers(1 << 30))
            st, k = make(np.random.default_rng(seed))
            under = accepted(witness(st, np.random.default_rng(seed), **k)[0], st, rng)
            st, drop = ease(st)
            held.append(not under and accepted(witness(st, np.random.default_rng(seed), **k)[0], st, rng, drop))
        check(all(held), "row %d: %d of %d false witnesses are refused, and pass once their range, equation or column, or both tests on z, are dropped" % (no, sum(held), len(held)))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
