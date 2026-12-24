#!/usr/bin/env python3
"""Packed Moulin: the survivors choose among returned shares that lie on no polynomial.

Run:  python3 fit_first_returned.py      (about two minutes; needs numpy)

It plays on the parties of fit_first_inputs.py: 13 parties, of which 11 hold outputs, f = 5, two slots, and the
prime 4129 in place of all fields. Pair keys and streams are ideal. The base form tests degrees in the last step of the check.
There these parties weigh the list modulo q by the slot coin, which no move reads.
The coordinator moves shares that it returns to five holders. Each set of f + 1 holders then has a value z of its own.
  honest     control: no lie, and a run counts if it passes and is good.
  adaptive   it reads the last lists, picks a set whose z meets the product, and corrupts the other f holders, who mend their entries.
  static     control: the same, with the f corrupt holders fixed before the run.
  fitting    control: adaptive, but the returned shares fit, on one false value.
  fit first  the second mend, which the specification does not take: degrees are tested before the check, so the set is named there.
Under a lie a run counts if an honest party passes the commit point while the shares of the honest parties miss their degree or a relation.
"""
import sys
from math import comb

from _fit_first_world import *
from _inputs_kit import Net

RUNS, PLACES = 400, (0, 11, 22, 1)          # returned shares that holders 7 to 11 all receive


def play(mode, seed):
    w, a = World(Net(seed, () if mode == "fit first" else ("form",)), True), Lead()
    F, w.unmoved = w.F, w.F.D[:6]

    def back(w, ret, _):
        for j in range(7, 12):
            ret[j].update({n: int((ret[j][n] + w.rng.integers(1, p)) % p) for n in PLACES})

    def listed(w, now, out):
        if now == "fitted" and w.survivors({j: out[j]["entry"]["co"] for j in F.D}, lambda v: True):
            w.refit(out, "fitted", "co")
        if now == "gate":
            xy, coins = fit({j: out[j]["entry"]["xy"] for j in F.A}, F.da, F.slots), fit(w.seen["gc"], F.f)[0]
            want = powers(coins[1], 2) @ (xy[:, 0] * xy[:, 1] % p) % p
            if w.survivors({j: out[j]["entry"]["z"] for j in F.D}, lambda v: v[0] == want):
                for part in ("z", "co") if a.form == "late" else ("z",):
                    w.refit(out, "gate", part)

    a.form = "first" if mode == "fit first" else "late"
    if mode == "honest":
        return w.run(a) and not w.bad()
    a.listed = listed
    if mode == "fitting":
        a.sums = lambda w, label, x: (x + vec([label == "returned" and n == 2 for n in range(len(x))])) % p
    else:
        a.back = back
    if mode == "static":
        a.start = lambda w: w.fall((1, 2, 3, 10, 11))
    return bool(w.run(a) and w.bad())


one = 1 - (1 - 2 / p) * (1 - (2 * M1 - 2) / p) * (1 - (M2 + 1) / p)          # a root of the weights or of a fold, as a guide
good = True
for mode, runs, rate in (("honest", 10, 1), ("adaptive", RUNS, 1 - (1 - 1 / p) ** (comb(11, 5) - 1)), ("static", RUNS, one), ("fitting", RUNS, one), ("fit first", RUNS, one)):
    passed = sum(play(mode, seed) for seed in range(runs))
    good &= passed == runs if mode == "honest" else passed >= 25 if mode == "adaptive" else passed <= 6
    print(f"{mode}: {passed} of {runs} pass, about {rate * runs:.1f} expected", flush=True)
sys.exit(not good)
