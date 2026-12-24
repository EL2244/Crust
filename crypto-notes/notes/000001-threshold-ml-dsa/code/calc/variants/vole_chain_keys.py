#!/usr/bin/env python3
"""The best adaptive rule against the keys of one chain, in a model of Lemma P4 (c) of proofs/glaze-vole.md.
Run: python3 vole_chain_keys.py   (seconds)

Each run has a uniform key, and up to two checks read it. A check names a share d of the values that are left and passes with chance d. The cheater
then tests its values on the key with the smallest share left. The value of a rule is the mean of one over that share, capped at 2^12, in units of
Q_h 2^-256. The lemma allows affine sets (d = 2^-j) and ends the chain at the first failure, and bounds the value by 5. The program solves the game exactly.
Controls: with no end at a failure (a failure is then taken to show nothing), or with sets of other densities, the value grows with the chain.
"""
import sys
from fractions import Fraction
from functools import cache

CAP = 2 ** 12
sys.setrecursionlimit(10 ** 5)


def best(runs, checks, shares, ends=True):
    @cache
    def value(run, used, gain, older):
        """From this run, with checks used on its key, the gain on this key and the best gain on older keys."""
        stop = max(gain, older)
        if run == runs:
            return stop
        found = value(run + 1, 0, 1, stop)
        for d in shares if used < checks else ():
            failed = max(min(CAP, gain / (1 - d)), older) if ends else value(run + 1, 0, 1, stop)
            found = max(found, d * value(run, used + 1, min(CAP, gain / d), older) + (1 - d) * failed)
        return found
    return float(value(0, 0, 1, 1))


AFFINE = [Fraction(1, 2 ** j) for j in range(1, 13)]
OTHER = [1 - Fraction(1, 2 ** j) for j in (2, 4, 6)] + [Fraction(1, 2 ** 6)]
print("runs | affine sets and an end at a failure: one check on a key (bound 4); two (bound 5); three (bound 6)")
rule = {runs: [best(runs, c, AFFINE) for c in (1, 2, 3)] for runs in (1, 2, 3, 4, 16, 64)}
for runs, x in rule.items():
    print("%d | %.3f; %.3f; %.3f" % (runs, *x))
print("runs | control, two checks on a key: no end at a failure; sets of density 3/4, 15/16, 63/64 and 1/64")
loose = {runs: (best(runs, 2, AFFINE, False), best(runs, 2, OTHER)) for runs in (1, 4, 16)}
for runs, x in loose.items():
    print("%d | %.1f; %.1f" % (runs, *x))
named = [("with two checks the value is 3.5 for 2 to 64 runs, and each value lies under its bound",
          all(abs(x[1] - 3.5) < 0.002 for runs, x in rule.items() if runs > 1) and all(v <= c + 4 for x in rule.values() for c, v in enumerate(x))),
         ("control: both looser games pass 5 units at four runs and grow on", all(5 < loose[4][i] < loose[16][i] / 2 for i in (0, 1)))]
for name, ok in named:
    print("ok  " if ok else "FAIL", name)
sys.exit(0 if all(ok for _, ok in named) else 1)
