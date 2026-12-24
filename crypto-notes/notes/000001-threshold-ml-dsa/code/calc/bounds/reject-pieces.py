"""Numbers for proofs/lower-bounds/reject-talk-steps.md, and the small sets of Corollary 5 in reject-talk.md.

Run:  python3 reject-pieces.py              prints the counts and checks them against the text
      python3 reject-pieces.py --controls   changes the error and the verifier's bound; each check must then fail

The bound is Theorem 1 of reject-talk.md for a set of signers whose pieces each hold a given part of the variance, at the
best cut-off. The verifier's refusals are those of Lemmas 2 and 3 of reject-counts.md.
"""
import sys
from math import erfc, exp, log, pi, sqrt

from _refusals import hints, tangent

CONTROLS = "--controls" in sys.argv
N1, N2, TAU = 1280, 1536, 49
B, EPS = (600000, 2.0 ** -30) if CONTROLS else (524092, 2.0 ** -64)
PAST = 1 + 2.0 ** -20
seen = []


def check(name, x, printed):
    seen.append(printed <= x < 1.06 * printed)
    print(("ok   " if seen[-1] else "FAIL ") + name + f": {x:.5g}")


curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
pts = [(p[0] ** (1 - u / 50) * q[0] ** (u / 50), p[1] ** (1 - u / 50) * q[1] ** (u / 50)) for p, q in zip(curve, curve[1:]) for u in range(51)]
cuts = [(k + k / (k * k + 2), sqrt(EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))) for k in (2 + i / 100 for i in range(730))]


def bound(size, parts, first=124000, second=24500, run=False, slack=1.0):
    """ln(1/p); slack is the factor on the densities of key parts given the past, to the power 17 on p and 34 on the error."""
    one, two = min(((TAU * N1 * r1 ** 2 / first ** 2, TAU * N2 * r2 ** 2 / second ** 2) for r2, r1 in pts), key=sum)
    w = one / (one + two), two / (one + two)
    b = sqrt((1 - 2 * TAU * w[0] / N1) ** w[0] * (1 - 2 * TAU * w[1] / N2) ** w[1] * parts * (one + two))
    wide = [(level, x * slack ** 17) for level, x in cuts]
    return max(size * (min(2, level * b) + log(1 - x)) + (1 + run) * log(1 - size * x) - run * log(2) for level, x in wide if size * x < 1) - 17 * log(slack)


LINES = [tangent(m, c) for m, c in ((76, 29500), (77, 30000), (78, 30500), (80, 31000), (81, 31250), (82, 31500))]
refused = lambda first, second: -N1 * log(1 - erfc(B / first / sqrt(2))) + hints(second, LINES)


def both(size, run=False, slack=1.0):
    value = lambda w, s: (max(bound(size, size, w, s, run, slack), refused(w, s)), w, s)
    _, w0, s0 = min(value(w, s) for w in range(120000, 190000, 4000) for s in range(22000, 35000, 500))
    return exp(min(value(w, s) for w in range(w0 - 4000, w0 + 4001, 250) for s in range(s0 - 500, s0 + 501, 25))[0])


check("unread pieces, one used up in each attempt, reference widths: 1,500 for each of 17", exp(bound(17, 17, run=True)) / 17, 1500)
check("the same with both widths free: 150", both(17, True) / 17, 150)
check("the same over 16 signers, at 750 B in the mean over 17: 62 kB", both(16, True) / 17 * 0.75, 62)
check("unproved words, 16 signers on equal pieces: 31,500", exp(bound(16, 17, slack=PAST)), 31500)
check("on any split: 22,900", exp(bound(16, 16, slack=PAST)), 22900)
check("with both widths free: 2,600", both(16, slack=PAST), 2600)
check("at 750 B in the mean over 17: 1.8 MB", both(16, slack=PAST) * 16 / 17 * 0.75e-3, 1.8)
for size, printed in ((1, 1.1), (5, 5.5), (8, 33)):
    check(f"Corollary 5 at {size} signers: {printed}", exp(bound(size, size)), printed)
print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if sum(seen) == (0 if CONTROLS else len(seen)) else 1)
