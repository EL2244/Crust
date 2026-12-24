"""The plain cut on one Gaussian piece, and a small frame for checks (shared by scripts of this folder)."""
import sys

from mpmath import erfc, exp, mp, mpf, sqrt

mp.dps = 40
CONTROLS = "--controls" in sys.argv
_seen = []


def tail(x):
    return erfc(x / sqrt(2)) / 2


def cut_attempts(parties, shift, error):
    """Mean attempts until all parties pass the plain cut of proofs/lower-bounds/reject-gauss.md (How tight is it?), if
    the shift has the same length, in deviations of a piece, from every response. Each party keeps its piece with chance
    min(1, ratio / M), and ln M = k shift + shift^2 / 2 for the least cut-off k at which the squared Hellinger error
    for each accepted response is at most error."""
    b = mpf(shift)
    wrong = lambda k: tail(k) - 2 * exp(b * k / 2 + b * b / 8) * tail(k + b / 2) + exp(b * k + b * b / 2) * tail(k + b)
    low, high = mpf(-3), mpf(12)
    for _ in range(50):
        middle = (low + high) / 2
        low, high = (middle, high) if wrong(middle) > error else (low, middle)
    m = exp(high * b + b * b / 2)
    passes = (1 - tail(high)) / m + tail(high + b)
    return float(passes ** -parties)


def check(name, holds):
    _seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name)


def close():
    """Exit 0 if all checks hold, or, under --controls, if all fail."""
    print(f"\n{sum(_seen)} of {len(_seen)} checks hold")
    sys.exit(0 if sum(_seen) == (0 if CONTROLS else len(_seen)) else 1)
