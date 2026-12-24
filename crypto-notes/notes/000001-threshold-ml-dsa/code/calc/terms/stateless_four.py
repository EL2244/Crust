"""Figures of the proofs for the stateless four-party signer that the scripts of calc/variants do not print.

Run: python3 stateless_four.py   (under a minute)

The terms of Theorems Q1, R1 and R8 are those of variants/four_quantum_terms.py and variants/four_keys_quantum_terms.py, in floating point,
and are first held against rows of their stored outputs. The search among challenges is the value DQ 2^-225 that the page states.
"""
import re
from fractions import Fraction
from math import lgamma, log, log2, pi, sqrt
from pathlib import Path

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
Q_ML, DELTA, SHORT, N80, QS = 8380417, 2.0 ** -512, 2.0 ** -256, 2.0 ** 80, 2.0 ** 64
EPS_P, EPS_CH = 64 * SHORT, 11270 / Q_ML ** 16


def met(value, printed, how):
    """'near': within half a unit of the last printed digit. 'at most': not above the printed figure, and within a unit of it."""
    unit = 10.0 ** -len((printed.split(".") + [""])[1])
    gap = value - float(printed)
    return abs(gap) <= 0.55 * unit if how == "near" else -1.05 * unit < gap <= 0


def show(label, value, printed, how):
    print(f"  {label}: {value:.2f}; {how} {printed}")
    assert met(value, printed, how), label


def root(f, lo, hi):
    """The point at which an increasing f passes 0."""
    assert f(lo) < 0 < f(hi)
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return hi


def chain(q, d, n, eps, wnu, nu):
    a = 2 * sqrt(d * q) * (sqrt(eps) + sqrt((wnu + 2) * (q + n) * DELTA)) + n * sqrt((nu + 1) * (q + n) * DELTA)
    return (a + sqrt(n * eps + 2 * a * sqrt(n * eps))) ** 2


def small(q, d, n, j):
    return 2 * pi * sqrt(3 * (2 * q + n) * 2.0 ** j * DELTA) * (2 * sqrt(d * q) + n)


def luck(q, d, n):
    return (sqrt(chain(q, d, n, EPS_P, 23 * 7, 7) + 2 * (q + n) * DELTA) + sqrt((q + n) * DELTA)) ** 2


def cubic(q, n):
    return pi ** 2 * (2 * q + n) ** 3 * DELTA


def last_column(lq, ld, c):
    """Table R2 at 2^64 lists and n_pi = N_G = 1: log2 of what stands beside 17/16 in R1 (b) and in R8, with the best l and r of R8."""
    q, d, n = 2.0 ** lq, 2.0 ** ld, N80
    s, theta = q + n, (2 * sqrt(d * q) + sqrt(n)) ** 2
    xl = sqrt(5 * s * n * DELTA) + 2 * sqrt(d * q * n * DELTA)
    phi = (sqrt((4 * q + 2 * n) * SHORT + 3 * s * n * DELTA) + xl) ** 2
    x = 2 * sqrt(d * phi) + xl + 4 * sqrt(s * n * DELTA) + 6 * small(q, d, n, 64)
    inner = phi + 9 * s * n * DELTA + cubic(q, n) + QS * Q_ML ** -9.0
    eps_r = (c * theta * SHORT + chain(q, d, n, EPS_CH, 35 * 4, 4) + 4 * (2 * sqrt(2 * d * q) + sqrt(n)) ** 2 * s * DELTA
             + 3 * sqrt(s * DELTA) + 2 * s * DELTA + 4 * c * theta * DELTA + (12 * c * c + n + 12 * QS + 1) * SHORT + 2.0 ** -205)
    fixed = eps_r + (3 * c + 6 * c * c + 1 + 3 * c + 3 * c * c) * theta * SHORT + luck(q, d, n) + QS * 2.0 ** -238 + 2.0 ** -255
    one = (1 + 3 * c * c) * theta * SHORT
    best = None
    for l in range(20, 100):
        m = 2.0 ** (64 - l)
        crowd = lambda r: 64 * (r + 1) - l * r - lgamma(r + 2) / log(2)  # log2 of lists^(r+1) 2^(-l r) / (r+1)!
        lo, hi = max(1, int(2 * m)), int(10 * m) + 400  # below 2m the first term passes 1
        while lo < hi:  # the least r at which one more list costs more than it takes from the first term
            mid = (lo + hi) // 2
            lo, hi = (mid + 1, hi) if crowd(mid) + log2(1 - m / (mid + 2)) > log2(17 * one / 16) else (lo, mid)
        big_x, big_e = 10 * small(q, d, n, l) + 2 * small(q, d, n, 2 * l), (5 + 2.0 ** l) * cubic(q, n) / 3
        value = 2.0 ** min(crowd(lo), 900) + 17 * (x + big_x) ** 2 + 17 * (big_e + fixed + lo * one + inner) / 16
        best = min(best or (value, l, lo), (value, l, lo))
    return log2(fixed + 2.0 ** 64 * one + 17 * x * x + 17 * inner / 16), log2(best[0]), best[1], best[1] + log2(best[2]) - 64


print("Each line gives the value and then the printed figure that it must meet")
print("Agreement with the stored outputs (log2, which they round up)")
stored = (EXPLORE / "four_quantum_terms.out").read_text()
for lq, ld in ((128, 40), (128, 64)):
    show(f"luck at Q 2^{lq}, D 2^{ld}", log2(luck(2.0 ** lq, 2.0 ** ld, N80)), re.search(rf"Q 2\^{lq}, D 2\^{ld}: luck (\S+),", stored)[1], "at most")
stored = (EXPLORE / "four_keys_quantum_terms.out").read_text()
for ld, c in ((40, 1), (64, 1), (40, 4), (64, 4)):
    row = re.search(rf"Q 2\^128, D 2\^{ld}, c {c}, n_pi 1:(?:(?!, n_pi ).)*?2\^64 lists: [^\n]*R8 \S+, beside 17/16 y (\S+),", stored, re.S)[1]
    show(f"last column of Table R2 at Q 2^128, D 2^{ld}, c {c}, 2^64 lists", last_column(128, ld, c)[1], row, "at most")

print("stateless-four-adaptive-quantum.md, limits of the quantum bound: the term pi^2 s'^3 delta at n = 2^80 (log2)")
term = lambda lq: log2(cubic(2.0 ** lq, N80))
show("its factor beside Q^3", term(150) - 450, "-505.7", "near")
for ld, printed in ((40, "148.9"), (64, "160.9")):
    show(f"Q from which it passes luck at D 2^{ld}", root(lambda v: term(v) - log2(luck(2.0 ** v, 2.0 ** ld, N80)), 128, 170), printed, "at most")
show("Q from which it passes the search at D 2^40", root(lambda v: term(v) - (v + 40 - 225), 128, 170), "160.4", "at most")
whole = root(term, 128, 170)
show("Q from which it passes 1", whole, "168.6", "at most")
print(f"  control, a figure one digit lower must not be met: {not met(whole, '168.5', 'at most')}")
assert not met(whole, "168.5", "at most")
show("the search there at D 2^40", whole + 40 - 225, "-16.4", "near")

print("stateless-four-adaptive-quantum.md, after Table R2: the last column at 2^64 lists and n_pi = 1 (log2)")
for c, ld, printed in ((1, 40, "141"), (1, 64, "153"), (4, 40, "139"), (4, 64, "151")):
    at = root(lambda v: last_column(v, ld, c)[1] - (v + ld - 225), 128, 165)
    union, _, l, share = last_column(at, ld, c)
    show(f"c {c}, D 2^{ld}: Q at which it passes the search", at, printed, "near")
    show(f"  best r over n_Lambda 2^-l there, at l = {l}", 2 ** share, "2.7", "near")
    print(f"    R1 (b) is larger there: {union > at + ld - 225}")
    assert union > at + ld - 225
show("c 1, D 2^64: Q at which it passes 1", root(lambda v: last_column(v, 64, 1)[1], 128, 165), "157", "near")
show("power of Q, from 2^136 to 2^152 at D 2^40", (last_column(152, 40, 1)[1] - last_column(136, 40, 1)[1]) / 16, "2.0", "near")
show("power of D, from 2^40 to 2^64 at Q 2^152", (last_column(152, 64, 1)[1] - last_column(152, 40, 1)[1]) / 24, "0.5", "near")
show("bits lost to three identity keys and core, in R1 (b): 3 + 17/16 times the search", log2(3 + 17 / 16), "2", "near")
show("the same in R8: 17/16 times 4", log2(17 / 16 * 4), "2", "near")

print("stateless-four-signing.md, the listed game: a repeated input rnd, mu at N = 2^71 (log2)")
n, share, low = 71, 20, 38
show("all pairs, N^2 / 2^257", 2 * n - 257, "-115", "near")
show("pairs on one mu, as a factor of N", share - 257, "-237", "near")
show("a call for the low bits and a call of the forger", low + share - 256, "-198", "near")
show("two calls for the low bits", 2 * low - 257, "-181", "near")
show("the sum by message", log2(2.0 ** (n + share - 257) + 2.0 ** (low + share - 256) + 2.0 ** (2 * low - 257)), "-165", "at most")
print("stateless-four-signing.md, limits of the bound for signing: passes of the coin at N = 2^71, L a toss in the mean and 208 L (L - 1) at most (gyre.md, section 4)")
for bound, mean, cap in ((814, "80.7", "98.1"), (13107, "84.7", "106.1")):
    show(f"L = {bound}: mean", n + log2(bound), mean, "near")
    show(f"L = {bound}: cap", n + log2(208 * bound * (bound - 1)), cap, "at most")

print("stateless-keygen.md, after Theorem 1: the 1 + 3c^2 = 49 keys of a list at c = 4 (log2)")
keys = log2(1 + 3 * 4 ** 2)
show("2^64 lists, time 2^128", keys + 64 + 128 - 256, "-58.4", "near")
show("lists from which the terms reach 1 at time 2^192", 256 - 192 - keys, "58.4", "at most")
show("F as a random oracle, Q_F = 2^128", keys + 128 - 256, "-122.3", "at most")

print("stateless-one-key.md, after Corollary O5, several loop bounds: a pass fails with chance under 0.9371 (gyre-joins.md, Lemma 4) (log2)")
show("13,107 passes", 13107 * log2(0.9371), "-1228", "at most")
show("814 passes", 814 * log2(0.9371), "-76", "at most")
show("814 passes over 2^64 calls", 64 + 814 * log2(0.9371), "-12", "at most")

print("stateless-progress.md, premises on signing and on key generation: samplers and blank keys (log2)")
placed = [Fraction(1)] + [Fraction(0)] * 49
for _ in range(248):  # as in all-live/constants.py: a byte places term k + 1 of 49 with chance (208 + k) / 256
    moved = [v * Fraction(208 + k, 256) for k, v in enumerate(placed[:49])] + [0]
    placed = [v - moved[k] + (moved[k - 1] if k else 0) for k, v in enumerate(placed)]
short = sum(placed[:49])
ball = log2(short.numerator) - log2(short.denominator)
show("SampleInBall runs out on one challenge", ball, "-425", "at most")
show("on one of 2^20 attempts", ball + 20, "-405", "at most")
show("a uniform ML-KEM key is blank, 32 blocks at 3329^-32 (specs/definitions.md)", 5 - 32 * log2(3329), "-369", "at most")
