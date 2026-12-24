#!/usr/bin/env python3
"""The ripple of Lemma 1 of proofs/glaze.md, computed on the integer comb that the crate uses.
Run: python3 glaze_ripple.py   (from code/calc/variants; needs mpmath)

The comb is code/calc/variants/comb-128.txt: 128 integers in units u0 = ln 2 / (3 * 2^37). The script checks that
code/glaze/core/src/tables.rs holds the same integers, then computes, with eps_J = COMB[J] u0 and phi_k = 2 pi k / ln 2,
  C = mean(exp(eps_J)) / (2 ln 2),   c_k = sum_J exp(eps_J (1 - i phi_k)) / sum_J exp(eps_J),
  ripple(D) = 2 sum_(k >= 1) |c_k| exp(-phi_k^2 D^2 / 2),
at D_0 = 0.016 and above. The phase of each term is taken from the integer k COMB[J] mod 3 * 2^37, so no precision
is lost. Two controls, printed and not tested, must fail the bound: 85 of the integers moved by 2^20 units, which breaks
the equations, and the comb of equally likely points of the same law (quantiles, not solved).
"""
import os
from mpmath import mp, mpf, exp, cos, sin, pi, log, sqrt, fabs

mp.dps = 60
HERE = os.path.dirname(os.path.abspath(__file__))
M = 3 * 2 ** 37
LN2 = log(2)
U0 = LN2 / M
D0 = mpf("0.016")
KMAX = 400  # exp(-phi_k^2 D0^2 / 2) < 2^-2400 beyond this


def read_comb():
    comb = [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()]
    assert len(comb) == 128 and all(0 <= c < M for c in comb)
    return comb


def crate_comb():
    text = open(os.path.join(HERE, "..", "..", "glaze", "core", "src", "tables.rs")).read()
    body = text.split("pub const COMB: [u64; 128] = [")[1].split("];")[0]
    return [int(x) for x in body.replace(",", " ").split()]


def coefficients(comb):
    w = [exp(c * U0) for c in comb]
    total = sum(w)
    out = []
    for k in range(1, KMAX + 1):
        re = im = mpf(0)
        for c, wj in zip(comb, w):
            turn = mpf((k * c) % M) / M
            re += wj * cos(2 * pi * turn)
            im -= wj * sin(2 * pi * turn)
        out.append(sqrt(re * re + im * im) / total)
    return out, total / len(comb) / (2 * LN2)


def ripple(ck, d):
    s = mpf(0)
    for k, c in enumerate(ck, start=1):
        phi = 2 * pi * k / LN2
        s += c * exp(-phi * phi * d * d / 2)
    return 2 * s


def bits(x):
    return float(log(x, 2))


comb = read_comb()
same = crate_comb() == comb
print("crate's COMB equals comb-128.txt:", same)
changed = list(comb)
changed[5] += 1
print("control, one entry changed, equal:", crate_comb() == changed)

ck, C = coefficients(comb)
print("C = mean(exp(eps_J)) / (2 ln 2) = %.12f" % float(C))
print("largest |c_k| for k = 1..47: 2^%.2f" % bits(max(ck[:47])))
print("largest |c_k| for k = 48..80: 2^%.2f at k = %d" % (bits(max(ck[47:80])), 48 + ck[47:80].index(max(ck[47:80]))))
for d in ["0.016", "0.017", "0.018", "0.020", "0.024"]:
    print("ripple at D = %s: 2^%.2f" % (d, bits(ripple(ck, mpf(d)))))
# The proof also bears a test of the upper check in fixed point that gives only D^2 >= D_0^2 - 2^-22.
cut = ripple(ck, sqrt(D0 * D0 - mpf(2) ** -22))
assert bits(cut) < -40.5
print("ripple at D^2 = D_0^2 - 2^-22: 2^%.3f" % bits(cut))
# The three largest terms at D_0, to show where the bound comes from.
terms = sorted(((2 * c * exp(-(2 * pi * k / LN2) ** 2 * D0 * D0 / 2), k) for k, c in enumerate(ck, start=1)), reverse=True)
print("largest terms at D_0:", ", ".join("k = %d: 2^%.2f" % (k, bits(t)) for t, k in terms[:3]))
tail = 2 * sum(exp(-(2 * pi * k / LN2) ** 2 * D0 * D0 / 2) for k in range(KMAX + 1, KMAX + 200))
print("bound on the terms beyond k = %d, with |c_k| <= 1: 2^%.0f" % (KMAX, bits(tail)))

# Control 1: move the integers by a pattern of +-2^20 units (about 1.8e-6 nat) that breaks the equations.
moved = [c + (2 ** 20 if j % 2 == 0 else -2 ** 20) * (1 if j % 3 else 0) for j, c in enumerate(comb)]
ck1, _ = coefficients(moved)
print("control, entries moved by 2^20 units: ripple at D_0 = 2^%.2f" % bits(ripple(ck1, D0)))
# Control 2: equally likely points of the law with density proportional to exp(-x) on [0, ln 2), not solved.
quant = []
for j in range(128):
    p = (mpf(j) + mpf(1) / 2) / 128
    x = -log(1 - p / 2)  # the quantile of density 2 exp(-x) on [0, ln 2)
    quant.append(int(x / U0))
ck2, _ = coefficients(quant)
print("control, midpoint quantiles, not solved: ripple at D_0 = 2^%.2f" % bits(ripple(ck2, D0)))
