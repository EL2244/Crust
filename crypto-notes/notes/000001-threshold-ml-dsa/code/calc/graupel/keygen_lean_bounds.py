#!/usr/bin/env python3
"""The classical bounds after Graupel's key generation, in the text and in Lean (proofs/graupel-keygen.md, section 11).

Run: python3 code/calc/graupel/keygen_lean_bounds.py   (needs mpmath; under a second)
The text's bound is Theorem 1 of proofs/graupel-keygen.md around Theorem 1 of proofs/graupel.md. Lean's is Within of
lean/Graupel/Keygen/Joins/Statement/Own.lean (total, summed) around bound of lean/Graupel/Statement/Claim.lean, with checks and price of
Keygen/Whole/Statement/Claim.lean. A session takes one run for each honest party, there is no restart, and ML-KEM has no faults.
Part 2 keeps the terms on IND-CCA alone: Priced of Joins/Statement/OneKeyCounts.lean, and the two terms of Joins/Statement/Sides.lean
at 2^32 capsules for each honest place. Controls: without the price, or with one term of Sides, the figures move.
"""
from mpmath import exp, log, mp, mpf

mp.prec = 600
p = lambda e: mpf(2) ** mpf(str(e))
lg = lambda x: float(log(x, 2))
PRIME, M = mpf(16476570255361), p(64)
failed = []


def check(name, x, want, holds=True):
    good = (want - 0.1 < lg(x) < want + 0.01) == holds  # the pages round exponents up
    failed.extend([] if good else [name])
    print("  %s %s: 2^%.2f, %s 2^%.1f" % ("ok  " if good else "FAIL", name, lg(x), "given as" if holds else "away from", want))


def text(q):
    z = q * (p(-256) + p(-316)) + q * q * p(-513) + p(-256.9) + (1 + p(-178)) * (p(0.115) * p(-199) ** (mpf(449) / 450) + p(-136.7))
    win = p(-130.9) + q * q * p(-511) + p(-250.9) + (exp(p(-5.42)) * z) ** (mpf(4095) / 4096) + p(-183)
    late = exp(p(-17.9)) * (exp(640 * p(-12.44) + p(-74)) * (win + p(-135.4))) ** (mpf(639) / 640)
    chan = q * q * p(-513) + q * p(-512) + p(-146)
    return chan + p(-294) + p(-130.7) + exp(p(-75.78)) * (p(-300) + p(-130.16) + q * p(-525) + late)


checks = lambda n: 2 / PRIME**3 + p(-136.26) + p(-133.88) + p(-138.9) + 3 * n / PRIME**12
price = lambda x: exp(p(-13.4)) * (exp(640 * p(-11.87)) * (x + p(-133.3))) ** (mpf(639) / 640)
calls = lambda q, m: 2 * q + p(21) * m + p(66)
bound = lambda n, eps: eps + (mpf("1.048") * (n / p(255) + p(-136.6))) ** (mpf(4095) / 4096)
guesses = lambda q, m: 128 * m / p(256) + 3 * (q + 256 * m) ** 2 / p(512)


def lean(q, honest, sessions=1, price=price):
    n = honest * sessions
    summed = sessions * (checks(q + 7 * M) + price(bound(calls(q + 9 * M, M + 1), p(-130.91))) + 2 * guesses(q + 128 * M, M))
    engine = p(-200) + n * p(-130.7) + exp(n * p(-75.77)) * (n * p(-135) + summed)  # 2^-200 covers the tails of the trapdoors
    return engine + 6 * (q + 520 * M) ** 2 / p(512) + 1024 * M / p(256) + M * M / p(512)


print("1. All advantages at zero, 2^64 messages")
check("text, 2^128 calls", text(p(128)), -127.0)
check("text, few calls", text(1), -128.8)
for q, honest, sessions, want in ((128, 1, 1, -125.3), (128, 17, 1, -124.8), (128, 128, 1, -123.2), (100, 1, 1, -128.8), (100, 17, 1, -126.3),
                                  (100, 128, 1, -123.6), (100, 128, 1024, -113.6)):
    check("Lean, 2^%d calls, %d honest, %d session(s)" % (q, honest, sessions), lean(p(q), honest, sessions), want)
check("control, no price, 2^128 calls, 17 honest", lean(p(128), 17, price=lambda x: x), -124.8, False)

print("2. IND-CCA at 2^-128, 2^38 slots, the other terms at zero")
cca, slots = p(-128), p(38)
kem = lambda places, sessions=1, sides=2: slots * cca + sessions * price(slots * cca + sides * places * p(32) * cca)
check("text, Q_ct KEM", slots * cca, -90)
check("Lean, 256 honest places", kem(256), -86.3)
check("Lean, 256 honest places, 2^10 sessions", kem(256, 1024), -76.4)
check("Lean, 2^22 committees of 128", kem(p(29)), -65.6)
check("control, one term of Sides, 256 honest places", kem(256, sides=1), -86.3, False)
assert not failed, failed
