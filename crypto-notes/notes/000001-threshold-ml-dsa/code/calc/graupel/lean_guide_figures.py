#!/usr/bin/env python3
"""Sizes of bounds that Lean states for Graupel and does not evaluate (lean/GUIDE-graupel.md), with all advantages at zero.

Run: python3 code/calc/graupel/lean_guide_figures.py   (needs mpmath; a few seconds)
Each formula is read from the Lean file named in its part. Messages or moves number 2^64, and ML-KEM has no faults unless a part names them.
Controls: a form without its term for a search, the bound without its second pair of roots, and figures that Lean evaluates.
"""
from mpmath import exp, log, mp, mpf, pi, sqrt

mp.prec = 700
p = lambda e: mpf(2) ** mpf(str(e))
lg = lambda x: float(log(x, 2))
PRIME, M, EPS, LAST = mpf(16476570255361), p(64), p(-130.91), mpf(4095) / 4096
failed = []


def check(name, x, want, holds=True, room=0.1):
    good = (abs(x - want) < room) == holds
    failed.extend([] if good else [name])
    print("  %s %s: 2^%.2f, %s 2^%.1f" % ("ok  " if good else "FAIL", name, x, "given as" if holds else "away from", want))


def void(f, low, high):
    """The exponent from which f passes 1."""
    for _ in range(40):
        mid = (low + high) / 2
        low, high = (low, mid) if f(p(mid)) >= 1 else (mid, high)
    return high


# Statement/Claim, Turns/Whole/Statement/Claim, Turns/Keys/Statement/{FormZero,Tokens/Claim}, Flat/Statement/Claim
floor = p(-136.6)
bound = lambda n, outer=0, eps=EPS: outer + eps + (mpf("1.048") * (n / p(255) + floor)) ** LAST
calls = lambda q, m: 2 * q + p(21) * m + p(66)
search = lambda q, m: q / p(256) + (q + p(13) * m) / p(383)
plain = lambda q, m: bound(calls(q, m))
zero = lambda q, m: bound(calls(q + p(15) * (m + 1), m), search(q, m))
token = lambda q, m, more=0: more + EPS + (mpf("1.048") * (p(-131.9) + (n := 2 * q + p(22) * m + p(66)) ** 2 / p(512) + n / p(317) + floor)) ** LAST
approved = lambda q, m: token(q, m, search(q, m))
flat = lambda q, m, eps=EPS: eps + (mpf("1.005") * ((n := q + p(13) * m + p(67)) ** 2 / p(511) + n / p(317) + (mpf("1.04") * floor) ** LAST)) ** LAST

# Keygen/Whole/Statement/Claim, Keygen/Links/Statement/Claim, Keygen/Joins/Statement/{Own,Joined}; the engine: Moulin/Engine/Simulator, MoulinUnaided/Statement/{EngineShared,EngineWire}
fixed = 2 / PRIME**3 + p(-136.26) + p(-133.88) + p(-138.9)
price = lambda x: exp(p(-13.4)) * (exp(640 * p(-11.87)) * (x + p(-133.3))) ** (mpf(639) / 640)
guesses = lambda q, m: 128 * m / p(256) + 3 * (q + 256 * m) ** 2 / p(512)
engine = lambda n, x: p(-200) + n * p(-130.7) + exp(n * p(-75.77)) * (n * p(-135) + x)  # 2^-200 covers the tails of the trapdoors


def joined(form, q, n):
    summed = fixed + 3 * (q + 7 * M) / PRIME**12 + price(form(q + 9 * M, M + 1)) + 2 * guesses(q + 128 * M, M)
    return engine(n, summed) + 6 * (q + 520 * M) ** 2 / p(512) + 1024 * M / p(256) + M * M / p(512)


print("1. Forms after key generation on real messages: one session of 17 honest parties, 2^128 calls, error 2^-130.91")
for name, form, want in (("Graupel", plain, -124.8), ("unlock strings", zero, -124.6), ("tokens", token, -126.3), ("tokens with approvers", approved, -125.8), ("flat", flat, -126.3)):
    check(name, lg(joined(form, p(128), 17)), want)
check("control, approvers with no search", lg(joined(token, p(128), 17)), -125.8, False)

print("2. A whole toss of the engine (MoulinUnaided/Statement/EngineWire; Moulin/Engine/Party, Program), in bits")
toss = 256 * (176 + 4 + 2 * 128 * 6 + 32) * 16384 * 2 + 12 * 256 * 164 + (3 * (192 * 16384 + 2**21) + 6 * 5895) * 44
check("the projections, the weights of claims and the coin of a dealing", lg(toss), 33.8, room=0.05)


def quantum(q, d, h, n=128, second=True):
    """Within of Keygen/Quantum/Joins/Statement/Claim around quantumBound, for one session."""
    mu = p(-512)
    small = lambda k: 2 * pi * sqrt(3 * (2 * q + k) * mu) * (2 * sqrt(d * q) + k)
    collide = lambda k, m: (2 * sqrt(2 * (d + k) * (q + k)) + m) ** 2 * (q + k + m) * mu
    hide, m = 2 * sqrt(d * q * mu), 4 * M
    e, l = h + 260 * m, h + 131 * M + 9216 * M + 4
    root1, extra1 = hide + small(e) + sqrt((q + e) * m * mu), e * mu + (q + e) * m * mu + collide(e, 130 * m) + m * m * mu
    root2, extra2 = hide + small(l), 128 * M / p(256) + l * mu + collide(l, 256 * M)
    D = d * q + calls(q + h + 137 * M, M + 1)
    sign = (sqrt(p(-130.9) + p(-193) + (mpf("1.048") * (sqrt(floor) + sqrt(D / p(252))) ** 2) ** LAST) + sqrt(D / p(316)) + D / p(250)) ** 2
    raised = (sqrt(fixed + 3 * p(-230) + price(sign) + extra2) + root2) ** 2 + second * (sqrt(extra2) + root2) ** 2
    return (sqrt(engine(n, raised) + extra1) + root1) ** 2 + 1024 * M / p(256) + M * M * mu


print("3. Any later game, calls in superposition: one session of 128 honest parties, error 2^-130.9, 2^90 classical calls")
for q, d, want in ((64, 40, -123.6), (64, 64, -122.5), (128, 64, -59.6)):
    check("2^%d calls in 2^%d layers" % (q, d), lg(quantum(p(q), p(d), p(90))), want)
check("void from calls in superposition, in 2^20 layers", void(lambda q: quantum(q, p(20), p(90)), 100, 250), 208.7)
check("void from classical calls, with no other call", void(lambda h: quantum(0, 0, h), 100, 250), 167.4)
check("control, with no second pair of roots", void(lambda q: quantum(q, p(20), p(90), second=False), 100, 250), 208.7, False)

print("4. Hidden keys under adaptive corruption (Adaptive/Keys/Statement/Hidden; Lemma 3 of proofs/adaptive-graupel.md), 2^128 calls")
q = p(128)
n = 2 * q + p(32) * M + p(68)
check("Lean", lg(bound(n, n / p(257))), -125.5)
z = q * (p(-256) + p(-316)) + q * q * p(-513) + p(-256.9) + (1 + p(-178)) * (p(0.115) * p(-199) ** (mpf(449) / 450) + p(-136.7))
check("text", lg(EPS + q * q * p(-511) + p(-250.9) + (exp(p(-5.42)) * z) ** LAST + p(-183) + q * (p(-256) + p(-315)) + p(-376)), -126.8)

print("5. The term on keys across resharing (Moves/Quantum/Statement/Claim, Weak): two committees, caps of 2^32")
keys = lambda h: 3 * (h + p(24) * (M + 1)) * (128 * 2 + 1 + 2 + 6 * p(32)) / p(256)
check("at 2^128 classical calls", lg(keys(q)), -91.8)
check("this term alone passes 1 from", void(keys, 100, 250), 219.8)


def moving(last, k, u, q, priced, d=p(64), h=p(64)):
    """The whole bound for committees 0 to last of 128, a cap k on each and u on each party number. priced: each IND-CCA advantage is 4 d q / 2^256."""
    asked = (last + 1) * k
    slots, wide, meets = 128 * asked, 256 * asked, (128 * (last + 1) + 1, last + 1, 4 * u, 2 * u)
    eta = 8 * (q + h + 1024 * asked) / p(256)
    found = (priced * slots * 4 * d * q / p(256) + slots * (slots - 1) / p(256) + eta) / (1 - eta * (d + 1))
    beside = sum(4 * sqrt(d * q * m / p(256)) for m in meets) + 4 * sqrt(d * found)
    under = 3 * (h + p(24) * (M + 1)) * sum(meets) / p(256) + 2 * found + 3 * (slots * p(-174.8) + wide**2 / p(256)) + slots * wide / p(256)
    D = d * q + 2 * (q + h) + p(32) * M + p(68)
    return (sqrt(EPS + p(-193) + under + (mpf("1.048") * (sqrt(floor) + sqrt(D / p(252))) ** 2) ** LAST) + sqrt(D / p(251)) + D / p(250) + beside) ** 2


print("   The whole bound at depth 2^64, with failures of ML-KEM at 2^-174.8, its spread at 2^-256 and IND-CCA priced as a search (Witness/SizeSpec)")
for name, line, free, want, end in (("one move", (1, 256, 2), -114.3, -42, 106), ("caps of 2^32", (1, p(32), p(32)), -88.4, -18, 82), ("2^22 moves", (p(22), 512, p(23)), -93.7, -20, 84)):
    check("control, %s with advantages at zero, which Lean evaluates" % name, lg(moving(*line, p(64), 0)), free)
    check("%s, 2^64 calls" % name, lg(moving(*line, p(64), 1)), want)
    check("%s, void from" % name, void(lambda x: moving(*line, x, 1), 64, 150), end)

print("6. The flat form on a seeded key (Flat/Statement/Seeded, KeySeed/Statement): 2^128 calls, 128 seeds, error 2^-131")
rest = flat(q, M, p(-131))
for rate in ("0.75", "0.9924"):
    loss = (q + 256) / p(256) / mpf(rate) + (1 - mpf(rate)) ** 128
    failed.extend([] if loss > rest else ["flat"])
    print("  %s keys pass at %s: loss 2^%.2f, all other terms 2^%.2f" % ("ok  " if loss > rest else "FAIL", rate, lg(loss), lg(rest)))

print("7. The lift on finer cells (RoomLocal/Statement/Lift), where its three terms sum to 2^-128")
mp.prec = 120


def lift(width, order):
    worst = 0
    for c in (mpf(k) / 40 for k in range(21)):  # the centre counts modulo 1, and up to sign
        w = [sum(exp(-(r + 9 * k - c) ** 2 / (2 * width**2)) for k in range(-12, 13)) for r in range(9)]
        worst = max(worst, sum((9 * x / sum(w)) ** order for x in w) / 9)
    return (2816 * log(worst, 2) - 128 * (order - 1)) / order


six = lift(mpf(6), 1116)
best, order = min((lift(mpf("2.7"), 1 + mpf(k) / 200), 1 + k / 200) for k in range(1, 41))
check("width 2.7, at the best order %.3f" % order, float(best), -0.2)
failed.extend([] if 0.22 < six + 128 <= 0.225 else ["lift"])
print("  %s control, width 6 at the order 1,116: a loss of %.3f bit, between Lean's 0.22 and 0.225" % ("ok  " if 0.22 < six + 128 <= 0.225 else "FAIL", six + 128))
assert not failed, failed
