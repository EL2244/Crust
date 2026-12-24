#!/usr/bin/env python3
"""What floods would ask of the unaided Moulin engine in place of narrow masks (ideas/test-hidden/preprocessing-engine.md, Narrow masks in place of floods).

Run: python3 engine_floods.py
Part 1. Gaussian noise of width s hides a shift of length at most E, fixed by the past, in each of Q = 2^64 sessions. Each line gives an s/E that
suffices for one bound. An added term is that of Theorem C (proofs/moulin-unaided-engine.md), Q 2^-130.7.
Part 2. What the masks of group 1 in Table 2 there hide, for one squared ciphertext at the longest phase lr_1 that the proof allows.
Part 3. The modulus that Decode and step 7 of Lemma 12 ask at the cap of 128 parties, and the bytes of a batch of 32 at 17 parties.
Rough: lengths are root mean squares, each flood spends the whole loss alone, and the joint key keeps its narrow masks and its modulus in all rows.
Part 3 is a count on two conditions and no fit. It keeps the degree of the ring and prices no hardness. It needs mpmath.
"""
import random
import re
import sys
from math import ceil, exp
from pathlib import Path

import mpmath as mp

import engine_figures as EF
import engine_layouts as EL

C, L2, good, two = EF.constants(), EF.L2, True, mp.mpf(2)
P, n, T, Q = C["P"], C["n"], C["parties"], two**64
STORED = (Path(__file__).resolve().parent / "engine_figures.out").read_text()
read = lambda name, at=1: mp.mpf(re.search(re.escape(name) + r".*? (\S+) against (\S+)\n", STORED).group(1 + at))
TERM, OWN = Q * two ** read("log2 first term of Theorem C"), Q * two ** read("log2 iota_S + iota_H")   # the term, and the logarithm of the factor
HINTS = [read("group 1, " + m) for m in ("ym1", "pm", "lg")]                                           # precisions: projection, products, lanes


def check(text, ok):
    global good
    good &= bool(ok)
    print(("pass " if ok else "FAIL ") + text)


# ---- 1. With mu = sqrt(Q) E/s. The exact bounds are those for one shift of mu widths, which Q equal shifts are. ----
added = lambda mu, eps: mp.ncdf(-eps / mu + mu / 2) - mp.e**eps * mp.ncdf(-eps / mu - mu / 2)         # least term beside the factor e^eps
lifted = lambda mu, x: mp.ncdf(mu - mp.findroot(lambda z: L2(mp.ncdf(-z)) + x, 13))                    # largest chance of an event of chance 2^-x
hellinger = lambda mu: 1 - mp.e ** (-mu**2 / 8)


def renyi(bits):
    """Pr <= (exp(a mu^2/2) Pr')^((a-1)/a) loses 128/(a-1) bits and log2 of the factor at 2^-128; a = 256/bits is near the best order."""
    a = 256 / bits
    return mp.sqrt(a * Q / (2 * mp.log(2) * (bits - 128 / (a - 1)))), lambda mu: lifted(mu, 128 + bits) <= two**-128


def tail(eps):
    """The logarithm of the likelihood ratio passes eps with chance at most exp(-(eps - mu^2/2)^2 / (2 mu^2)), also for shifts that the past picks."""
    t = mp.sqrt(-2 * mp.log(TERM))
    return mp.sqrt(Q) / (mp.sqrt(t * t + 2 * eps) - t), lambda mu: added(mu, eps) <= TERM


NINE = mp.log(9 / mp.mpf(8))
BOUNDS = {"Renyi, one bit lost at 2^-128": renyi(mp.mpf(1)), "Renyi, a tenth of a bit lost": renyi(mp.mpf("0.1")),
          "tail of the likelihood ratio, factor 2": tail(mp.log(2)), "the same, factor 9/8": tail(NINE),
          "the same, the factor of Theorem C": tail(OWN),
          "squared Hellinger distance, factor 9/8": (mp.sqrt(9 * Q / (4 * TERM)), lambda mu: added(mu, NINE) <= TERM),   # term 18 H^2 <= (9/4) mu^2
          "total variation, factor 1": (mp.sqrt(Q) / (2 * TERM), lambda mu: added(mu, 0) <= TERM)}                       # term mu/2, by Pinsker
print("1. log2 of s/E; the added term is 2^%.1f, the factor of Theorem C %.4f" % (L2(TERM), mp.e**OWN))
for name, (ratio, holds) in BOUNDS.items():
    print("  %s: %.1f" % (name, L2(ratio)))
check("each width meets the exact bound", all(holds(mp.sqrt(Q) / r) for r, holds in BOUNDS.values()))
check("control: half the width misses it, except under the Hellinger bound", [holds(2 * mp.sqrt(Q) / r) for r, holds in BOUNDS.values()] == [False] * 5 + [True, False])
overlap = mp.quad(lambda x: mp.sqrt(mp.npdf(x) * mp.npdf(x - 1)), [-mp.inf, 0.5, mp.inf])
check("the Hellinger distance meets its integral, and 18 H^2 the term",
      abs((1 - overlap) / hellinger(mp.mpf(1)) - 1) < 1e-9 and abs(18 * hellinger(mp.sqrt(Q) / BOUNDS["squared Hellinger distance, factor 9/8"][0]) / TERM - 1) < 1e-9)
mass = lambda c: [exp(-(x - c) ** 2 / 3200) for x in range(-600, 601)]
a, b = mass(3), mass(0)
on_integers = sum(max(0, x / sum(a) - exp(0.2) * y / sum(b)) for x, y in zip(a, b))
check("the least term holds on integers of width 40 within 1%", abs(on_integers / added(mp.mpf(3) / 40, mp.mpf("0.2")) - 1) < 0.01)

# ---- 2. Lengths, for noise of a width in degree m. The chains are those of Table 3 of specs/moulin-unaided-engine.md. ----
NZ, YM, PM, LG = (EF.width(w) for w in (EF.chain(16, 3), EF.chain(21, 4), EF.chain(45), EF.chain(51)))
cross = lambda m, width, length: 2 * width * mp.sqrt(m) * length                                       # 2 nz ph
lane = lambda m, width, length, radix: cross(m, width, length) * mp.sqrt((radix**2 - 1) / mp.mpf(12))  # const(di 2 nz ph)
projected = lambda width, count: width * mp.sqrt(128 * count)                                          # 256 rows with entries of variance 1/2
rejecting = lambda shift, tau, ends: shift * tau / -mp.log(1 - ends)                                   # keep with chance D(z)/(M D(z - shift)), M = exp(tau shift/s)
phases = lambda nz, p0: mp.sqrt(mp.mpf("1.01596") * C["rows"] * n * (nz**2 + mp.mpf(p0) ** 2 / 12))    # beta_ph of Lemma 6
energy = lambda nz, ym, p0: 256 * ym**2 + 128 * phases(nz, p0) ** 2
ROOM = C["pb"][0] / energy(NZ, YM, C["p"][0])
noise = lambda kept: P / mp.sqrt((P / NZ) ** 2 + sum(HINTS) - kept)    # the width that leaves the same sigma_0 after the hints that stay
claims = lambda q1, k: (16 * (18 + 3 * k) * q1, 32 * (4 + 3 * k) * q1, 2 * 16 * (18 + 3 * k) * 68)     # Cm; claims modulo Q_1 with first moves; Cb with its own
DECODE, SUM = 7, mp.mpf("4.5")                                         # deviations of a sum of T masks


def sizes(nz, ym, drop, radix):
    p0, digits, di = C["p"][0] * two**drop, ceil(L2(P) / L2(radix)), (radix - 1) // 2 * n / mp.sqrt(2)
    length = 128 * mp.sqrt(ROOM * energy(nz, ym, p0)) / 5
    lr = length + phases(nz, p0)
    return digits, di, length, lr, (lr, di * lr * mp.sqrt(digits), di * phases(nz, p0) ** 2 * digits)


BASE = sizes(NZ, YM, 0, 45)[4]


def engine(ratio=None, form=0, drop=0, radix=45, tight=False):
    """Bits of the modulus and of a slot, and bytes. Floods of s/E = ratio lie on nothing (form 0), the products (1), the lanes too (2), with rejection on
    the projection that ends as many sessions as E3 and E4 do (3), or with a flood there (4). Narrow masks follow their rows of Table 2."""
    nz = noise((sum(HINTS), HINTS[0] + HINTS[2], HINTS[0], 0, 0)[form])
    shift = projected(nz, C["rows"] * n)
    ym = rejecting(shift, mp.sqrt(-2 * mp.log(TERM / Q)), EL.own_checks(1)) if form == 3 else ratio * shift if form == 4 else YM
    digits, di, length, lr, scale = sizes(nz, ym, drop, radix)
    pm = ratio * cross(n, nz, lr) if form else PM * scale[0] / BASE[0]
    lg = ratio * lane(n, nz, lr, radix) * mp.sqrt(3 * digits) if form > 1 else LG * scale[1] / BASE[1]
    half = C["hL"] * scale[2] / BASE[2]
    bound = SUM * mp.sqrt(T * (lg**2 + half**2 / 3)) if tight else T * (half + 5 * lg)
    tt = C["norm"] / two * di * length**2 + mp.sqrt(C["rows"] * n) * P / 2 * length
    bits = ceil(L2(max(2 * (tt + bound), 2 * DECODE * mp.sqrt(T) * pm)))
    slot, parts = bits - 50 - drop, EL.sizes()[0]
    return bits, slot, sum(parts.values()) + parts["ciphertexts"] * (slot - 114) // 114 + sum(claims(bits, digits)) - sum(claims(164, 8))


lr = BASE[0]
print("2. log2 of lengths and of the masks' widths: lr_1 %.2f; products %.2f, %.2f; the 24 lane sums %.2f, %.2f; projection %.2f, %.2f" % tuple(
    L2(x) for x in (lr, cross(n, NZ, lr), PM, lane(n, NZ, lr, 45) * mp.sqrt(24), LG, projected(NZ, C["rows"] * n), YM)))
check("lr_1 and the width with no hint meet engine_figures.out", abs(lr / read("lr_1 against", 0) - 1) < 1e-6 and abs(noise(0) / P / read("group 1, sigma_0", 0) - 1) < 1e-6)
check("the fields of the claims meet Table 8 of the specification", claims(164, 8) == (110208, 170752 - 32 * (4 * 118 + 4 * 68), 2 * 45696))
check("narrow masks ask 164 bits; control: radix 91 asks more", engine()[0] == 164 and engine(radix=91)[0] > 164)
rng, m, runs = random.Random(1), 32, 4000
times = lambda x, y: [sum(x[i] * y[k - i] * (1 if i <= k else -1) for i in range(m)) for k in range(m)]
ph = [rng.gauss(0, 5) for _ in range(m)]
size, wide, got = sum(v * v for v in ph) ** 0.5, float(rejecting(1, 4, mp.mpf("0.2"))), ([], [], [], [])
for _ in range(runs):
    nz = [rng.gauss(0, 3) for _ in range(m)]
    cr, di, z = [2 * v for v in times(ph, nz)], [rng.randint(-22, 22) for _ in range(m)], 1 + rng.gauss(0, wide)
    got[0].append(sum(v * v for v in cr))
    got[1].append((di[0] * cr[0] - sum(di[i] * cr[m - i] for i in range(1, m))) ** 2)
    got[2].append(256 * sum(rng.choice((0, 0, 1, -1)) * v for v in nz) ** 2)
    got[3].append(rng.random() > exp((1 - 2 * z) / (2 * wide**2) - 4 / wide))
for name, xs, want in zip(("products", "a lane sum", "projection", "share of ends under rejection"), got,
                          (cross(m, 3, size) ** 2, lane(m, 3, size, 45) ** 2, projected(3, m) ** 2, 0.2)):
    mean = sum(xs) / runs / float(want)
    err = (sum((x / float(want) - mean) ** 2 for x in xs) / runs / (runs - 1)) ** 0.5
    check("%s in degree %d: %.3f +- %.3f of its formula in %d draws; control: 1.3 times the formula misses" % (name, m, mean, err, runs), abs(mean - 1) < 4 * err < abs(mean - 1.3))
bt = 40 + (15 * T).bit_length()
misread = lambda d: C["pairs"] * n * 2 * mp.ncdf(-0.5 / mp.sqrt(1 / (2 * mp.mpf(d)) ** 2 + T * (P / two**bt) ** 2 / 12))
check("Decode errs in under 0.1%% of sessions at %d deviations; control: not at one fewer" % DECODE, misread(DECODE) < 1e-3 < misread(DECODE - 1))
check("84 lane sums pass %.1f deviations in under 0.1%% of sessions; control: not at half a deviation fewer" % SUM, 168 * mp.ncdf(-SUM) < 1e-3 < 168 * mp.ncdf(0.5 - SUM))

print("3. Bits of the modulus; bits of a slot; MB. Left: radix 45, a dropped prime of 50 bits, and E7 at T (h_L + five widths of lg).")
print("   Right: radix and dropped prime at the least bytes, and E7 at %.1f deviations of the sum." % SUM)
show = lambda x: "%d; %d; %.1f" % (x[0], x[1], x[2] / 1e6)


def row(name, ratio, form):
    best = min(((engine(ratio, form, drop, radix, True), drop, radix) for drop in range(-6, 60) for radix in (3, 5, 7, 13, 45)), key=lambda x: x[0][2])
    print("  %s: %s | %s (prime of %d bits, radix %d)" % (name, show(engine(ratio, form)), show(best[0]), 50 + best[1], best[2]))


row("narrow masks", None, 0)
for name in ("Renyi, one bit lost at 2^-128", "Renyi, a tenth of a bit lost", "the same, the factor of Theorem C"):
    print(" floods of 2^%.1f" % L2(BOUNDS[name][0]))
    for form, text in enumerate(("on the products", "on products and lanes", "the same, projection by rejection", "the same, projection flooded"), 1):
        row(text, BOUNDS[name][0], form)
print("all checks pass" if good else "a check failed")
sys.exit(0 if good else 1)
