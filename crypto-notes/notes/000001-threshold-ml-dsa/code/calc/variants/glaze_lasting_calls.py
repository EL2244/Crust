#!/usr/bin/env python3
"""The numbers of proofs/glaze-lasting-calls.md, from the constants that specs/glaze-lasting.md prints.
Run: python3 glaze_lasting_calls.py   (from code/calc/variants; needs mpmath; a few seconds)

It prints: 1. the table of the matrix G against the factor of Lemma J1; 2. the bound b_W of the set-up against Lemma T5, for
all T and N; 3. places, degrees and counts of the merged block; 4. roots, the dual word of toss B and the sum of limbs;
5. both walks against single rests, on random draws; 6. counts of strings, tags and words, and the added term;
7. the part of a rest from large sets against a word of 32 bits; 8. the price of the counts of tries that show.
Controls: a shorter table, a doubled b_W, a shift of five rows, a word of too high a degree, a walk with no term of
degree two, a large part with its factor 2^24 left in and a coin that errs by 2^-50 each miss.
"""
import random
from fractions import Fraction
from itertools import combinations
from math import comb, exp, isqrt, lcm, log2

import mpmath as mp

from _group_keys import BITS, Key
from _lasting_setup import LATE, P, Form, conditions

Q = 2 ** 132 - 10239
rng = random.Random(1)
mp.mp.dps = 60


def table(top, s=128):
    """Words that the table keeps, and the largest ratio of a mass to the Gaussian's."""
    z = mp.nsum(lambda x: mp.e ** (-x * x / (2 * s * s)), [-mp.inf, mp.inf])
    p = [mp.e ** (-mp.mpf(x) ** 2 / (2 * s * s)) / z for x in range(top + 1)]
    steps = [int(mp.floor(2 ** 31 * p[0]))] + [int(mp.floor(2 ** 32 * x)) for x in p[1:]]
    kept = sum(steps)
    ratio = max([steps[0] / (kept * p[0])] + [steps[x] / (2 * kept * p[x]) for x in range(1, top + 1)])
    return 2 ** 31 - kept, ratio


allowed = 1 / (1 - mp.mpf("6.3") * 128 / 2 ** 32)
left, ratio = table(733)
print("1. G: words left out %d; log2 of (largest ratio - 1) %.2f, allowed %.2f: %s; control, table cut at 600: %s"
      % (left, mp.log(ratio - 1, 2), mp.log(allowed - 1, 2), ratio <= allowed, table(600)[1] <= allowed))


def tie(n, t, scale=1):
    root = isqrt(8192 - 1) + 1
    b = scale * (13254327155855343 * (isqrt(2 ** 32 * n) + 1) // 2 ** 16 + n * (P + 1) // 2 + 14 * 2 ** 23 * root)
    wide = b + 14 * 2 ** 23 * root
    one = (2 * wide / P + 1) / 2 ** 24
    theta = (1 + 2.0 ** -11) ** 31
    return b, wide, 12 * log2(one), log2(4 * theta ** (t - 1) / Q + 2 / P ** 3 + one ** 12 + 24 * exp(-98))


sizes = [(n, t) for n in range(4, 33) for t in range(2, n + 1)]
model = lambda n, t: conditions(Form(parties=n, signers=t, degree=256, rank=32, bits=132, **LATE))
gap = [log2(tie(n, t)[0]) - model(n, t)["bound"] for n, t in sizes]
print("2. b_W over the bound of the proof's script, log2: from %.1e to %.1e; b' < Q/2: %s; at 17 of 25 lanes %.1f, tie %.2f; worst tie %.2f; control, twice b_W: %.2f"
      % (min(gap), max(gap), all(2 * tie(n, t)[1] < Q for n, t in sizes), tie(25, 17)[2], tie(25, 17)[3],
         max(tie(n, t)[3] for n, t in sizes), tie(25, 17, 2)[3]))


def block(w, rows, layers, positions, tests, apart=6):
    g = apart * w - 131
    place = lambda e: e + g if 131 <= e < 262 else e - 131 if 262 <= e < 262 + g else e
    places = [place(e) for e in range(2096)]
    paired = all(place(e) % w == place(e + 131) % w and place(e + 131) // w - place(e) // w == 6 for e in range(131))
    row, mask = w + 4, 3 * w + 7
    columns = 1 + rows + 20
    d0 = columns // layers + positions - 1
    return dict(onto=sorted(places) == list(range(2096)), paired=paired, spare=w * rows - 2096, row=row, Q=mask, down=4 * w + 5 - (mask + 1),
                columns=columns, even=columns % layers == 0, d0=d0, tree=layers * (w + 5), test=tests * (d0 + 1), opened=layers * w,
                masked=5 * layers * positions, values=columns - 5)


print("3. plain", block(25, 84, 3, 21, 17))
print("   tossed", block(26, 81, 3, 11, 12))
print("   constraints %d; leaf %d; later %d; control, five rows apart: %s"
      % (355 + 1 + 4 + 70 + 128 + 16 + 10 * 127, 257 + 2 + 1 + 4, 128 + 5, block(25, 84, 3, 21, 17, 5)["paired"]))

psi, rt = pow(5, (Q - 1) // 512, Q), pow(7, (P - 1) // 512, P)
inv = lambda x: pow(x, -1, Q)
value = lambda f, x: sum(c * pow(x, i, Q) for i, c in enumerate(f)) % Q


def dual(n, t, extra=0):
    xs = list(range(1, n + 1))
    weight = []
    for x in xs:
        w = 1
        for y in xs:
            if y != x:
                w = w * y * inv(y - x) % Q
        weight.append(w)
    gamma = [rng.randrange(Q) for _ in range(n - t + extra)]
    f = [rng.randrange(Q) for _ in range(t)]
    return sum(w * x * value(gamma, x) * value(f, x) for w, x in zip(weight, xs)) % Q == 0


def limbs(n):
    xs = [rng.randrange(Q) for _ in range(n)]
    sums = [sum(x >> 44 * i & 2 ** 44 - 1 for x in xs) for i in range(3)]
    return sum(s << 44 * i for i, s in enumerate(sums)) % Q == sum(xs) % Q


print("4. psi^256 = -1 mod Q: %s; rt^256 = -1 mod P: %s; c is dual to degree below T: %s; limbs sum to the claim: %s; 255 (2^24 + 1) <= 2^32: %s; control, one more coefficient: %s"
      % (pow(psi, 256, Q) == Q - 1, pow(rt, 256, P) == P - 1, all(dual(n, t) for n, t in sizes), all(limbs(n) for n in range(4, 33)),
         255 * (2 ** 24 + 1) <= 2 ** 32, dual(25, 17, 1)))


def subsets(a, most):
    return [frozenset(b) for c in range(most + 1) for b in combinations(sorted(a), c)]


def walk(n, size, most, weight, cut=None):
    """Party 0 among n. A draw has a set Z of up to most other parties, and enters with weight(|Z|, idle members of Z)."""
    others = range(1, n)
    draw = {z: rng.randrange(-2 ** 13, 2 ** 13) for z in subsets(others, most)}
    idle = n - size
    diff = {}
    for a in range(most + 1):
        for c in range(min(a, idle) + 1):
            diff[a, c] = sum((-1) ** (c - j) * comb(c, j) * weight(a, j) for j in range(c + 1))
    term = {b: sum(diff[len(z), len(b)] * x for z, x in draw.items() if b <= z) % 2 ** 64 for b in subsets(others, min(most, idle))}
    for a in map(frozenset, combinations(others, idle)):
        true = sum(weight(len(z), len(z & a)) * x for z, x in draw.items())
        got = sum(x for b, x in term.items() if b <= a and not (cut is not None and len(b) == cut)) % 2 ** 64
        if (got + 2 ** 63) % 2 ** 64 - 2 ** 63 != true:
            return False
    return True


free = {(a, j): rng.randrange(-2 ** 30, 2 ** 30) for a in range(4) for j in range(4)}
pieces = lambda a, j: free[a, j]
groups = lambda a, j: free[a, j] if a <= 2 else (free[a, a] if j == a else 0)
print("5. walks at 7 of 10, each idle set: replicated pieces %s, %s with all signing; groups %s; control, no term of degree two: %s"
      % (walk(10, 7, 3, pieces), walk(10, 10, 3, pieces), walk(10, 7, 3, groups), walk(10, 7, 3, groups, 2)))

seeds = 1 + 4 * (64 + 64 + 1 + 64)
words = -(-(48 + 2 * 5 * 64) // 12) + 1 + 2 * 64
refused = Fraction(2 ** 132 - Q, 2 ** 132)
spare = lambda c: log2(2 * 31 * 31 * c * c * refused * refused)
setup = log2((2 + 1 + 1 + 8) * 2 ** 10 * 31) - 512
labels = "node mark level-pad tree-check session-leaf setup-leaf base run-leaf run-bits run-out".split()
added = lambda q: log2(2.0 ** (2 * q - 513) + 2.0 ** (q - 254))
print("6. unnamed strings of a session %d and one for chi; strings of a set-up over all runs, a call: %.1f; places of a leaf %d and 686, spare word a run %.1f and %.1f"
      % (seeds, setup, words, spare(words), spare(686)))
print("   tags in one reply at most %d of 127; longest label of TurboSHAKE256 %d of 32 bytes; units of Q_h 2^-256 in the added term %.3f of 4; added term at 2^128 and 2^180 calls %.1f, %.1f"
      % (2 * 31, max(len("glaze-lasting/" + x) for x in labels), 2 + 1 + 32 * 2.0 ** -256, added(128), added(180)))


def most(v):
    """The largest size of a value of Rime's sampler at the variance v."""
    j = 0
    while v > 496 * 4 ** j:
        j += 1
    return 262 * 2 ** j


def large(t, n, h, widths, wider=None):
    """The largest part of a rest from sets of over g_0 parties, in units of 2^24, over both sizes and both parts."""
    k = Key(t, n, h)
    if wider:
        k.alpha = dict(enumerate(map(Fraction, wider.split()), start=1))
    unit = lcm(*range(1, k.m + 1)) * lcm(*k.kappa.values())
    whole = all((k.weights(s)[p] * unit).denominator == 1 for s in (t, n) for p, _, _ in k.terms(s)[1] if p[0] > k.g0)
    return whole, max(sum(c * abs(k.weights(s)[p]) * unit * most(k.steps(p[0], a)) for p, c, _ in k.terms(s)[1] if p[0] > k.g0) for s in (t, n) for a in widths)


narrow, wide = (0.7, 0.45), (1.0, 0.663)
classes = [(7, 10, 2, narrow, "18.52 18.52 52.38 8.728"), (7, 10, 3, narrow, "19.78 16.22 18.13 19.47"), (13, 19, 2, narrow), (13, 19, 3, narrow),
           (17, 25, 3, narrow), (17, 25, 4, narrow), (17, 25, 5, narrow), (17, 25, 4, wide)]
parts = [large(*c) for c in classes]
top = max(x for _, x in parts)
print("7. large sets: weights are multiples of 2^24: %s; largest part 2^%.2f, under 2^31: %s; control, with the factor left in: %s"
      % (all(w for w, _ in parts), log2(top), top < 2 ** 31, top * 2 ** BITS < 2 ** 31))


def tries(p, e, a=2 ** 14):
    """Renyi divergence of order a of a geometric count with chance p (1 +- e) from the one with chance p."""
    def one(q):
        moment = q ** a * p ** (1 - a) / (1 - (1 - q) ** a * (1 - p) ** (1 - a))
        return mp.log(moment) / (a - 1)
    return max(one(p * (1 + e)), one(p * (1 - e)))


two = mp.mpf(2)
keep = mp.e ** (-mp.mpf(7) / 16)
trial, attempt = 70 * tries(keep, two ** -62.7), 3840 * tries(keep, two ** -62.7) / (1 - two ** -12) + two ** -108
room = two ** -87.3 - (70 * (two ** -95 + two ** -104 + two ** -109) + two ** -88)
print("8. counts of tries, log2: a trial %.1f, room in Lemma A4 (b) %.1f, fits: %s; an attempt on ML-DSA-87 %.1f; 2^72 attempts of nine signers, nat %.1f; control, a coin within 2^-50 fits: %s"
      % (mp.log(trial, 2), mp.log(room, 2), trial < room, mp.log(attempt, 2), mp.log(9 * two ** 72 * attempt, 2), 70 * tries(keep, two ** -50) < room))
