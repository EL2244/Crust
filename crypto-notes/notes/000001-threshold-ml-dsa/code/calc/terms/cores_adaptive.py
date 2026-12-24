"""Margins, PRF terms and bounds on false lifts for the signers on cores (proofs/cores-adaptive.md, cores-circulant.md and cores-joined.md).

Run: python3 cores_adaptive.py
Prices are read from margins/masks.out and tables.out, ranges from variants/circulant_inputs.out, and the code 2, 6, 11 from variants/_circulant_codes.txt.
Counts of keys are those of the pages. A PRF term is a search for one key of 256 bits at 2^128 calls. All chances are log2.
"""
import json
import re
import sys
from math import comb, exp, floor, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
read = lambda name, pattern: [[float(x) for x in m.groups()] for m in re.finditer(pattern, (CALC / name).read_text())]
Q, KEY, bad = 8380417, -128, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def figure(name, value, printed, how):
    """under: the printed figure bounds the value and lies within one bit of it. about: it is the value rounded to its digits. whole: it is the value rounded down."""
    digits = len(str(printed).partition(".")[2])
    holds = dict(under=printed - 1 < value <= printed, about=round(value, digits) == printed, whole=floor(value) == printed)[how]
    check("%s: %.*f (printed: %s %s)" % (name, 3 if how == "under" and printed - value < 0.01 else 2, value, how, printed), holds)


print("1. cores-adaptive.md, section 1: margins of Mask in bits")
[[sieve]] = read("margins/masks.out", r"cells at r = 11: .*quantum sieve ([\d.]+);")
guess = log2(sum(comb(25, j) for j in range(13)))
keep = sieve - log2(3 * 2**67)
print("   Nunatak's masks lie %.2f above the key in quantum gates, and the guess at 13 of 25 takes %.1f" % (sieve, guess))
figure("Nunatak at 3 * 2^67 terms", keep, 64, "whole")
figure("after the guess", keep - guess, 40, "whole")
exact = read("margins/masks.out", r"hash left alone, (\d+) and (\d+) values: .*core, quantum ([\d.]+),.*quantum sieve ([\d.]+);")
for w, v, core, gates in exact:
    print("   exact form, %d and %d values, at 3 * 2^64 terms: quantum core-SVP %.2f, quantum gates %.2f" % (w, v, core - log2(3 * 2**64), gates - log2(3 * 2**64)))
figure("the largest in quantum core-SVP", max(x[2] for x in exact) - log2(3 * 2**64), 1.3, "under")
check("all three widths keep a margin in quantum core-SVP and none in quantum gates", len(exact) == 3 and all(x[3] < log2(3 * 2**64) < x[2] for x in exact))

print("2. cores-adaptive.md, after Theorem 2: 13 of 25, one run for pair keys, one set-up, 2^128 calls")
N, f = 25, 12
fixed, each = (N - f) * (N - f - 1) + 1, comb(N - f, 2) + N - f  # a key at each end of a pair outside U and the hidden seed; layer keys and keys k_j outside U
prf = lambda logn: log2(1 + 2**logn) + log2(comb(N, f)) + log2(fixed + each * 2**logn) + KEY
check("terms in a cell: %d for pair keys and the set-up, %d for each signing key (printed: 157 and 91)" % (fixed, each), (fixed, each) == (157, 91))
for logn, printed in ((0, -96.7), (10, -79.1), (20, -59.1)):
    figure("PRF terms under C(25,12) for 2^%d keys" % logn, prf(logn), printed, "under")
figure("the term (N + R) Q_F 2^-256 of Theorem 1 at R = 1", log2(N + 1) + KEY, -123.3, "about")
[[level]] = read("margins/tables.out", r"\| gates \| ([\d.]+) \|")
last = lambda logn: logn + log2(f + 1) + 128 + 18 - level  # P = f + 1 for one set; a call is 2^18 gates (security/margins.md, Table 1)
cross = next(x / 100 for x in range(6400) if prf(x / 100) > last(x / 100))
print("   the last term for one key: 2^146 gates against the level %.1f, times P = 13, %.1f; in turns, P = 25, %.1f" % (level, last(0), last(0) + log2(25 / 13)))
figure("log2 of the keys at which the PRF terms pass the last term, P = 13", cross, 45, "about")


def short(ends, margin=196, width=None):
    """The bound of variants/circulant_inputs.py: an attempt on 1,536 places has a false lift if the window reads a range short by s points, for each s in ends.
    An entry of c s2 is a sum of 49 values, uniform on [-4, 4] (exact integers) or from a discrete Gaussian of this width."""
    one = [1] * 9 if width is None else [exp(-x * x / (2 * width**2)) for x in range(-40, 41)]
    if (margin, width) not in short.mass:
        mass = [1]
        for _ in range(49):
            mass = [sum(mass[i - j] * one[j] for j in range(max(0, i - len(mass) + 1), min(i + 1, len(one)))) for i in range(len(mass) + len(one) - 1)]
        short.mass[margin, width] = mass
    mass = short.mass[margin, width]
    total = sum(p * max(0, s - 16 * (margin - i + len(mass) // 2)) for s in ends for i, p in enumerate(mass))
    return log2(total) - 49 * log2(sum(one)) + log2(1536 / Q)


short.mass = {}
print("3. cores-circulant.md, Table 5 and section 2: bounds on a false lift in one attempt, and ties")
cell = lambda b: -(-Q >> b)
widest = {int(b): (int(u), int(d)) for b, u, d in read("variants/circulant_inputs.out", r"cores, b = (\d+), whole margin: .*\((\d+), (\d+)\)")}
for b, one, none in ((17, -149, -49.5), (18, -158, -84), (19, -163.7, -111.9)):
    figure("cores, b = %d, one cell short" % b, short([cell(b)]), one, "under")
    figure("cores, b = %d, no range in place of %s" % (b, widest[b]), short(widest[b]), none, "under")
figure("whole ranges, no margin", short([0, 0], 0), -4.5, "under")
figure("whole ranges, margin 173", short([0, 0], 173), -102, "under")
code = next(c for c in map(json.loads, (CALC / "variants/_circulant_codes.txt").read_text().splitlines()) if c["name"] == "25,12:2,6,11b")
weight = [1] * code["t"]
for i, j, *_ in code["steps"]:
    weight.append(weight[i] + weight[j])  # plus signs and no shift, so weights add
weights = [weight[o] for o in code["outs"]]
upper = lambda w, b: (w - 1) * cell(b) + w  # kappa+ of section 4; kappa- is w
check("the code 2, 6, 11 among 25 has lines of weight %d and %d" % tuple(weights), max(weights) == 19 and all(s[3:] == [1, 0] for s in code["steps"]))
lack = (cell(15), upper(3, 15), upper(19, 16), upper(19, 15))
for s, printed in zip(lack[:3], (-116, -89, -14.7), strict=True):  # Table C does not admit the fourth at this margin
    figure("the rounding, margin 196, one end short by %d points" % s, short([s]), printed, "under")
for s, printed in zip(lack, (-31.7, -25, -3.6, -1)):  # s2 of width 2.714: proofs/capped-window.md, section 3
    figure("the rounding, margin 119, one end short by %d points" % s, short([s, 0], 119, 2.714), printed, "under")
figure("the rounding, margin 119, whole ranges", short([0, 0], 119, 2.714), -38, "about")
lines = [weights[i // code["M"] % 2] for i in range(1536)]  # whole groups, then the heavier output first
passes = lambda b, m: 2 ** sum(log2(1 - (upper(w, b) + w + 32 * m) / Q) for w in lines)
cut = upper(19, 15) + 19 + 32 * 119
check("Table C admits it at b = 15 and margin 119: ranges and margins %d < 16,000, p = %.3f" % (cut, passes(15, 119)), cut < 16000 and passes(15, 119) >= 0.2)
check("control: at b = 15 the margins 166, 190 and 196 give p = %.3f, %.3f and %.3f, under 1/5" % tuple(passes(15, m) for m in (166, 190, 196)), passes(15, 166) < 0.2)
figure("section 2, ties of 31 dealers with 2^20 numbers each (Table A), inside the cap 2^28", log2(31 * 2**20), 25, "under")

print("4. cores-joined.md, rungs and size: terms for F and ML-KEM among 25, 2^62 batches, 2^128 calls")
figure("F as an oracle, Nunatak, a = 4 (nunatak-cores-lifts.md, Lemma 1)", log2(4) + KEY, -126, "about")
figure("F as an oracle, exact form, a = 5 + 25 at one key generation", log2(5 + N) + KEY, -123, "about")
figure("%d pair keys, and as many terms of IND-CCA" % (N * (N - 1)), log2(N * (N - 1)) + KEY, -118.8, "about")
figure("%d layer keys" % comb(N, 2), log2(comb(N, 2)) + KEY, -119.8, "about")
figure("keys of a hand-off, one signer", 62 + KEY, -66, "about")
figure("failures of ML-KEM-1024, 600 times 2^-174.8 (FIPS 203)", log2(600) - 174.8, -165, "under")
check("control: a figure one tenth of a bit lower is not met for one key after Theorem 2", not prf(0) <= -96.8)
sys.exit(1 if bad else 0)
