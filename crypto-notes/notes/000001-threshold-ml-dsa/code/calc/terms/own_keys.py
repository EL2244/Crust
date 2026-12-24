#!/usr/bin/env python3
"""Sums and tail bounds that six proof pages on Pingo and on own keys state in one sentence each.

Use: python3 own_keys.py      (from code/calc/terms; under a second)
Each line names its page and result, gives the value and the figure in the text, and asserts the figure.
Losses, masks, factors and plateaus are read from the outputs that are named where they are read.
"""
import re
from math import ceil, comb, e, exp, expm1, log, log1p, log2, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
Q, LN2 = 8380417, log(2)
QN, QP, QA, QS, QO = 2.0**64, 2.0**62, 2.0**72, 2.0**64, 2.0**60  # the caps of pingo.md, section 6, and of pingo-adaptive.md, section 2
ES = (1 + 2.0**-110) / (1 - 2.0**-110)  # the smoothing factor e_s of rime.md, which is 1 in doubles and moves no printed digit


def show(label, value, sign, figure, digits=2):
    """sign is < or > for a bound, and ~ for a figure that is the value rounded to its last digit."""
    last = 10.0 ** -len(figure.partition(".")[2])
    holds = {"<": value < float(figure), ">": value > float(figure), "~": abs(value - float(figure)) <= last / 2}[sign]
    assert holds, (label, value, sign, figure)
    print(f"   {label}: {value:.{digits}f}; text {sign} {figure}")


def rows(name, section):
    """The lines 'kind T N T' | ...' of one numbered section of an output, as (kind, T, N, T') -> cells."""
    text = (CALC / name).read_text().split(f"\n{section}. ")[1].split(f"\n{section + 1}. ")[0]
    found = re.findall(r"^ +([a-z]+) (\d+)(?: of)? (\d+),? (\d+)(?: active)? \| (.*)$", text, re.M)
    return {(k, int(t), int(n), int(a)): rest.split(" | ") for k, t, n, a, rest in found}


print("1. lower-bounds/own-keys.md, section 2: log2 of C(f, m) / C(N, m) at N = 100, m = f = 33")
show("the ratio", -log2(comb(100, 33)), "~", "-87.9")
show("the same, against the target", -log2(comb(100, 33)), ">", "-88")

print("2. pingo.md, section 6: the finer step to the published problem (ladder-lemmas.md), log2 of Q sqrt(N / 2) / 2^384")
step = (log2(comb(256, 49)) + 49 - 1) / 2 - 384
show("for each call", step, "<", "-271.8")
show("at 2^128 calls", step + 128, "<", "-143.8")
show("at 2^180 calls", step + 180, "<", "-91.8")

print("3. pingo.md, section 6: streams by a block cipher, log2, at 17 signers and pools of 2^16 attempts in up to 2^16 blocks")
T, POOL, ROUNDS, SENT, NE = 17, 2**16, 36, 326, 15  # rounds 27 + 9, bits sent for an attempt and n_E: pingo-coin.md, section 7
kept = max(QN / 3, 2 * QN / 4)  # kept sets over all pools: one for three runs, or two for four
show("keys under bit", log2(kept * POOL), "~", "79")
show("bits left of 256", 256 - log2(kept * POOL), "~", "177")
show("keys of the engine's pads, for each run, partner and round or target", log2(QN * (T - 1) * (ROUNDS + T)), "<", "74")
show("keys under early, at a proof", log2(QS * T * 2), "<", "70")
show("keys under early, in step 3", log2(QN * POOL * 2), "~", "81")
blocks = lambda bits: ceil(bits / 128)
piece = lambda m: 32 + 2 * (m + 43)  # bits of a piece of a mask, pingo.md, section 1; sizes m from Table 2
levels = 256 * (9 * 14 + 1) + 128 * ROUNDS  # nine levels of up to eight blocks, Open, and a last cipher block for each round
squares = {  # sums of n^2; streams of one kind in a run or pool count as one, which is no less
    "pads of the engine": QN * (T - 1) * (blocks(SENT * POOL + levels) ** 2 + T * 2**2),
    "fair bits and masks of the engine": kept * blocks((94 + NE + SENT) * POOL + levels) ** 2,
    "bits, at two bytes for a score": kept * blocks(16 * T * POOL) ** 2,
    "kappa, on up to C(8, 6) active sets": QN * 2 * comb(8, 6) * blocks(128 * piece(14)) ** 2,
    "early and late": QS * T * 2 * (blocks(257 * piece(9) + piece(31)) ** 2 + blocks(53 * piece(63) + 19 * 512) ** 2),
    "masks of pairs, a cipher block for each coefficient": QS * T * (T - 1) * 1280**2,
    "all others, 2^80 streams of at most 64 cipher blocks": 2.0**80 * 64**2,
}
for name, value in squares.items():
    print(f"   sum of n^2, {name}: {log2(value):.1f}")
show("the product of the factors, less 1", log2(expm1(sum(squares.values()) * 2.0**-129 * (1 + 2.0**-80))), "<", "-26")

print("4. pingo.md, section 6: one budget for the pick loops")
s = (1 - 1 / Q) ** 1536 / ES
show("2^10 times the chance that a round stops", s, ">", "0.9998", 5)
show("exponent for each attempt, against 1.5", 2 * 0.9998 * (1 - exp(-1.5)), ">", "1.5", 3)
show("log2 of the chance of the abort", -512 * 0.9998 * (1 - exp(-1.5)) / LN2, "<", "-573")
one_loop = 2**18 * log1p(-s / 2**10) / LN2
show("log2 of the chance that one loop passes 2^18 rounds", one_loop, "<", "-369")
show("log2 of the calls for each attempt, 64 a round and 64 for the pick", log2(64 * 2**11 + 64), "<", "18")
show("log2 of the calls for the fixed part of the budget", log2(64 * 2**19), "<", "26")
show("log2 of the solver's own calls at the cap", log2(2**18 * QA + 2**26), "~", "90")
work = (CALC / "margins/fixed_work.out").read_text()
for name, old, new in (("Pingo on a ramp", "-89", "-96"), ("Pingo on stock pieces", "-88", "-95")):
    plateau = float(re.search(rf"{name} \| .* \| (-[\d.]+);", work)[1])
    show(f"plateau of margins/fixed_work.out, {name}", plateau, "~", old, 1)
    show("   at 2^18 calls for an attempt in place of 2^25", plateau - 7, "~", new, 1)

print("5. pingo-adaptive.md, section 3: the sets behind Theorem 1, log2")
show("active sets at 17 of 25", log2(comb(25, 17)), "~", "20.0")
show("one served set, C(17, 8) / C(16, 8)", log2(comb(17, 8) / comb(16, 8)), "~", "0.9")

print("6. pingo-adaptive.md, Game 9: the budget on loops")
tail = log2(sum(exp(-n * n / (4 * n + 2**11)) for n in range(1, 5000))) - 512 / LN2
show("log2 of the sum over n for one kind", tail, "<", "-733")
show("the same over 2^10 kinds", tail + 10, "<", "-720")
show("log2 of the room in the term 2^-368 beside one pick loop", log2(1 - 2 ** (one_loop + 368)) - 368, ">", "-720")
show("log2 of 2^10 / p at p = 1/33", log2(33 * 2**10), "<", "16")

print("7. pingo-adaptive.md, the loss: log2 of the terms that read no call, row by row")
F = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}
tilt, proved = rows("variants/adaptive_tilt.out", 3), rows("variants/pingo_check_factor.out", 3)
PIECES = {("stock", 5, 5, 3): comb(5, 2), ("planes", 5, 7, 3): 7, ("planes", 5, 9, 3): 12}  # blocks: rime-in-turns.md, section 1


def free(row):
    """The sum as it stands and with the powers of the theorem, at the order that is best for an advantage of 2^-192."""
    f, a = F[row[1]], row[3]
    c0 = 2 ** (float(tilt[row][0].split(", ")[1]) + 0.05)
    order = sqrt(192 * LN2 / c0)
    outer = 2.0**-219 + QS * a * 2.0**-159 + QS * 2.0**-226 + QA * f * 2.0**-169.9
    inner = QA * 2.0**-350 + (QS * a + f * QO) * ES * 2.0**-159
    fix = QA * a * 2.0**-81.6 + 2.0**-60 + QS * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    post = e * (QA * 2.0**-368 + 2.0**-376) ** 0.99  # the factors of the core are under e, and its order is above 100
    return outer + inner + post, outer + exp(order * c0 + 2.0**-9) * (exp(fix) * (inner + post) ** (1 - 2.0**-14)) ** (1 - 1 / order)


sums = {row: free(row) for row in tilt}
show("largest sum before the factor", log2(max(x for x, _ in sums.values())), "<", "-89.8")
show("with the powers", log2(max(y for _, y in sums.values())), "<", "-89.7", 3)
eta = {row: float(cells[3].split(";")[0]) + 0.0005 for row, cells in proved.items()}
show("ramps, times the factor of variants/pingo_check_factor.out", log2(max(sums[r][1] * eta[r] for r in eta)), "<", "-89.7", 3)
for rate, figure in ((0.01, "-87.0"), (0.02, "-86.1")):
    coarse = {r: y * (1 + rate * (sum(comb(r[2], j) for j in range(F[r[1]] + 1)) - 1)) for r, (_, y) in sums.items() if r[0] != "ramp"}
    top = max(coarse, key=coarse.get)
    assert top == ("cover", 9, 13, 9)
    show(f"off a ramp, times the coarse bound at {rate:.0%} of keys failing (covering, 9 of 13)", log2(coarse[top]), "<", figure)
show("open images, times the number of pieces", log2(max(sums[r][1] * n for r, n in PIECES.items())), "<", "-88.6")

print("8. pingo-counts.md, section 1: the price on the core at the cap on states, in bits")
lifts = lambda a: (2**-1.77 + a * 2**-13.6 - a * 2**-9.6) / LN2
rise = lambda a: (2**-1.6 - a * 2**-9.6) / LN2
show("Theorem 4 of the lifts, rise at 3 active signers", lifts(3), "<", "0.42", 3)
show("the same at 17", lifts(17), "<", "0.40", 3)
total = {r: float(c[1].split(", ")[3]) + 0.005 + lifts(r[3]) for r, c in tilt.items()}
show("largest loss, on the last column of variants/adaptive_tilt.out", max(total.values()), "<", "1.50", 3)
show("loss at 17 of 25", total["ramp", 17, 25, 17], "<", "1.37", 3)
show("Theorem 1 for the bound and default forms, rise at 3 active signers", rise(3), "<", "0.48", 3)
show("the same at 17", rise(17), "<", "0.45", 3)
total = {r: float(c[1].split(", ")[0]) + 0.005 + rise(r[3]) + 0.01 for r, c in tilt.items()}  # 0.01 for the default form: glaze-bound-late.md, section 2
show("largest loss, on the static column of the same output", max(total.values()), "<", "1.07", 3)
show("loss at 17 of 25", total["ramp", 17, 25, 17], "<", "1.02", 3)

print("9. pingo-counts.md, Lemma 1 (c): the count of all samples")
theta, r0 = 2**-13.5, -expm1(1536 * log1p(-1 / Q))
moment = lambda p: p / (p + expm1(-theta))  # the mean of e^(theta G) for tries that are kept with chance p
show("log2 of r0", log2(r0), "<", "-12.4", 3)
show("log2 of r0 / e_s", log2(r0 / ES), ">", "-12.5", 3)
show("moment of the samples for a failed try, at the chance 2 theta", moment(2 * theta), "<", "2", 5)
show("the same at r0 / e_s", moment(r0 / ES), "<", "2", 3)
top = 2**-12.4
show("failed tries of a nonce, exponent over theta at r0 = 2^-12.4", log((1 - top) / (1 - 2 * top)) / theta, "<", "2.15", 4)
show("samples for the kept nonce, exponent over theta", log(moment((1 - top) / ES)) / theta, "<", "1.001", 4)
show("sum of the two exponents", 2.15 + 1.001, "<", "4", 3)
show("log2 of the chance of more samples", -(2**23) * theta / LN2, "<", "-1040", 1)

print("10. pingo-dealt-as-specified.md, after Theorem 1: log2, at 25 active signers and f = 12")
dealt = 2.0**-219 + QS * 25 * (2.0**-159 + 2.0**-170) + QP * 25 * 2.0**-170 + QP * 12 * 2.0**-160 + QA * 12 * 2.0**-169.9
dealt += e * (QA * 2.0**-350 + e * (QA * 2.0**-368 + 2.0**-417) ** 0.99) ** 0.99 + 2.0**-400  # the terms in the core, and that of keys
show("terms that read no call, one key", log2(dealt), "<", "-90.1")
show("the same at R = 2^64", log2(dealt) + 64, "<", "-26.1")
show("leading term for each call at R = 2^64", -222.8 + 64, "~", "-158.8", 1)

try:
    show("control", step, "<", "-271.9")
except AssertionError:
    print("control: a figure that is a tenth of a bit too low is refused")
else:
    raise SystemExit("control failed")
