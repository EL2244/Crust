#!/usr/bin/env python3
"""The figures around Table 1 of proofs/graupel-masked.md, section 2: the spike, the price of cut draws, and cheaters that the table does not count.
Run: python3 graupel_masked_judges.py   (from code/calc/variants; needs mpmath; a few seconds)

All noise is normal on the real line, as in that section. The widths come from graupel/spec_numbers.out, the count of sent values from
graupel/proof-numbers.out, and the spike gamma_1 - beta from FIPS 204. A group of f cheaters escapes if f times the chance of a strike
is at most 1/2. In parts 1 to 3 an honest draw has variance sigma^2 / n_h, as in rows 1 to 4 of the table, and the cut at 11 is that of
row 4. A judge that strikes an honest signer with chance eps strikes a draw from the tail beyond a with chance at most eps / tail(a), and
the judge that strikes the largest draws meets min(1, eps / tail(a)), so at this variance the counts for tail draws are the least ones.
Part 4 takes the factor 2.01 of thin noise, the bound and the margin (5 and 7 deviations), and the point
-80,000 from lean/Graupel/Masked/Judge/Statement.lean, whose ClaimTable also has row 3.
"""
import random
import re
from pathlib import Path

from mpmath import erfc, findroot, log, log1p, mp, mpf, sqrt

mp.dps = 60
GRAUPEL = Path(__file__).resolve().parents[1] / "graupel"
spec, proof = (GRAUPEL / "spec_numbers.out").read_text(), (GRAUPEL / "proof-numbers.out").read_text()
SIGMA = mpf(re.search(r"deviation for y (\S+)", spec)[1])
SIGMA_X = mpf(re.search(r"deviations of kappa x (\S+)", spec)[1])
SENT = 2 ** mpf(re.search(r"^draws: 2\^(\S+)", proof, re.M)[1])
EDGE = 2 ** 19 - 196
HONEST = (("1", lambda f: 1), ("f + 1", lambda f: f + 1), ("2f + 1", lambda f: 2 * f + 1))

tail = lambda x: erfc(x / sqrt(2)) / 2
inverse = lambda eps: findroot(lambda x: log(tail(x)) - log(eps), sqrt(-2 * log(eps)))
least = lambda escapes: next(f for f in range(1, 5000) if escapes(f))
share = lambda spike, f, n: spike * sqrt(n) / f  # one of f equal shares of a spike of so many widths, in deviations of an honest draw
struck = lambda eps, spike, f, n: min(1, eps / tail(share(spike, f, n)))
checks = []


def check(name, holds):
    checks.append(holds)
    print("   %s: %s" % (name, "holds" if holds else "FAILED"))


print("1. The spike is %.2f widths of the dither, and the nonce is %.2f of them wide" % (EDGE / SIGMA, SIGMA_X / SIGMA))
cost = {cut: -SENT * log1p(-2 * tail(cut)) for cut in (11, 10)}
print("   draws cut at 11 deviations cost 2^%.1f in the logarithm of the ratio, over 2^%.1f sent values; control, a cut at 10: 2^%.1f"
      % (log(cost[11], 2), log(SENT, 2), log(cost[10], 2)))
check("the cut at 11 costs under a hundredth of a nat, and the cut at 10 over one", cost[11] < 0.01 and cost[10] > 1)

print("2. A judge that sees the draw, eps = 2^-128: n_h | least f for a share added to an honest draw (row 3) | for a draw from the tail | f times the chance there; at f - 1")
eps, spike, row = mpf(2) ** -128, EDGE / SIGMA, []
level = inverse(eps)
for name, n in HONEST:
    row.append(least(lambda f: f * tail(level - share(spike, f, n(f))) <= 0.5))
    group = lambda f: f * struck(eps, spike, f, n(f))
    drawn = least(lambda f: group(f) <= 0.5)
    print("   %s | %d | %d | %s; %s" % (name, row[-1], drawn, mp.nstr(group(drawn), 2), mp.nstr(group(drawn - 1), 2)))
check("row 3 is that of ClaimTable", row == [6, 39, 80])
rng, small, n, count = random.Random(1), mpf(2) ** -10, 2, 400000
draws = [rng.gauss(0, 1 / n ** 0.5) for _ in range(count)]  # in widths, at n_h = 2
top = float(inverse(small)) / n ** 0.5
print("   sampled, a spike of 4 widths, eps = 2^-10, n_h = 2, the judge of the largest draws: it strikes %d of %d honest draws, for %.0f" % (sum(x > top for x in draws), count, small * count))
for f, part in ((2, 1), (3, 1), (3, 0.5)):
    kept = [x for x in draws if x >= part * float(share(4, f, n)) / n ** 0.5]
    hit, due = sum(x > top for x in kept), float(struck(small, 4, f, n))
    reach, near = f * min(kept) >= 4, abs(hit - due * len(kept)) < 4 * (due * len(kept)) ** 0.5
    print("   %sf = %d: %d of %d tail draws struck, for %.0f; f of them reach the spike: %s" % ("" if part == 1 else "control, a tail from half the share, ", f, hit, len(kept), due * len(kept), reach))
    checks.append(reach and near if part == 1 else not reach and not near)
check("the sample meets the formula, and the control misses it", all(checks[-3:]))

print("3. A share taken off the own blind meets the nonce alone: eps | chance of a strike on one signer with the whole spike | least f | control, a judge that sees the dither")
alone = {}
for bits in (128, 20):
    level = inverse(mpf(2) ** -bits)
    alone[bits] = tail(level - EDGE / SIGMA_X), tail(level - EDGE / SIGMA)
    print("   2^-%d | %s | %d | %s" % (bits, mp.nstr(alone[bits][0], 2), least(lambda f: f * tail(level - EDGE / (f * SIGMA_X)) <= 0.5), mp.nstr(alone[bits][1], 2)))
check("one signer escapes at 2^-128, and not under the control", alone[128][0] <= 0.5 < alone[128][1])

print("4. Five of five sign, so n_h = 1 and f_S = 0. Under a bit coin each cheater takes twice the bound for its noise, and minus the bound for its blind")
thin = mpf("2.01") * SIGMA ** 2
sigma_h = sqrt(SIGMA_X ** 2 + (5 - 0) * thin)  # the table's deviation, at V - f_S
margin = 7 * sigma_h
bound = 5 * sqrt(2 * thin) + thin / sigma_h ** 2 * margin  # at a seen value past the margin, where the coin is a bit
part = lambda f: sqrt(SIGMA_X ** 2 + (5 - f) * thin)  # the nonce and the noise of the signers that are honest
passes = {f: tail((max(EDGE, margin) - 2 * f * bound) / part(f)) for f in (4, 3)}
print("   bound %.0f, margin %.0f; four cheaters spoil the attempt and pass beside an honest part from %.0f on, %.1f%% of attempts"
      " (from -80,000 on, %.1f%%); control, three cheaters: %.1f%%"
      % (bound, margin, max(EDGE, margin) - 8 * bound, 100 * passes[4], 100 * tail(-80000 / part(4)), 100 * passes[3]))
check("four pass in most attempts, and three in under half", passes[4] > 0.5 > passes[3])
raise SystemExit(not all(checks))
