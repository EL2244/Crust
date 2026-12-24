#!/usr/bin/env python3
"""Two counts for proofs/glaze-renewal.md on the rows of its section 8: the work and the draws of the embedding (under Lemma R3), and the number of honest signers at which each bound is worst (under the theorem of section 7).
Run: python3 renewal_counts.py   (from code/calc/variants; needs numpy, scipy, numba and mpmath; about a minute)

Part 1 takes the worst case, in which no place is read. The reduction draws a normal value and its rounding for each coefficient of an inner copy, and r_i, the looks and one integer beside them. The sums of Lemma R1 (b) are drawn
when a set first signs, so they count among the steps for a set, where it adds up the copies of each signer's rest and draws T + 1 values for each coefficient. A further column draws them for all sets of T at once. A vector of 3,840 values costs 3,840 times the bound 2^-92.43 of lean/Rime/Proof/Figures/Samp.lean (one_value), and 2^-118.1 for a failed draw. This bound asks for a variance in its range and
for all fair bits, counted as in renewal_budget.py on the strings of 952 bytes of specs/glaze-groups.md. Part 2 reads the rows of _renewal_rows.json, and Lambda_s and Lambda_z from renewal_rows.out.
The tails are Chernoff bounds on the grid of _glaze_joined.py, which ends at 480. For the terms K < -40 the least value often lies at this end, so the count at which their bound is largest depends on the grid.
Controls: the copies are those of renewal_rows.out; strings of 680 bytes do not hold the fair bits; row 407 returns the bits that renewal_budget.out adds on row 143, which has its key; the mass G of the tossed proof, which more honest signers raise, is largest at the most.
"""
import importlib
import re
import sys
from pathlib import Path

import glaze_joined_rows as rows
import glaze_tossed_sizes as tossed
from _renewal_rows import *

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
ladder = importlib.import_module("sampler").ladder
VALUES, VECTOR, found, ok = 3840, 3840 * 2.0 ** -92.43 + 2.0 ** -118.1, load(), True
text = {name: Path(__file__).with_name(name).read_text() for name in ("renewal_rows.out", "renewal_budget.out")}
part = lambda a: text["renewal_rows.out"].split("\n%d. " % a)[1].split("\n%d. " % (a + 1))[0].splitlines()[1:]
stored = {int(x.split()[1]): int(x.split("|")[-1].split(";")[0]) for x in part(2)}
spent = {int(x.split()[1]): [float(y) for y in x.split("|")[-2].split(";")] for x in part(3)}
fits = lambda v1, v2, size=952: 3057 + 28 * sum(ladder(v1, 1)) + 32 * sum(ladder(v2, 1)) <= 8 * size


def check(good, line):
    global ok
    ok = ok and bool(good)
    print(("ok    " if good else "FAIL  ") + line, flush=True)


print("1. A vector costs 2^%.2f. T of N, h | inner copies; dithers and parts | copies in a rest of T signers | log2: draws for a generation; with the sums of all sets; steps for a set, at the worst size; price of all exact draws | largest variance, in squared steps" % log2(VECTOR))
for t, n, h in sorted({(r.t, r.n, r.h) for r in found.values()}, key=lambda c: (c[1], c[2])):
    mine = [r for r in found.values() if (r.t, r.n, r.h) == (t, n, h)]
    k = mine[0].key
    inner, rests = sum(comb(n, z) * k.omega[z] for z in k.alpha), n * comb(n - 1, t - 1) + n
    draws, steps = VALUES * (2 * inner + n + 4), max(VALUES * (s * (sum(x[1] for x in k.terms(s)[1]) + 1) + 1) for s in range(t, n + 1))
    step = DITHER * 4 ** GRID * (math.lcm(2520, *range(1, k.m + 1)) // 2520) ** 2
    wide = [[r.key.steps(z, a / 1000) for a in r.rho] for r in mine for z in k.alpha] + [[step] * 2, [k.m ** 2 * 8 * 4 ** GRID] * 2]
    top = max(map(max, wide))
    check(all(stored[r.no] == inner for r in mine) and all(fits(*v) for v in wide) and top <= 496 * 4 ** 12 and not fits(top, top, 680),
          "%d of %d, %d | %d; %d | %d | %.2f; %.2f; %.2f; %.2f | %.3g" % (t, n, h, inner, rests, k.counts()[1], log2(draws), log2(draws + VALUES * comb(n, t) * (t + 1)), log2(steps), log2((inner + rests) * VECTOR), top))

print("2. row | honest signers from, to | the count at which a bound is largest: Z; the tail of the totals; the terms K < -40; the ratio for f_3; control, G | log2 of the terms K < -40 at the fewest and at their worst | bits that signers past N - T + 1 add to the loss")
alone = lambda r, h: type("Alone", (type(r),), dict(__slots__=(), honest=property(lambda s: range(h, h + 1))))(*r)
added, deep = {}, []
for r in found.values():
    b, level, hs = row_budget(r), r.level / 1000, list(r.honest)
    tails, worst = [b.tails(level, r.chain, h) for h in hs], lambda v: hs[int(np.argmax(v))]
    at = [worst([sum(b.parts(level, r.chain, h)) for h in hs]), worst([x[0] for x in tails]), worst([x[1] for x in tails]), worst([-rows.third_part(alone(r, h)) for h in hs]), worst([tossed.mass(r, h) for h in hs])]
    more = hs[-1] - min(r.signers, r.m)
    added[r.no] = (sum(spent[r.no]) * more / hs[-1] + 3 * 2.0 ** -13 * more) / LN2  # both sums grow with h, but for under 2^-14 nat, and so does the term 3 2^-13 h of the loss
    deep.append(max(x[1] for x in tails))
    check(at[0] == at[1] == at[3] == hs[0] and at[4] == hs[-1] and max(x[1] for x in tails) < -240,
          "%d %s | %d, %d | %s | %.0f; %.0f | %.3f" % (r.no, r.name, hs[0], hs[-1], "; ".join(map(str, at)), tails[0][1], max(x[1] for x in tails), added[r.no]))
span = lambda s: "%.3f to %.3f" % (lambda v: (min(v), max(v)))([added[r.no] for r in found.values() if s(r)])
print("   bits added by signers past N - T + 1 where T sign: %s; where 21 sign: %s; where all 25 sign: %s. The terms K < -40 lie under 2^%.0f on all rows and at all counts"
      % (span(lambda r: r.signers == r.t), span(lambda r: r.signers == 21), span(lambda r: r.signers == 25), math.ceil(max(deep))))
old = float(re.search(r"143 \|(?:[^|]*\|){3}([^|]*)\|", text["renewal_budget.out"]).group(1))
check(abs(added[407] - old) < 0.001, "control: row 407 adds %.3f, and row 143 %.3f" % (added[407], old))
print("all checks and controls hold" if ok else "A CHECK FAILS")
raise SystemExit(not ok)
