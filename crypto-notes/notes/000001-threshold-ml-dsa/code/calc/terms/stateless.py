#!/usr/bin/env python3
"""Labels, plateaus and bytes of the stateless signers that their pages print beside the outputs of other scripts.

Run: python3 stateless.py
It serves proofs/stateless.md (sections 4, 6 and 7), stateless-engine.md, stateless-four.md and ideas/test-opened/stateless.md.
Counts come from ../variants/stateless_costs.py and four_schedule_costs.out, steps from ../methods/counted_factors.out, and prices
and levels from the outputs in ../margins, so figures in bits are estimates. Errors and plateaus round up as in security/margins.md.
"""
import io
import re
import runpy
import sys
from contextlib import redirect_stdout
from math import ceil, comb, log2
from pathlib import Path

CALC = Path(__file__).parents[1]
read = lambda name: (CALC / name).read_text()
find = lambda pattern, name: [float(x) for x in re.search(pattern, read(name), re.M).groups()]
with redirect_stdout(io.StringIO()):
    costs = runpy.run_path(str(CALC / "variants/stateless_costs.py"))
circuit, chance, levels, attempt, signature = (costs[x] for x in ("circuit", "chance", "levels", "attempt", "signature"))
Q, K = costs["Q"], costs["K"]
SIZES = (4, 7, 10, 13)

# security/margins.md: log2 gates of a call of SHA-3, of AES and of a step (Tables 1 and 12), and a quantum search at 2^(k + 29) / depth.
HASH, AES, STEP, SEARCH = 18, 15, log2(72), 29
MESSAGES, ATTEMPTS = 64, 74  # 1,024 attempts for each message
TABLES, N = "margins/tables.out", r"([\d.]+)"
stock = find(rf"^\| gates \| {N} ", TABLES)[0]
strong = {depth: find(rf"^\| q{depth} \| [\d.]+ \| {N} ", TABLES)[0] for depth in (40, 64)}
gates = lambda row: find(rf"^\| {row} \| [^|]*unknowns[^|]*\| [\d.]+ \| [\d.]+ \| [\d.]+ \| {N} ", TABLES)[0]
price = {"key": find(rf"^\| ML-DSA-65, MLWE (?:\| [\d.]+ ){{5}}\| {N} ", TABLES)[0], 7: gates("Stateless signer's masks, seven parties"), 13: gates("Gyre's masks")}
price[10] = price["key"] + find(rf"N = 10, 9 and 18 values: .* gates {N}", "margins/masks.out")[0]
worst, mean = find(rf"steps 2\^{N} at worst and 2\^{N} in the mean", "methods/counted_factors.out")  # at 2^64 attempts
tried, counted = find(rf"2\^{N} attempts, 2\^{N} steps at worst", "methods/counted_factors.out")  # at 2^64 signatures

up = lambda x: ceil(x - 0.05)
add = lambda *bits: log2(sum(2.0 ** b for b in bits))
held = True


def meet(label, values, printed, rule=round, digits=1, source="page"):
    """Prints the values, and whether the rule turns them into the figures of the page."""
    global held
    good = [rule(x) for x in values] == printed
    held &= good
    print("ok  " if good else "MISSED", label + ":", ", ".join(f"{x:.{digits}f}" for x in values), f"| {source}:", ", ".join(map(str, printed)))


def control(label, fails):
    global held
    held &= fails
    print("ok  " if fails else "A CONTROL FAILED", "control:", label)


tenth = lambda x: round(x, 1)
two = lambda x: float(f"{x:.2g}")  # two digits


def wide(n):
    """Labels in K under the hidden seed: the masks of each prover's three proofs, and three vanishing masks in each check for a corrupt prover."""
    f = (n - 1) // 3
    return n * sum(2 * levels(terms, (2 * f + 1) / n) + 4 for terms in circuit(n)["terms"]) + 9 * f


def labels(n):
    """All labels of one attempt on the true view: inputs and masks, f for the zero of each product, and those in K."""
    return circuit(n)["draws"] + (n - 1) // 3 * circuit(n)["products"] + wide(n)


print("1. stateless.md, section 4: F from AES-256 under a key for each label, at 2^74 attempts, N = 4 and 13")
ends = (4, 13)
meet("log2 of the labels of an attempt", [log2(labels(n)) for n in ends], [17.8, 19.4], tenth)
meet("labels in K", [wide(n) for n in ends], [401, 1336], digits=0)
meet("bits under a stock key, each key a target", [stock - (256 + AES - ATTEMPTS - log2(labels(n))) for n in ends], [25, 26])
meet("bits under a stock key, keys of labels in K alone", [stock - (256 + AES - ATTEMPTS - log2(wide(n))) for n in ends], [15, 17])
meet("two equal keys, log2", [2 * (ATTEMPTS + log2(labels(n))) - 257 for n in ends], [-73, -70], up)
blocks = ceil(16 * log2(Q) / 128)
meet("blocks of a value in K", [blocks], [3], digits=0)
meet("square terms of the labels in K, log2", [log2(comb(blocks, 2) * wide(n)) + ATTEMPTS - 128 for n in ends], [-43, -42], up, 2)
for n in (4, 7):  # a party reads each label under each of its seeds; only vanishing masks go otherwise
    f = (n - 1) // 3
    drawn = find(rf"N = {n}, 0 silent: .* each party draws {N}", "variants/stateless_gyre_counts.out")[0]
    count = lambda m: comb(n - 1, f) * (labels(m) + 15 * wide(m) - 16 * 9 * ((m - 1) // 3)) + 16 * 9 * comb(n - 2, f - 1) * (n - 1)
    meet(f"the labels give the stream values of the run at N = {n}", [count(n)], [round(drawn)], digits=0, source="stateless_gyre_counts.out")
    control(f"the labels of N = {11 - n} do not", count(11 - n) != drawn)

print("2. stateless.md, section 4: fixed work of a solver for the masks, and the plateau over 2^74 terms")
cap, coins = counted + STEP, mean + tried - MESSAGES + STEP
meet("attempts that run the coin, for a message", [1 / chance(7)], [5.4], tenth, 2)
meet("log2 gates, coins at their cap and at their mean", [cap, coins], [128, 110])
meet("plateau at the cap: the key's instance, own widths at N = 7, 10, 13", [ATTEMPTS + cap - price[x] for x in ("key", 7, 10, 13)], [-2, -37, -12, -86], up, 2)
known = {n: ATTEMPTS + log2(labels(n) * (comb(n, (n - 1) // 3) - 1)) + HASH for n in (7, 10)}
meet("log2 gates for the streams of the known seeds, N = 7 and 10", list(known.values()), [115, 118])
meet("plateau with these streams and mean coins, the key's instance", [ATTEMPTS + add(coins, t) - price["key"] for t in known.values()], [-14, -12], up, 2)
meet("the same rule on Gyre's masks, 2^66.4 terms on MLWE-65 and at their own width", [tried + cap - price[x] for x in ("key", 13)], [-9, -93], up, 2, "margins.md, Table 12")

print("3. stateless-engine.md: the same with a coin at each of 2^74 attempts")
each = [steps + ATTEMPTS - 64 + STEP for steps in (mean, worst)]
meet("log2 gates on average and at worst", each, [118, 135])
meet("plateau on the key's instance, on average", [ATTEMPTS + each[0] - price["key"]], [-11], up, 2)
meet("the same at worst", [ATTEMPTS + each[1] - price["key"]], ["above 1"], lambda x: "above 1" if x > 0 else "under 1", 2)
meet("plateau at the masks' own width for seven parties", [ATTEMPTS + t - price[7] for t in each], [-47, -29], up, 2)

print("4. stateless.md, section 6, and ideas/test-opened/stateless.md: MB for a signature in calm, one attempt at a time, N = 4, 7, 10, 13")
down = {n: attempt(n, n)[1] / chance(n) / 1e6 for n in SIZES}
meet("a party receives, N = 4 and 13", [down[n] for n in ends], [2.1, 3.0], tenth, 2)
meet("the coordinator sends", [(n - 1) * down[n] for n in SIZES], [6.2, 14, 23, 36], two, 2)
meet("the coordinator receives", [(n - 1) * signature(n, n, 1) / 1e6 for n in SIZES], [4.5, 8.7, 13, 19], two, 2)


def opened(n):
    """Values that open in each round of section 2. Checks add none to the view, and round 17 is followed by one request."""
    c, early = circuit(n), 2 * (costs["SLOTS_Y"] + costs["SLOTS_W"]) + 10 * costs["SLOTS_W"]
    first, second, _ = c["terms"]
    return {1: first - early, 2: early, 5: second, 8: 2 * K, 9: 5 * K, 10: 2 * K, 11: 2 * K, 12: K, 13: 308, 16: 308}


# A value of round r comes first in request r + 1, and again in requests r + 2 to 18. Proofs and lists lie behind cookies.
again = [sum((17 - r) * v for r, v in opened(n).items()) * 23 / 8 / chance(n) / 1e6 for n in SIZES]
meet("a party with no memory receives more", again, [27, 27, 27, 30])
meet("values of these rounds beside the products", [sum(opened(n).values()) - circuit(n)["products"] for n in SIZES], [K + 308] * 4, digits=0, source="D and w1")

print("5. stateless.md, section 7: N = 4 between the instances on (135, 9) and (252, 18) values")
gaps = find(rf"135 and 9 values: .* gates {N};", "margins/masks.out") + find(rf"^  gates: [\d.]+; [\d.]+; {N};", "margins/stateless_masks.out")
meet("bits above the key's instance", gaps, [37, 66])
meet("bits under a stock key at 2^74 terms", [ATTEMPTS - g for g in gaps], [37, 8])

print("6. ideas/test-opened/stateless.md: the term Q_G ((2/q)^9 + 2^-189) of stateless-seven.md, Theorem 1, as a quantum search")
link = -add(9 * log2(2 / Q), -189)
meet("level at depths 2^40 and 2^64", [link + SEARCH - d for d in strong], [178, 154])
meet("bits under the strong form of a stock key", [strong[d] - (link + SEARCH - d) for d in strong], [12, 35])

print("7. stateless-four.md")
rows = read("variants/four_schedule_costs.out").split("\nthe specification\n")[1]
roles = [sum(map(float, re.search(rf"^  {row} +D {N}, E1 {N}, E2 {N} kB", rows, re.M).groups())) for row in ("1; 2", "2; 4")]
meet("Table 2: kB for one signing in each role, first and third schedule", roles, [291, 429])
gap = find(rf"^  core-SVP: [\d.]+; [\d.]+; {N};", "margins/stateless_masks.out")[0]
meet("the least cap at which 4^cap times 4 * 128 terms passes the gap in core-SVP", [next(c for c in range(99) if log2(4 ** c * 4 * 128) > gap)], [31], digits=0)
sys.exit(0 if held else 1)
