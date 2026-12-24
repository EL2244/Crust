#!/usr/bin/env python3
"""Small figures of proofs/moulin-majority.md and proofs/moulin-lighter-layer.md, from figures that other outputs, Lean and the pages give.

Run, from code/calc/terms: python3 moulin_helped.py   (under a second; needs mpmath)

No attack is priced here. Levels, reserves and multiples are read from margins/tables.out and methods/moulin_kept_sums.out.
Each line prints a figure and tests it against the figure on the page.
"""
import re
from pathlib import Path

import mpmath as mp

mp.mp.dps = 60
CALC = Path(__file__).resolve().parent.parent
NOTE = CALC.parent.parent
two = mp.mpf(2)
lg = lambda x: float(mp.log(x, 2))
failed = []


def want(name, value, printed, digits=1):
    """The value, rounded as on the page, must be the printed figure."""
    good = f"{value:.{digits}f}" == f"{printed:.{digits}f}"
    print(f"  {'pass' if good else 'FAIL'}: {name}: {value:.2f}, printed {printed:.{digits}f}")
    if not good:
        failed.append(name)


def holds(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


def row(table, start):
    """The cells of a row of a table in margins/tables.out."""
    part = (CALC / "margins/tables.out").read_text().split(f"### {table}\n")[1].split("\n### ")[0]
    return [c.strip().replace("\u2212", "-") for c in next(x for x in part.splitlines() if x.startswith(f"| {start} |")).split("|")[2:-1]]


print("1. proofs/moulin-lighter-layer.md, after Table 2: the reach of Theorem 2 in signatures")
lists = 24  # lists that a block serves, section 3 of the page
rate = mp.mpf(re.search(r"\| ML-DSA-65, \$.f \\ge 8.\$ \| \d+ \| ([\d.]+) \|", (NOTE / "benchmarks/designs/moulin-quorum.md").read_text()).group(1))
inst = (NOTE / "machine/quorum-65/lean/Model/LF/Inst.lean").read_text()
b, rho, rv = map(int, re.search(r"., (\d+), 7 / \(10 \* 2 \^ \d+\), 1 \+ (\d+) / \(10 \* 2 \^ 59\),\s+1 \+ 1 / 2 \^ 81, 1 / 2 \^ 1000, 1 \+ 1 / 2 \^ 19, 2 \^ (\d+)", inst).groups())
root = lambda Q: mp.exp((mp.log1p(two**-19) + rv * mp.log(2) + Q * (32 * (b + 1) * mp.log1p(two**-81) + mp.log1p(mp.mpf(rho) / 10 / two**59))) / (b + 1))
print(f"  inputs: {lists} lists a block, measured yield {float(rate):.2f}, order {b + 1}, rho = {rho / 10} * 2^-59, R_V = 2^{rv}")
want("part (b), log2 of signatures at most", lg(lists * two**59), 63.6)
want("part (b), log2 of signatures at the yield", lg(rate * two**59), 63.3)
want("log2 of Q for 2^64 signatures", lg(two**64 / rate), 59.7)
holds("this Q is within the 2^61 of Theorem 2", two**64 / rate <= two**61)
want("part (a), C^(1/a) at this Q, rounded up", float(mp.ceil(100 * root(two**64 / rate)) / 100), 1.60, 2)
want("control, C^(1/a) at Q = 2^59 as in Table 2, rounded up", float(mp.ceil(100 * root(two**59)) / 100), 1.35, 2)

print("2. proofs/moulin-majority.md, section 4: two messages with one mu under quantum queries (Gains.quantum, collide at k = 1), at 2^90 messages")
n0 = 2**10 * (two**90 + 2)
collide = lambda Q, D, Qc: (2 * mp.sqrt(2 * (D + Qc) * (Q + Qc)) + n0) ** 2 * (Q + Qc + n0) / two**512
want("log2 at Q = D = 2^128", lg(collide(two**128, two**128, 0)), -125, 0)
want("log2 at Q = 2^180, D = 2^32", lg(collide(two**180, two**32, 0)), -117, 0)
want("log2 of the queries in full depth at which it reaches 1", float(mp.findroot(lambda x: mp.log(collide(two**x, two**x, 0)), 170)), 170, 0)
want("log2 of the classical queries at which it reaches 1", float(mp.findroot(lambda x: mp.log(collide(0, 0, two**x)), 170)), 170, 0)

print("3. proofs/moulin-majority.md, sections 6 and 10: the work of the solvers")
stock, moulin = (float(row("Counted", x)[2]) for x in ("ML-DSA-65, its own proof", "Majority Moulin, plain, packed or helped"))
kept = float(re.search(r"an end and all blocks, largest: .*, ([\d.]+)\n", (CALC / "methods/moulin_kept_sums.out").read_text()).group(1))
print(f"  inputs: multiples {stock} (the proof of ML-DSA-65), {moulin} and, with kept states, {kept}")
want("section 6, bits of the least multiple", lg(moulin), 3.3)
want("section 6, bits of the largest multiple", lg(kept), 4.5)
want("section 10, bits that the proof of ML-DSA-65 pays", lg(stock), 2.4)
want("section 10, bits beyond it", lg(moulin / stock), 0.9)
want("section 10, log2 of encapsulation keys, 25 at each of 2^22 resharings", lg(25 * two**22), 26.6)

print("4. proofs/moulin-majority.md, section 11: signing keys of hosts, and a pre-hash")
keys = 3 * 25  # machine, operator and application for each line
before = two**0.5  # the 0.5 bit of the rows of section 10, on the same problems
want("log2 of keys, new at each of 2^15 resharings", lg(keys * two**15), 21.2)
want("bits with ML-DSA-65 keys, one committee", lg(keys + before), 6, 0)
want("bits with ML-DSA-65 keys, new keys at each resharing", lg(keys * two**15 + before), 21, 0)
reserve = min(float(x) for x in row("Reserves", "ML-DSA-87"))
want("least reserve of ML-DSA-87", reserve, 30.5)
holds("it passes both counts", reserve > lg(keys * two**15))
want("log2 of collisions of a pre-hash of 384 bits at 2^180 calls", lg(two**360 / two**385), -25, 0)
want("reserve of collisions on 384 bits at depth 2^64", float(row("Reserves", "collisions on 384 bits")[-1]), -5.4)
want("barred operators that hold the key at 17 of 25 beside 8 cheaters", 25 - 17 + 1 - 8, 1, 0)

print("5. proofs/moulin-majority.md, seeds ground against known salts: Keccak permutations of a cheater")
# The lengths n_0 of the two chains are those that moulin/majority-audit-grind.py takes from the appendix on bytes. A value reads 16 bytes for each of n_0 + 1 weights, and cSHAKE256 gives 136 bytes a permutation.
chains = {int(f): (int(u), int(v)) for f, u, v in re.findall(r"(\d+): \((\d+), \d+ << \d+, (\d+), \d+ << \d+\)", (CALC / "moulin/majority-audit-grind.py").read_text())}
grind = (CALC / "moulin/majority-audit-grind.out").read_text()
for t, n, K, printed in ((3, 5, 32, 48), (17, 25, 4, 37), (67, 100, 4, 22)):
    u, v = chains[(t - 1) // 2]
    size = 16 * (1280 * (u + 1) + 1536 * (v + 1))
    tries = int(re.search(rf"{t} of {n}, unpacked: seeds under the layer 2\^(\d+) and 2\^(\d+);", grind).group(1 if K == 32 else 2))
    print(f"  {t} of {n}, K = {K}: {size} bytes a dither, 2^{tries} tries for each of {K} audited pairs")
    want("log2 of permutations for one try", lg(mp.mpf(size) / 136), 12.7)
    want("log2 of permutations in all", tries + lg(K * mp.mpf(size) / 136), printed, 0)

if failed:
    raise SystemExit("a check failed")
