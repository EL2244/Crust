#!/usr/bin/env python3
"""The work of the reduction for Gyre under adaptive corruption, as Lean writes it: the linear system that it solves at each fall, and its answers to reads of pads.

Run: python3 adaptive-gyre-elimination.py
Serves proofs/adaptive-gyre.md, section 2 (In Lean), and the comment on least in lean/Gyre/Adaptive/Statement.lean.
A batch of B attempts gives m B equations, one for each value that opens after the lock, in n B unknowns, one for each row of each dealer.
Plain elimination takes about (m B)^2 n B field operations, so m^2 n B^2 for each attempt. The work takes m at its mean, and the last pair at its largest.
A read of a pad with a fallen end runs the batch's program at the transcript that the read names, twice for each fall (shift). A run is counted up to the second fold,
with powers of the challenge, weights and earlier folds stored. The falls that move one pad follow each other, so their sum needs two sets of coins.
This is a count by formula, and no claim in Lean counts these steps. The program fails if a page gives the work of the elimination and leaves out the reads.
The lengths of tapes, the opened values and the pass rates are those of gyre/engine.py (specs/gyre.md, A.5, A.7 and A.9). The band counts at its cap.
"""
import ast
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

tree = ast.parse((Path(__file__).resolve().parent.parent / "gyre" / "engine.py").read_text())
SETTINGS = next(ast.literal_eval(x.value) for x in tree.body if isinstance(x, ast.Assign) and x.targets[0].id == "SETTINGS")
T, F, ATTEMPTS = 17, 8, 64          # 17 of 25, eight falls, 2^64 attempts
CLAIMS, CHECK, MASK = 16**6, 2944, 16   # B.2, step 5: the most claims of a batch, and the values for its check; B.2, step 3: the mask of a dealing
BAND = 120                          # A.9, step 3

print("setting, members | claims an attempt, largest B | equations an attempt: refused, accepted, mean | unknowns an attempt | log2 of m^2 n: refused, mean | log2 of the work at the largest B: an attempt and fall, in all | the same if all attempts pass")
means = []
for name, (values, plain, p, always, last) in SETTINGS.items():
    claims = values + plain
    B = CLAIMS // claims
    refused = sum(always[:2]) + BAND * (len(always) > 2)
    mean = refused + p * last
    for members in (T + F, T):
        rows = ceil((B * values + CHECK) / (members - F)) + MASK          # B.10, sizes
        n = members * rows / B
        more = (members + 3) * MASK / B                                   # headers and the three ends of the check, once a batch
        m = mean + more
        each, most = (log2(x * x * n * B * B) for x in (m, refused + last + more))
        means.append(each)
        print(f"{name}, {members} | {claims:,}, {B} | {refused:,}, {refused + last:,}, {mean:,.0f} | {n:,.0f} | {log2(refused**2 * n):.1f}, {log2(m * m * n):.1f} | {each:.1f}, {each + ATTEMPTS + log2(F):.1f} | {most:.1f}, {most + ATTEMPTS + log2(F):.1f}")

print("setting | log2 of field operations, on polynomials, 2f runs: a run, a read | on shares at the one point that is read, two runs: a run, a read | values that a read names | reads that cost as much as the elimination")
for name, (values, plain, p, always, last) in SETTINGS.items():
    B = CLAIMS // (values + plain)
    n = B * (values + plain)
    first, second = ceil(n / 16), ceil(n / 256)                           # terms of the first two folds, each read at 30 points
    written = B * values * (T + F) * (F + 1) + 30 * (first + second) * (2 * 16 * 256 * (F + 1) + 256 * (F + 1)**2)
    point = B * values * (T + F) + 30 * first * (2 * 16 + 1 + 16) + first * (2 * 256 + 256) + 30 * second * (2 * 256 + 256)
    a, b = log2(2 * F * written), log2(2 * point)
    print(f"{name} | {log2(written):.1f}, {a:.1f} | {log2(point):.1f}, {b:.1f} | {log2(n):.1f} | {means[0] + ATTEMPTS + log2(F) - a:.0f}, {means[0] + ATTEMPTS + log2(F) - b:.0f}")
kept = log2(first * 16 * 2)                                               # a fresh challenge on kept products: one sum for each set of coins
print(f"gates for a read against a hash call of 2^18 gates, at 72 gates a step: {a + log2(72) - 18:.0f}, {b + log2(72) - 18:.0f}, with prefixes kept {kept + log2(72) - 18:.0f}; a guess of the set: {log2(sum(comb(T + F, k) for k in range(F + 1))):.1f}")

NOTE = Path(__file__).resolve().parents[3]
table = (NOTE / "code/calc/margins/tables.out").read_text().splitlines()
price = lambda name, i: float(next(x for x in table if x.startswith(f"| {name} |") and x.count("|") > 7).split("|")[i])
key, masks, tries = price("ML-DSA-65, MLWE", 7), price("Gyre's masks", 6), 64 - log2(SETTINGS["short masks"][2])
work = means[0] + log2(F) + tries + log2(72)
print(f"plateaus of the elimination at 2^64 signatures (first row, mean; 2^{tries:.1f} attempts, 2^{work:.1f} gates): signer {work - key:.0f}, MLWE-65 {tries + work - key:.0f}, masks' width {tries + work - masks:.0f}")

pages = [*NOTE.glob("proofs/adaptive-gyre.md"), *NOTE.glob("ideas/*/*.md"), *NOTE.glob("security/*.md"), NOTE / "lean/Gyre/Adaptive/TOPS.txt", NOTE / "lean/GUIDE-moulin.md"]
plain = lambda text: re.sub(r"\$\x60|\x60\$|</?sup>|[{}\x60^ ]", "", text)
gives = lambda x: re.search(r"2122(fieldoperations|steps|intotal|at17)|255stepsanattempt", plain(x)) and re.search(r"17of25|Adaptive/Statement", plain(x))
untold = lambda x: gives(x) and not re.search(r"[Rr]eads? of (a )?pads?", x)
lines = [(p, x) for p in pages for x in p.read_text().replace("\n\n*Reads", " Reads").splitlines()]
found = sorted({str(p.relative_to(NOTE)) for p, x in lines if untold(x)})
print(f"passages that give the work: {sum(bool(gives(x)) for _, x in lines)}; without the reads: {len(found)}", *found)
planted = untold("at most about $\x602^{122}\x60$ steps at 17 of 25")
print(f"control, a planted passage is found: {bool(planted)}")
sys.exit(1 if found or not planted else 0)
