#!/usr/bin/env python3
"""The longest chain of calls of the inner hash under a salt, in the two-layer forms.

Run: python3 recursion-chains.py
It serves Table G2 of security/recursion-inner-game.md, section 9 of proofs/aggregate.md and the value BLOCKS of
recursion-salt.py. A hash of n words is a chain of ceil(n / 16) calls (specs/aggregate-proof-system.md, section 2).
A transcript is bounded from both sides. The circuit over one inner proof holds each call of its verifier and of the
fold in 64 nb places, so a transcript has at most the places that rows, nodes and the descriptor leave. And a call
absorbs at most 16 of the proof words that the audit of the provers pins as absorbed. The words on paths must equal
those that it pins too. Keys of systems are hashed once, with no salt and on fixed data, and are not counted.
"""
import re
import sys
from pathlib import Path

calls = lambda words: max(1, -(-words // 16))
audit = Path(__file__).resolve().parents[2].joinpath("aggregate/prove/src/forms/pinned/audit.rs").read_text()
PINNED = {name: (int(a), int(b)) for name, a, b in re.findall(r'\("([a-z]+ [a-z]+ \d+)", \(\[(\d+), (\d+),', audit)}

# specs/aggregate-inner-proof.md, section 1. nu: t, cap, columns of O1, O2, O3, row bits of groups 0 and 1, levels
REGISTERED = {8: (25, 4, 63, 28, 39, 15, 12, [(3, 6, 72), (4, 8, 52)]), 10: (34, 5, 63, 56, 39, 17, 13, [(4, 6, 72), (4, 8, 52)]),
              12: (50, 5, 63, 56, 39, 19, 15, [(4, 7, 64), (5, 9, 48)])}
# specs/unregistered-keys.md, section 5
UNREGISTERED = {6: (20, 4, 119, 7, 60, 16, 12, [(4, 6, 72), (4, 8, 52)]), 8: (25, 4, 119, 14, 60, 18, 13, [(5, 6, 72), (4, 8, 52)]),
                10: (34, 5, 119, 14, 34, 20, 15, [(5, 7, 64), (5, 10, 44)])}
# form: name in the audit, parameters, words of a table row less np, banks nb by nu, most signers, words of md for each
FORMS = {"module digest": ("module each", REGISTERED, 218, {8: 136, 10: 157, 12: 187}, {8: 192, 10: 960, 12: 4032}, 27),
         "ring digest": ("ring each", REGISTERED, 202, {8: 128, 10: 149, 12: 179}, {8: 240, 10: 1008, 12: 4080}, 27),
         "near category 3": ("ring one", REGISTERED, 202, {8: 128, 10: 149}, {8: 240, 10: 1008}, 0),
         "unregistered keys": ("ring any", UNREGISTERED, 130, {6: 134, 8: 152, 10: 172}, {6: 48, 8: 240, 10: 1008}, 15)}


def hashes(nu, row, t, cap, c1, c2, c3, g0, g1, levels):
    """The hashes that the verifier of one inner proof computes, as count, words, and those that the proof sends."""
    np, steps = 14 + 2 * (2 ** (nu // 2) - 1), 22 - cap
    out = [(t, row + np, row + np), (t * (steps // 2), 28, 21), (t * (steps % 2), 14, 7), (1, 9 + 1 + 7 * 2**cap, 0)]
    sets, size = [(104, c1, g0 + 4), (72, c2, g1 + 6), (72, c3, g1 + 6)], g0
    for i, (fold, rate, queries) in enumerate(levels):
        size += i - fold
        sets.append((queries, 4 << fold, size + rate))
    for queries, words, depth in sets:
        out += [(queries, words, words), (queries * (depth - queries.bit_length()), 14, 7)]
    return out


def survey(more=0):
    """For each class: the longest row, both bounds on the transcript, the digest of messages or entries, and the test on paths."""
    for form, (name, table, row, banks, most, each) in FORMS.items():
        for nu, nb in banks.items():
            made, (absorbed, sent) = hashes(nu, row + more, *table[nu]), PINNED[f"{name} {nu}"]
            left, md = 64 * nb - sum(n * calls(w) for n, w, _ in made), calls(1 + each * most[nu]) if each else 0
            yield form, nu, max(calls(w) for _, w, _ in made), calls(absorbed), left, md, sent == sum(n * s for n, _, s in made)


for form, nu, row, least, left, md, _ in survey():
    print(f"{form}, nu = {nu}: rows and descriptor at most {row} calls, transcript {least} to {left}, digest of messages or entries at most {md}")
fold = calls(1 + 7 + 4 * 7) + 24 * calls(4 * (22 + 21 + 6 + 1)) + 22 + 21 + 6 + 1   # 24 claims of 49 coordinates (section 8 there)
longest = max(fold, max(max(x[2], x[4], x[5]) for x in survey()))
print(f"the fold over four inner proofs takes at most {fold} calls, and a key's digest {calls(244)}")
print(f"the longest chain has {longest} calls, and {(16 * 2**13 - 17) // 27} messages would stay under 2^13")
checks = (("the longest chain has under 2^13 calls", longest < 2**13, True),
          ("control, under 2^12", longest < 2**12, False),
          ("the words on paths are those of the audit, and each transcript's bounds are in order", all(x[6] and x[3] <= x[4] for x in survey()), True),
          ("control, with one more word in a row of the table", any(x[6] for x in survey(1)), False))
for text, holds, must in checks:
    print(f"{text}: {'holds' if holds else 'fails'}" + ("" if must and holds else ", as it must" if holds == must else ", WRONG"))
sys.exit(0 if all(h == m for _, h, m in checks) else 1)
