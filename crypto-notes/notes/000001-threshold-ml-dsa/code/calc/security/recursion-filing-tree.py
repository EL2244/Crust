#!/usr/bin/env python3
"""The price of filing a call for the tree's proofs, and what it does to the depths of recursion-depth.py.

Run: python3 recursion-filing-tree.py   (one minute)
It serves "The price of depth" in security/recursion-tree.md. The circuit and its ideal parts are those of
recursion-filing.py. The log of a middle proof holds calls of the permutation, as in Theorem G1 of
security/recursion-inner-game.md. So the calls of a row are found one by one through their capacities, in a second sorted list.
"""
import importlib.util
import io
import sys
from contextlib import redirect_stdout
from math import comb, log2
from pathlib import Path

from _filing import G, KEEP, keeping, outer, packing, price, printing, reading, sorts

HERE, good = Path(__file__).parent, True


def check(text, holds, must=True):
    global good
    good &= holds == must
    print(f"{text}: {'holds' if holds else 'fails'}" + ("" if must and holds else ", as it must" if holds == must else ", WRONG"), flush=True)


def middle(words, drawn=True, k=248):
    """specs/moraine-tree.md: depth 14 + 7, a cap of 2^7 digests, rows of 43 or 50 words."""
    calls = -(-words // 16)
    by_digest = [(j, 896) for j in range(7, 21)] + [(21, 64 * (words - 16 * (calls - 1)) + 512)]
    by_capacity = [(21, 1024 + 512)] * (calls - 2) + [(21, 1024)]
    classes, gather = 2 * 512 + 2 * 64 + 17 * 64 + 16, keeping if drawn else packing
    if not drawn:
        return classes + reading(448 + 2, by_digest, gather) + reading(512 + 2, by_capacity, gather)
    return classes + printing(448, k) + printing(512, k) + reading(k + 2, by_digest, gather) + reading(k + 2, by_capacity, gather)


inner, plain = max(log2(middle(w)) for w in (43, 50)), max(log2(middle(w, False)) for w in (43, 50))
# The small sets: mu, cut, and fold and rate of level 0
systems = [(18, 36864, 6, 13), (18, 28672, 6, 13), (19, 73728, 6, 12), (19, 57344, 6, 13), (20, 147456, 6, 11), (20, 114688, 6, 11)]
first = max(log2(outer(*s)) for s in systems)
whole = [log2(sorts(b) * price(450, 1024 + 512 + 512)) for b in (94, 190)]
print(f"gates for each logged call: middle proof 2^{inner:.2f}; outer proof 2^{first:.2f}; middle proof with nothing drawn 2^{plain:.2f};",
      f"one sort of a whole log of 2^94 or 2^190 calls 2^{whole[0]:.1f} or 2^{whole[1]:.1f}")
print(f"chances over Q kappa: a false match 2^{log2(5 * 2**21) - 248 + 218:.1f}; four marks in a column, at Q = 2^93,",
      f"2^{log2(18 * comb(2**21, KEEP + 1) * G**KEEP) - 93 * (KEEP + 1) + 218:.0f}")
print(f"drawn text for one level, at Q up to 2^300: 2^{log2(248 * (200 + 264) + 300 * G):.1f} bits")
# The relation on a list of 33 and four claims on tables, entry by entry at 2^15 gates a product (proofs/aggregate-rounds.md,
# sections 6 and 12); the sorts on targets; four products in the ring, by the schoolbook, and one check of a signature (rough)
dense = 2.0**15 * (33 * 4 * 2**(19 + 20) + 4 * 2**45)
rest = 18 * 2**21 * (2**16.2 + 3 * sorts(22) * price(514, 1536)) + 4 * 4096**2 * 2**14 + 2**28
print(f"work that does not grow with the log, beside the decoder: 2^{log2(dense + rest):.1f} gates")

spec = importlib.util.spec_from_file_location("depth", HERE / "recursion-depth.py")
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
taken = D.BASE["filing"]
check(f"the price 2^{taken} of recursion-depth.py covers both counts", max(inner, first) <= taken)
check("control, it covers a sort of the whole log", whole[0] <= taken, False)
print(f"depth at keys 2^{list(D.US)}, with the growth of slack 1: known attacks; proved terms, text stays; errors of the inner premise, text stays")
for x in (17.5, 18.0, round(inner, 1), taken, round(plain, 1), round(whole[0], 1)):
    D.BASE["filing"] = x
    one = D.paid(1.0)
    still = dict(one, text_grows=False, advice="permutation")
    print(f"  filing at 2^{x}, chi {2**one['chi']:.1f}: {D.depths(one)}; {D.depths(still)}; {D.depths(dict(still, slack=17.0, sketch=True))}", flush=True)
D.BASE["filing"] = taken
low = dict(ext=95.0, add=78.0)                         # at or above the decoders of proofs/aggregate-rounds.md, section 12
gain = max(D.room(7, u, "both", D.paid(s, **low))[0] - D.room(7, u, "both", D.paid(s))[0] for s in (0.7, 1.0, 2.0, 2.5, 3.0, 4.0) for u in (14, 28))
check(f"decoders at 2^95 and 2^78, in place of 2^102 and 2^103, add under 0.1 bit to the rooms of Table T1 ({gain:.2f})", gain < 0.1)


def cells(fixed, step):
    """Whether recursion-depth-plain.py still meets each stored cell of Tables T1 to T3 at these sizes."""
    text = (HERE / "recursion-depth-plain.py").read_text()
    assert text.count("2**109.4 if") == 1 and text.count("+ 2.0**103") == 1
    try:
        with redirect_stdout(io.StringIO()):
            exec(text.replace("2**109.4 if", f"2**{fixed} if").replace("+ 2.0**103", f"+ 2.0**{step}"), {"__file__": str(HERE / "x")})
    except SystemExit as end:
        return end.code == 0


B = D.BASE
check("they move no depth of Tables T1 to T3", cells(float(D.ladd(B["fixed"], 95.0, taken + B["honest"], 78.0)), 78))
check("control, a step of 2^112", cells(109.4, 112), False)
print("all checks hold" if good else "a check FAILED")
sys.exit(0 if good else 1)
