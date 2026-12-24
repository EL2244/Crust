#!/usr/bin/env python3
"""The steps of the steering in the pick loops of the reductions for the menus (proofs/glaze-menu.md, Lemma S1, Theorem U and the paragraph after it; proofs/glaze-menu-descriptions.md, section 4).
Run: python3 glaze_menu_plateau.py   (from code/calc/variants; standard library only; a second)

One run of SteerJ or of the wider rule (section 4 of proofs/glaze-menu.md) is counted from the rule, with the estimates by transforms modulo q and no sum left early. A step is one product with its reduction,
or one addition, comparison or read of a table. The product c t' takes a transform or additions, whichever costs less. A share of 0.208 of the points is admissible (the cap in Lemma A9 (d) of
proofs/glaze-joined.md, which bounds a mean), or all of them. A round runs the rule once for each leaf. The draw of a round, its tries on a grid and the tests of a host are left out.
Hash calls under one budget are read from glaze_menu_counts.out. A call costs 2^18 gates and a step 72 or 2^12, as in security/margins.md. The price between them, 2^12 for a product and 72 for
another step, is this script's own. The level of 203.8 bits is that of the text. All prices are rough.
Controls: the count returns the 25 products for an offset that this section gives, and the calls under a cap for each loop that glaze_menu_join.out prints.
"""
import os
import re
import sys
from math import log2

LEVEL, CALL, ATTEMPTS = 203.8, 18, log2(9) + 44
PRICES = ((72, 72), (4096, 72), (4096, 4096))  # gates for a product and for another step
# menu: row for 17 signers, k, tau, centrings, vectors (0 for SteerJ), moves, leaves
MENUS = {"A": (401, 6, 49, 32, 0, 10, 1), "E": (441, 8, 60, 32, 0, 10, 1), "F": (451, 6, 49, 64, 128, 14, 1), "G": (461, 6, 49, 64, 128, 14, 18), "K": (481, 8, 60, 32, 64, 12, 1), "L": (463, 6, 49, 128, 256, 16, 18)}
add = lambda *parts: tuple(sum(n * x[i] for n, x in parts) for i in (0, 1))
FORWARD, BACK = (1024, 2048), (1280, 2048)  # products and additions of the transform of FIPS 204 and of its inverse
text = lambda name: open(os.path.join(os.path.dirname(os.path.abspath(__file__)), name)).read()


def pair(k):
    """512 estimates: sums of products over four harmonics on two parts, both inverses, the twist back, and for each offset two centrings, a sum and a comparison."""
    return add((8 * (k - 1), (256, 256)), (2, BACK), (1, (256, 4 * 512)))


def run(k, tau, centrings, vectors, moves, share):
    """Products and other steps of one run, with c t' by a transform and by additions."""
    image = add((1, FORWARD), (k, BACK), (k, (256, 0)))
    centre = add((2 * 512 * 256 + sum(511 - j for j in range(192)), (1, 1)), (1, image), (256 * (k + 1), (2, 4)))  # Centre, A_0 y_b and phases
    tables = add((8 * (k - 1), FORWARD), (256 * (k - 1), (4, 8)))  # reads, twist and transforms on c1
    scored = (0, 3 * 256 * k)  # the score of an offset: a sum, a read and a sum at each place
    offsets = add((centrings, tables), (centrings * vectors, pair(k)), (256, scored)) if vectors else add((512 * centrings, scored))
    point, score = (0, 3 * tau + tau * tau + 2 * 256), (0, 8 * 256 * k)  # SampleInBall and the filter; the score of a point
    return [add((centrings, centre), (1, offsets), (2, image), (2 ** moves, point), (share * 2 ** moves, score), (share * 2 ** moves, x)) for x in (image, (0, tau * 256 * k))]


cost = lambda ways, price: log2(min(x[0] * price[0] + x[1] * price[1] for x in ways))
plateau = lambda calls, moves, ways, price: log2(2.0 ** (calls + CALL) + 2.0 ** (calls - moves - 1 + cost(ways, price))) - LEVEL

if __name__ == "__main__":
    ok = []
    def check(holds, line): ok.append(bool(holds)); print("ok  " if holds else "FAIL", line)
    budget = {m: float(x) for m, x in re.findall(r"^ok +([A-L]) \| \d+, \d+ \| \S+ \S+ \S+ (\S+);", text("glaze_menu_counts.out"), re.M)}
    printed = {int(n): float(x) for n, x in re.findall(r"^ok +(4\d\d) \|(?:[^|]*\|){4} \S+ \S+ \S+ (\S+);", text("glaze_menu_join.out"), re.M)}
    capped = {m: (26 if x[6] > 1 else 13) + 2 * x[5] + 1 + log2(x[6]) + ATTEMPTS for m, x in MENUS.items()}
    check(25 <= pair(6)[0] / 512 < 26 and all(0 <= printed[MENUS[m][0]] - capped[m] < 0.1 for m in "FGKL"), "controls: an estimate takes %.1f products and %.1f other steps on ML-DSA-65; the caps give the printed calls %s" % (
          pair(6)[0] / 512, pair(6)[1] / 512, ", ".join("%.1f" % printed[MENUS[m][0]] for m in "FGKL")))
    print("1. menu, at 17 signers | log2 for one run: products; all steps; all steps for an offset | the same if all points are admissible")
    for m, x in MENUS.items():
        both = [run(*x[1:6], share) for share in (0.208, 1)]
        print("     %s | %s" % (m, " | ".join("%.2f; %.2f; %.2f" % (log2(w[0][0]), cost(w, (1, 1)), cost(w, (1, 1)) - log2(512 * x[3] * max(x[4], 1))) for w in both)))
    most = {}
    for head, calls in (("2. One budget for all loops", budget), ("3. A cap for each loop", capped)):
        print(head + ": menu | log2: calls; products; steps; steps if all points are admissible | log2 of the plateau: calls alone; with steps at 72 gates; products at 2^12 and other steps at 72; all steps at 2^12")
        for m, x in MENUS.items():
            ways, runs = run(*x[1:6], 0.208), calls[m] - x[5] - 1
            steps = [runs + cost(run(*x[1:6], share), (1, 1)) for share in (0.208, 1)]
            most[head[0]] = [max(a, b) for a, b in zip(most.get(head[0], (0, 0)), steps)]
            print("     %s | %.2f; %.2f; %.2f; %.2f | %.1f; %s" % (m, calls[m], runs + log2(ways[0][0]), *steps, calls[m] + CALL - LEVEL, "; ".join("%.1f" % plateau(calls[m], x[5], ways, p) for p in PRICES)))
    check(most["2"][1] < 104 and most["3"][0] < 125, "the steps stay under 2^104 with one budget and any share (2^%.2f), and under 2^125 with caps (2^%.2f)" % (most["2"][1], most["3"][0]))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
