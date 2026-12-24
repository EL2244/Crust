"""Fact B of proofs/adaptive-gyre.md, section 5: makers are exchangeable.

Run:  python3 adaptive-gyre-chain-makers.py   (a few seconds)

D makers hold independent pieces modulo 5, and the sum of all pieces is public. A reader opens up to D - 1 makers one after another, and picks each by all that it has seen.
In the real game it gets the piece of this maker. In the simulated game it gets a piece from a pool that was drawn ahead, and one virtual piece never shows.
Masses are exact. The distance is the largest over all rules of falling, by recursion over the views. Only pieces and their sum are modelled: there is no dealing, stream, sampler or commitment.
In the controls the first maker has another distribution, and three ways to fill the pool are tried against it.
"""
import sys
from fractions import Fraction
from itertools import product
from math import prod

P = 5
G, H = (8, 3, 1, 1, 3), (12, 1, 1, 1, 1)      # two distributions, in sixteenths


def best(real, sim, opened, D, hand):
    """Twice the largest distance below this view. real and sim hold the draws that fit the view, with their masses. hand gives the place in the pool for the maker that falls."""
    here = abs(sum(w for _, w in real) - sum(w for _, w in sim))
    if len(opened) == D - 1:
        return here
    return max([here] + [sum(best([r for r in real if r[0][i] == x], [s for s in sim if s[0][hand(opened, i)] == x], opened + (i,), D, hand) for x in range(P)) for i in range(D) if i not in opened])


def distance(makers, pool, hand):
    """makers and pool list distributions. The last place of the pool is the virtual piece, which hand never gives."""
    D = len(makers)
    games = [[(a, prod(law[x] for law, x in zip(laws, a))) for a in product(range(P), repeat=D)] for laws in (makers, pool)]
    return Fraction(sum(best(*([r for r in game if sum(r[0]) % P == t] for game in games), (), D, hand) for t in range(P)), 2 * 16 ** D)


def in_order(opened, i): return len(opened)


def aside(D):
    """Place 0 is kept for the first maker. The others take the next places, and the last of them takes place 0 if all of them fall."""
    def hand(opened, i):
        k = 1 + sum(j != 0 for j in opened)
        return 0 if i == 0 or k == D - 1 else k
    return hand


ok = True
for D in (2, 3, 4):
    alike, odd = distance([G] * D, [G] * D, in_order), [H] + [G] * (D - 1)
    controls = [distance(odd, [G] * D, in_order), distance(odd, [G] * (D - 1) + [H], in_order), distance(odd, odd, aside(D))]
    good = alike == 0 and all(controls)
    ok &= good
    print("%s %d makers, up to %d falls: distance %s. One maker apart: %.4f with a pool of alike pieces, %.4f with its distribution on the virtual piece, %.4f with a piece kept for it"
          % ("ok  " if good else "FAIL", D, D - 1, alike, *controls))
sys.exit(0 if ok else 1)
