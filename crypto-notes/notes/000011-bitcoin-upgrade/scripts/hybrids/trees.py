#!/usr/bin/env python3
"""What it takes to spend from each single-owner tree, before and after disabling (Chapter 5, Appendix D).

A tree has one PQC leaf and at most one ECC leaf. Signatures are ideal. Whoever can sign for every part of
one enabled leaf can spend, whether owner or thief. A bug in one scheme's code is taken to affect all of that
scheme's keys.
"""

import sys
from itertools import combinations, product

sys.path.insert(0, "..")
from weights import P521, STATEFUL, STATELESS, hybrid, input_weight, leaf

SCHEMES = S, P, K = "SHRINCS", "P-521", "secp256k1"
ECC_TYPES = [{P}, {P, K}]
PQC_TYPES = [{S}, {S, P}, {S, P, K}]
SUBSETS = [set(c) for size in range(4) for c in combinations(SCHEMES, size)]


def can_spend(schemes, leaves):
    return any(parts <= schemes for parts in leaves)


def name(parts, joint=" + "):
    return joint.join(s for s in SCHEMES if s in parts) or "-"


def describe(leaves):
    """The least sets of schemes that spend, and the single schemes whose leak or loss costs the coins."""
    enough = [s for s in SUBSETS if can_spend(s, leaves)]
    least = [s for s in enough if not any(t < s for t in enough)]
    steals = {s for s in SCHEMES if can_spend({s}, leaves)}
    locks = {s for s in SCHEMES if not can_spend(set(SCHEMES) - {s}, leaves)}
    return " or ".join(map(name, least)), name(steals, ", "), name(locks, ", ")


def row(*cells):
    print("".join(f"{cell:{width}}" for cell, width in zip(cells, (19, 29, 38, 17, 0))))


row("ECC leaf", "PQC leaf", "spending takes", "one leak steals", "one loss locks")
for ecc, pqc in product(ECC_TYPES, PQC_TYPES):
    row(name(ecc), name(pqc), *describe([ecc, pqc]))
    adds_nothing = all(can_spend(s, [ecc, pqc]) == can_spend(s, [ecc]) for s in SUBSETS)
    assert adds_nothing == (ecc <= pqc)
for pqc in PQC_TYPES:
    row("none, or disabled", name(pqc), *describe([pqc]))

print("\nOf the six two-leaf trees, before disabling:")
for scheme in SCHEMES:
    count = sum(not can_spend(set(SCHEMES) - {scheme}, tree) for tree in product(ECC_TYPES, PQC_TYPES))
    print(f"  every spend needs {scheme} in {count}")

print("\nAdding P-521 to a SHRINCS input:")
for label, mode in (("stateful", STATEFUL), ("stateless", STATELESS)):
    plain, both = input_weight(leaf(*mode)), input_weight(leaf(*hybrid(mode, P521)))
    print(f"  {label}: {both - plain} WU, or {both / plain - 1:.0%}")
