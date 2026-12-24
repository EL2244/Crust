"""The hash calls of A, and the bounds of Theorem 1 with the heuristic steps granted at no loss.

A count of bits is log2 of the work at which a bound reaches its target, rounded down. The terms are those of the
results that the theorem cites, at the base design's setting of 2^40 cells (B.5), with long inputs charged by blocks.
"""
from dataclasses import replace
from math import inf, lgamma, log, log2

from borrow import borrow

base = borrow("systems/sealed-cell-design/integrity_bits.py")
signature = borrow("systems/sealed-cell-design/signature_bits.py")
seal = borrow("systems/seal-oracle-steps/bits.py")

# Hash inputs of A outside the signature checks' 330 calls: key, bytes, and how many.
PER_CHECK = [("msg", 40, 1), ("pl", 64, 1), ("pn0 to pn3", 64, 4), ("pol", 48, 1), ("pol", 128, 1)]
SHARED = [("rk", 64, 32), ("rk", 128, 32), ("R", 1024, 1), ("sc", 96, 1), ("st", 72, 1), ("st", 64, 1),
          ("agg", 80, 1), ("td", 64, 1)]
OPTION = [("rs", 64, 1), ("sp", 128, 1)]


def calls(inputs):
    return sum(-(-size // 64) * count for _, size, count in inputs)


print(f"Hash calls: {330 + calls(PER_CHECK)} per check, {calls(SHARED)} shared, {calls(OPTION)} more with a = 2")
for r in (4, 8, 16):
    print(f"  A{r}: {(330 + calls(PER_CHECK)) * r + calls(SHARED):,}")
print("Thresholds that default budgets floor(16/np) leave together:",
      sorted({tuple(t for t in range(1, 16) if all((t <= 16 // n) == (u <= 16 // n) for n in range(2, 17)))
              for u in range(1, 16)}))
largest = next(k for k in range(2, 999) if lgamma(k + 1) + 1 > 512 * log(2))    # Poisson tail over 2^512 pairs
print(f"Largest preimage set of KH_rs(., y) for a random function: about {largest} elements, {log(largest, 2):.1f} bits")

SETTING = base.Setting()
HONEST_G = 2.0**22 * SETTING.cells      # honest calls to SHA-256's compression function
TWO_SEALS = 2 * 2.0**42                 # extraction from the seals of two transactions


def under_seal(s, layers, objects, fold):
    """Lemma H of the seal theorems, added to the bound for bare wallet proofs."""
    s = replace(s, honest=s.honest + TWO_SEALS / s.cells)
    bare = base.bound(s, layers, objects, True, fold=fold)
    return lambda T, D: bare(T, D) + (seal.er(0, T + HONEST_G, s.eps) if D is None else seal.er(T, HONEST_G, s.eps))


def rows(s):
    return [("The base design", 41, base.authority(s)),
            ("Au under the one-layer seal", 24, under_seal(s, 22, 128, True)),
            ("A16 under the one-layer seal", 3, under_seal(s, 1, 66, False)),
            ("A16 verified directly", 2, base.bound(s, 1, 66, True, fold=False))]


for title, s in (("long inputs charged by blocks", SETTING),
                 ("every query at price 1", replace(SETTING, blocks=False))):
    print(f"\nSpend authority, with {title}")
    print(f"{'':32}steps  classical  quantum   at 2^-20: classical  quantum")
    for name, steps, f in rows(s):
        figures = [base.bits(lambda T: f(T, D), target) for target in (1, 2.0**-20) for D in (None, inf)]
        print(f"  {name:30}{steps:5}{figures[0]:11.1f}{figures[1]:9.1f}{figures[2]:22.1f}{figures[3]:9.1f}")

many = replace(SETTING, signer=replace(SETTING.signer, runs=2.0**95))
print("\nWith 2^64 signatures for each of 2^31 keys:",
      [(base.bits(lambda T: f(T, None)), base.bits(lambda T: f(T, inf))) for _, _, f in rows(many)])
a16 = rows(SETTING)[2][2]
print(f"log2 of the bound for A16 under the seal before any query: {log2(a16(0, None)):.1f} classical, "
      f"{log2(a16(0, inf)):.1f} quantum")
# One-wayness at 2^-128 for each unit of the work of B.12's inverter, which takes time 11 T.
units = signature.inverter_units(SETTING.signer)
print(f"With one-wayness at 128 bits: log2 of the term before any query {log2(units) - 128:.1f}; classical bits",
      [base.bits(lambda T: f(T, None) + (11 * T + units) * 2.0**-128) for _, _, f in rows(SETTING)])

P, A16, AU = 42883, 90123, 71443        # bytes, from prototype/bench.out
print(f"Proofs of a two-cell payment: {2 * P + 2 * A16:,} bytes with a = 2, {2 * P + A16:,} with a = 1, "
      f"{2 * P + AU:,} in the base design")
