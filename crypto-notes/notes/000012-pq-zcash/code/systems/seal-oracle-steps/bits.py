"""Evaluates the bounds of notes/systems/seal-oracle-steps.md."""

import sys
from math import floor, log2, sqrt

sys.dont_write_bytecode = True
from budgets import G, HONEST, LOADS, cells, classical, lemma_q

P = 2.0**-256
E132, E136 = 2.0**-132, 2.0**-136


def er(T, C, eps):
    """Lemma H: T quantum queries and C classical ones."""
    if T == 0:
        return C * eps + C * C * P
    q = (2 * T + 2 * C + 1) * P
    delta = eps + q
    u = T * sqrt(max(2 * delta + 4 * delta**2, 3 * q))
    u1, e, s = T * sqrt(3 * q), sqrt(C * eps), sqrt(q * C * T)
    a = float("inf")  # iterating from above converges to the largest solution
    for _ in range(60):
        w = C * q + s * min(2, 6 * a)
        a = u + e + sqrt(5 * e * e + (e + sqrt(w)) ** 2 + 2 * e * (u + u1))
    return a * a


def growth(T, C):
    """An upper bound on (2/3) sqrt(6p) ((T + C)^1.5 - C^1.5)."""
    return T * sqrt(6 * P * (T + C))


def er6(T, C, eps):
    """Lemma 3(b) of tower-quantum-theorem, whose leading term is 6 T^2 eps."""
    q, e = (T + C) * P, sqrt(C * eps)
    u = T * sqrt(6 * eps) + growth(T, C)
    return (u + 2 * sqrt(e * u) + 4.24 * e + sqrt(C * q + 2 * sqrt(q * C * T))) ** 2


def col(T, C):
    """Lemma 3C there: a collision, or a preimage of one of two fixed values."""
    if T == 0:
        return 2 * C * P + C * C * P / 2
    e = sqrt(C * (2 + T + C) * P)
    u = T * sqrt(12 * P) + growth(T, C)
    return (u + 2.06 * sqrt(e * u) + 4.74 * e) ** 2


def bits(f, target=1.0):
    """log2 of the work at which f reaches the target, rounded down to 0.1."""
    lo, hi = 0.0, 140.0
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < target else (lo, mid)
    return floor(10 * lo) / 10


def ledger(T, C, seal, layers, bound=er):
    """One term for the seal, if any, one per BLAKE3 layer, and collisions."""
    top = bound(T, C, seal) if seal else 0
    return top + layers * bound(T, C, E132) + col(T, C)


def quantum(budgets, seal, layers, bound):
    return "  ".join(str(bits(lambda T: ledger(T, C, seal, layers, bound))) for C in budgets)


print("Er alone: classical, then quantum beside 2^74 classical queries")
for name, eps in [("132", E132), ("136", E136)]:
    for target in (1.0, 0.5):
        c = bits(lambda C: er(0, C, eps), target)
        q = bits(lambda T: er(T, 2.0**74, eps), target)
        print(f"  round error 2^-{name}, bound {target}: {c}  {q}")
print("Classical queries at which Er reaches 1 beside 2^64 quantum ones:", bits(lambda C: er(2.0**64, C, E132)))
print("320 T^2 eps (ePrint 2025/2166) reaches 1/2 at:", bits(lambda T: 320 * T * T * E132, 0.5))

ROWS = [("no aggregation", None, 1), ("seal", E132, 1), ("seal at 2^-136", E136, 1), ("tower", None, 19)]
print("\nSupply integrity, classical: the bound reaches 1, and 2^-20")
for name, seal, layers in ROWS:
    f = lambda C: ledger(0, C, seal, layers)
    print(f"  {name:15} {bits(f)}  {bits(f, 2.0**-20)}")
for title, bound in [("Lemma H", er), ("the constant 6", er6)]:
    print(f"Quantum, by {title}: at the three loads, and beside 2^84 classical steps")
    for name, seal, layers in ROWS:
        budgets = [classical(load, seal, layers - 1) for load in LOADS] + [2.0**84]
        print(f"  {name:15} {quantum(budgets, seal, layers, bound)}")
print("The seal's row on honest work and extraction alone, log2 of the bound at the three loads")
for T in (0, 1):
    floors = [ledger(T, classical(load, E132, 0), E132, 1) for load in LOADS]
    print(f"  {'T = ' + str(T):15} " + "  ".join(f"{log2(x):.1f}" for x in floors))

print("\nSpend authority, the signature charged as one more layer: quantum, likewise")
budgets = [cells(rate) * HONEST for rate, _ in LOADS] + [2.0**84]
for name, seal, layers in [("seal, 3 uses", E132, 2), ("tower, 41 uses", None, 41)]:
    print(f"  {name:15} {quantum(budgets, seal, layers, er)}")

price = lemma_q(64, 65)[1] / G
print(
    "\nWith the bank in quantum RAM, Er at the price of Lemma Q reaches 1 at T + C_g:",
    bits(lambda T: er(price * T, 1, E132)),
)
