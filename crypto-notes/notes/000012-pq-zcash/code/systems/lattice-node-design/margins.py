#!/usr/bin/env python3
"""How far the bits of Appendix B, Section 6 stand from the terms that its table sets aside, and
the smaller bounds of Appendices C, D and E that are built from stated figures."""

from math import ceil, log2, sqrt

p = 2**254 + 45560315531419706090280762371685220353
YEAR, RATE = 365.25 * 86400, 100  # seconds; transactions per second
D, TAU = 25969296, 2**14  # counts.out, G = 128
# times/tables.out and times/totals.out, capped setting, in seconds
PERMUTATION, STEP = 10.8e-6, 0.050
PROVE, MERGE, LIFT, CHECK, SCAN = 0.204, 0.081, 0.055, 0.029, 0.12e-3
ROWS = (("spend authority", 3, 3), ("supply, 2^30 roots", 2**31, 481), ("supply, 2^40 roots", 2**41, 481))


def solve(f, level):
    """log2 of the least work t with f(t) >= level."""
    lo, hi = 0.0, 300.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2**mid) >= level else (mid, hi)
    return hi


def bound(t, walks, k, tau0=0, extra=lambda v: 0):
    """Theorem T as in counts.py, with tau0 more for each walk and extra terms at the reduction's time."""
    walk = D * TAU + tau0
    u, v = t + k * walk, t + walks * walk
    seal = u * 2**-128 + u * u / 2**257
    hashes = 25 * v * v / p + v * v / 2**254
    return walks * (D * u * 2**-134.6 + seal + 65 * t / p) + hashes + extra(v)


def show(label, **options):
    cells = (
        f"{solve(lambda t: bound(t, w, k, **options), .5):.2f}, {log2(bound(0, w, k, **options)):.1f}"
        for _, w, k in ROWS
    )
    print(f"  {label}:", "; ".join(cells))


def multiplicity(N, n, A):
    """The least m at which the monomials of (1, n - 1)-weighted degree below mA outnumber the conditions."""
    m = 1
    while True:
        top = m * A - 1
        monomials = sum(top - j * (n - 1) + 1 for j in range(top // (n - 1) + 1))
        if monomials > N * m * (m + 1) // 2:
            return m, N * m * (m + 1) // 2
        m += 1


print("== Appendix B, Section 6")
print("Rows:", "; ".join(name for name, _, _ in ROWS))
print("log2 of the time that the reduction adds:", *(f"{log2(w * D * TAU):.1f}" for _, w, _ in ROWS))
print(f"core-SVP bits at block size 556: {.292 * 556:.1f} classical, {.265 * 556:.1f} quantum")
print("Bits at 1/2, and log2 of the bound at t = 0")
show("the table")
keys = 2**40
hard = lambda v: v / 2**162 + keys * v / 2**252 + keys * v / 2**256
show("digest 2^162, ML-DSA-87 2^252, seed 2^256, 2^40 keys", extra=hard)
for label, factor in (("once", 1), ("for each of 2^40 keys", keys)):
    bits = solve(lambda t: bound(t, 3, 3, extra=lambda v: hard(v) + factor * 25 * v * v / p), 0.5)
    print(f"  first row with the sponge's term for forgery charged {label}: {bits:.2f}")

print("The extractor's time")
print(f"  tau = 2^14 is {TAU * PERMUTATION:.2f} s, or {TAU * PERMUTATION / STEP:.1f} steps of {1000 * STEP:.0f} ms")
print("  log2 of 33 and 99 runs:", *(f"{log2(r * STEP / PERMUTATION):.1f}" for r in (33, 99)))
N, n = 2**19, 22528
m, conditions = multiplicity(N, n, ceil(1.005 * sqrt(n * N)))
print(f"  Guruswami-Sudan at the first level: multiplicity {m}, 2^{log2(conditions):.1f} conditions")
print(f"  D tau = 2^{log2(D * TAU):.2f}")
for e in (38.6, 50):
    show(f"one decoding of 2^{e} for each walk", tau0=2**e)

print(f"Honest work in a year at {RATE} transactions per second, log2 of permutations")
year = lambda seconds: RATE * YEAR * seconds / PERMUTATION
base = year(PROVE + MERGE + LIFT)
print(
    f"  proving, merging and lifting {log2(base):.1f}; a relay {log2(year(CHECK)):.1f}; a scan {log2(year(SCAN)):.1f}"
)
print("  log2 of the bounds after one year of the first:", *(f"{log2(bound(base, w, k)):.1f}" for _, w, k in ROWS))
for e, (name, w, k) in ((53, ROWS[1]), (43, ROWS[2])):
    years = 2 ** solve(lambda t: bound(t, w, k), 0.5) / 2**e / YEAR
    print(f"  {name}: the bound reaches 1/2 after {years:.2f} years at 2^{e} permutations per second")
roots = 5 * RATE  # a version of the reference payment has five roots
print(f"  2^30 roots take {2**30 / roots / 86400:.0f} days, 2^40 roots {2**40 / roots / YEAR:.0f} years")

print("== Appendix C (lattice instance), Section 1: 2 sqrt(loss T / W) for the second route")
term = lambda T: 2 * sqrt(2**18 * T / 2 ** (0.292 * 581))
print(f"  reaches 1/2 at T = 2^{solve(term, .5):.1f}; at T = 2^64 it is 2^{log2(term(2**64)):.1f}")

print("== Appendix D, Theorem UF with 2^40 keys")
print(f"  N q 2^-254 reaches 1/2 at q = 2^{solve(lambda q: keys * q * 2**-254, .5):.0f};", end=" ")
print(f"a quantum search for one 256-bit key takes 2^{(256 - 40) / 2:.0f}")

print("== Appendix E (windows and sync), Theorem E4")
for label, hiding in (("without the cap", 130.6), ("with the cap", 129.9)):
    print(f"  2 eps_H + eps_s {label}: 2^{log2(2 * 2**-hiding + 2**-136):.2f}")
n, M, S = 50_000 * 4 * 75 * 4096, 1000, 2**40
print(
    f"  n = {n:.2e}: nM/p = 2^{log2(n * M / p):.1f}, 32M/p = 2^{log2(32 * M / p):.1f}, 32S/p = 2^{log2(32 * S / p):.1f}"
)
