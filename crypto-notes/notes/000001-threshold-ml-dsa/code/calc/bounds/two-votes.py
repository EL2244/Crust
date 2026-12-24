"""Numbers for proofs/lower-bounds/two-votes.md: one signature from the two votes of a view.

Run: python3 two-votes.py   (with --controls, a changed constant must move each checked figure)

Inputs: the rates 0.59 (ideas/test-hidden/one-scalar-test.md, Table 1) and 0.186 (gyre/circuit.out), 2,019 bytes (signer-bytes.out),
the sizes of the lock in a finalize vote (specs/freshet.md), 1,600 bytes for ciphertext and tag (specs/varve-keys.md, section 3),
the count of Theorem 2(b) in proofs/lower-bounds/linear-votes.md and a budget of 5.9 million equations (proofs/whiteout.md).
"""
import sys
from math import ceil, comb, e, exp, lgamma, log, log2, pi, sqrt

Q, TAU, COEFFS = 8380417, 49, 1280
GAMMA1, GAMMA2, BETA, D = 2**19, (Q - 1) // 32, 196, 13
SIZES = (4, 10, 25, 37, 100)


def faults(n):
    return (n - 1) // 3


def divergence(a, b):
    """Relative entropy of two coins, in bits."""
    return a * log2(a / b) + (1 - a) * log2((1 - a) / (1 - b))


def loss(p, n, bits=128):
    """Theorem 1 at J = f + 1: bits lost in each view, and the views that lose the given number of bits."""
    j = faults(n) + 1
    if p * j <= 1:
        return None
    d = divergence(p, 1 / j)
    return d, ceil(bits / d)


def false_candidates(k, bound):
    """Theorem 4(b): candidates left by a search over q values, for k coefficients of size at most the bound."""
    return Q * (2 * bound / Q) ** k


def table2(n, lam=207, eps=46, payload=2019):
    f = faults(n)
    return ceil((f + 1) * lam / 8), ceil(f * (f + 1) * lam / 8), round(payload / (f + 1)), ceil(f * eps / 8), ceil(2 * f * eps / 8)


def exact_bytes(p, eta=4):
    """Theorem 2(a) of signer-bytes.md: the least length of a message under exact key-free simulation."""
    return int((COEFFS * log2(2 * eta / (p ** (-1 / COEFFS) - 1)) - 1) // 8)


def first_longer(limit, extra):
    """The least f at which a row of f + 1 elements of 26 bytes, with the extra bytes, is longer than the limit."""
    return next(f for f in range(1, 200) if 26 * (f + 1) + extra(3 * f + 1) > limit)


def safe_states(n, k):
    """Theorem 6: the most whole states that finalize at most k blocks in one view."""
    t = 2 * faults(n) + 1
    return max(g for g in range(t) if (n - g) // (t - g) <= k)


def attempts(p, failure):
    return ceil(log(failure) / log(1 - p))


if "--controls" in sys.argv:
    assert loss(0.6, 4)[1] != 5447 and loss(0.186, 28)[1] != 3668
    assert table2(25, lam=192)[0] != 233 and table2(100, eps=47)[3] != 190
    assert exact_bytes(0.59, 3) != 2278 and first_longer(1184, lambda n: 0) != 61
    assert safe_states(28, 1) != 8 and attempts(0.5, 0.01) != 6
    print("each changed constant moves its figure")
    sys.exit()

bits = log2(comb(256, TAU)) + TAU
zeta = max(GAMMA1 - BETA, 2 * GAMMA2 + 1 + TAU * 2 ** (D - 1))
print(f"challenges: {bits:.2f} bits; listings under level 192: 2^{bits - 192:.1f}; twice the bound of SelfTargetMSIS: {2 * zeta}")
print("Table 1: p, then bits per view; views that lose 128 bits, at N = 4, 10, 25, 100")
for p in (0.99, 0.59, 0.186):
    cells = [loss(p, n) for n in (4, 10, 25, 100)]
    print(f"  {p}: " + " | ".join("none" if c is None else f"{c[0]:.2f}; {c[1]}" for c in cells))
assert [loss(0.99, n)[1] for n in (4, 10, 25, 100)] == [140, 68, 42, 26]
assert [loss(0.59, n)[1] for n in (4, 10, 25, 100)] == [5447, 343, 133, 63]
assert [loss(0.186, n)[1] for n in (25, 100)] == [3668, 444] and loss(0.186, 10) is None
for p in (0.99, 0.59, 0.186):  # the note under Table 1: delta = 2^-10, the second term, the chance of pV counted views
    for n in (4, 10, 25, 100):
        if loss(p, n):
            j = faults(n) + 1
            v = ceil(128 / divergence(p, 1 / j + 2**-10))
            tail = sum(exp(lgamma(v + 1) - lgamma(k + 1) - lgamma(v - k + 1) + k * log(p) + (v - k) * log(1 - p))
                       for k in range(ceil(p * v), v + 1))
            assert v < 1.04 * loss(p, n)[1] and 17 < log2(v * (j - 1) * 2**10) < 25 and 0.47 < tail < 0.77
print("harmonic sums at J = 9, 34:", *(f"{sum(1 / i for i in range(1, j + 1)):.1f}" for j in (9, 34)))
print("Proposition 2, runs per view at N = 10, 25, 100:",
      *(f"{(n - faults(n) + faults(n) * (faults(n) + 1)) / n:.1f}" for n in (10, 25, 100)))
for name, b in (("six deviations of 39,000", 6 * 39000), ("the verifier's bound", GAMMA1 - BETA - 1)):
    print(f"Theorem 4(b), {name}: k = 5, 7, 9, 12:",
          *(f"{false_candidates(k, b):.3g} (2^{log2(false_candidates(k, b)):.1f})" for k in (5, 7, 9, 12)))
print("Table 2: N: lock in a vote, lock in a table, payload, check in a vote, check at a receiver")
for n in SIZES:
    print(f"  {n}:", *table2(n))
assert [table2(n)[0] for n in SIZES] == [52, 104, 233, 337, 880]
assert [table2(n)[1] for n in SIZES] == [52, 311, 1863, 4037, 29032]
print("exact key-free simulation at p = 0.2 and 0.59:", exact_bytes(0.2), exact_bytes(0.59), "B")
assert exact_bytes(0.2) == 2021  # the figure of signer-bytes.out
print("a key of 1,600 B is shorter than bare rows from f =", first_longer(1600, lambda n: 0),
      "and than rows with salt, check and tags from f =", first_longer(1600, lambda n: 40 + 10 * n))
h = log2(39000 * sqrt(2 * pi * e))
values = COEFFS * h / log2(Q)
print(f"a normal coefficient of deviation 39,000: {h:.1f} bits, {values:.0f} values mod q in all; "
      f"768 values lack {COEFFS * h - 768 * log2(Q):.0f} bits; 11 values for 12 coefficients: {ceil(COEFFS * 11 / 12)}")
print("sets that hold the receiver's share at N = 25, 37, 100:",
      *(f"{comb(2 * faults(n), faults(n))} (2^{log2(comb(2 * faults(n), faults(n))):.1f})" for n in (25, 37, 100)))
print("Theorem 6, N = 25, K = 1, 2, 3, 9:", *(safe_states(25, k) for k in (1, 2, 3, 9)),
      "; N = 100, K = 1, 2, 3, 34:", *(safe_states(100, k) for k in (1, 2, 3, 34)))
for n in (25, 100):
    r = faults(n) + 1
    print(f"K = 2(f + 1) nonces at N = {n}: K = {2 * r}, Kr/(K - r) = {2 * r * r // (2 * r - r)}")
views = 72 * 24500**2 / TAU
print(f"Theorem 7(a): 2^{log2(views):.1f} views, {views / 5 / 86400 / 365.25:.1f} years at five per second; "
      f"5.9 million views last {5.9e6 / 5 / 86400:.0f} days")
for p in (0.59, 0.186):
    print(f"attempts for a failure of 1%, 2^-20, 2^-40 at p = {p}:", *(attempts(p, x) for x in (0.01, 2**-20, 2**-40)))
