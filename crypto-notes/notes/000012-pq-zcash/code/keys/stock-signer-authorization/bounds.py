"""Evaluate the bounds and counts for the wrapped form."""

from math import ceil, log2, sqrt

EPS = 2.0**-132  # round error of the proof system


def supply(q, top):
    """Supply integrity with ideal hashes: one birthday term for each of CR1-CR3, one for the folds."""
    birthday = q * q / 2.0**257
    return (top + 1) * (q * EPS + birthday) + (3 + min(top, 1)) * birthday


def supply_quantum(q, top):
    """The same for quantum queries, with the values in Section 8 of the tower theorem."""
    collision = 10 * q**3 / 2.0**256
    return (top + 1) * (10 * q * q * EPS + collision) + (3 + min(top, 1)) * collision


def reach(bound, level):
    """log2 of the number of queries at which an increasing bound reaches the level."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < level else (lo, mid)
    return lo


for queries, bound in (("classical", supply), ("quantum", supply_quantum)):
    print(f"Supply integrity, {queries} queries: log2 Q at which the bound reaches 1/2")
    for top in (0, 10, 14):
        inline, wrapped = (reach(lambda q: bound(q, level), 0.5) for level in (top, top + 1))
        print(
            f"  inline, L = {top:2d}: {inline:.2f}   wrapped, L = {top + 1:2d}: {wrapped:.2f}"
            f"   loss {inline - wrapped:.2f}"
        )

print("Hash calls of the padded fold")
for nb in (10, 11, 12):
    # Variables of the wrap's table, as in blake3-proof/stamp/src/recursion.rs: row, word, block, slot and id.
    nv = max(nb + 2, 14) + 8 + nb + 5 + 1
    chain = 2 + ceil(6 * nv / 8)  # two calls for the claims, then six words of pads per round
    # chain P, coset calls, key calls, rounds
    print(f"  inner circuit of 2^{nb} blocks, nv = {nv}: {chain + 2 + 2 + nv}")

# The wraps' shapes in code/shared/signature-rows/sizes.sh: trees, log2 of their leaves; 8 words of salt.
print("Hiding, one attempt: log2 sqrt(2 kappa*)")
for keys, trees, depth in (("standard keys", 35, 15), ("shared matrix", 42, 13)):
    kappa = trees * 2.0**depth * 2.0 ** (256 - 64 * 8) + 2.0**-320
    print(f"  {keys}: {log2(sqrt(2 * kappa)):.1f}")

# Lemma K5 of the toolkit for quantum oracles, for the two 256-bit keys that each attempt at a wrap expands.
leaves = 35 * 2**15
kappa = leaves * 2.0 ** (256 - 64 * 8) + 2.0**-320
print(f"Standard keys: the salts of one attempt take {leaves * 64 / 1e6:.1f} MB")
print("log2 q at which the term for seeded randomness passes sqrt(2 N kappa*)")
for n in (0, 40):
    keys = 2 * 2.0**n
    q = reach(lambda q: 4 * q * q * keys / 2.0**256 + keys * keys / 2.0**257, sqrt(2 * 2.0**n * kappa))
    print(f"  N = 2^{n}: {q:.1f}")
