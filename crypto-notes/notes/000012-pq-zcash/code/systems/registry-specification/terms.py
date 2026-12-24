#!/usr/bin/env python3
"""Values of single terms in the bounds of the registry design (Sections 7 and 13), with ideal hashes."""

from math import log2

EPS = 2.0**-132  # round error of the proof system
KEYS = 2.0**30  # signing keys, and channels


def reaches(bound, target=0.5):
    """log2 of the number of queries at which an increasing bound reaches the target."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < target else (lo, mid)
    return lo


def birthday(q):
    return q * q / 2.0**257


# The next three are the terms of recursion/tower-theorem/bounds.py, at L = 14.
def supply(q):
    return 15 * (q * EPS + birthday(q)) + 4 * birthday(q)


def sig(q):
    return 2.22 * q / 2.0**128 + 2.0**-79.2


def pp(q):
    return 182 * birthday(q) + 364 * q / 2.0**256


def privacy(q):
    """Twice the first two terms of Theorem 3: nine events, three with SIG, PP, and four more terms for CR1 to CR3."""
    return 2 * (9 * supply(q) + 3 * sig(q) + pp(q) + 4 * birthday(q))


print("log2 of the queries at which a bound reaches 1/2")
print(f"  tile certificates, quantum queries: {reaches(lambda t: 6 * t * t / 2.0**149 + t / 2.0**255):.2f}")
print(f"  theft, corruptions fixed in advance: {reaches(lambda q: supply(q) + sig(q)):.2f}")
print(f"  theft, guessing one of 2^30 keys: {reaches(lambda q: supply(q) + KEYS * sig(q)):.2f}")
print(f"  the first two terms of Theorem 3, doubled: {reaches(privacy):.2f}")
keyed = lambda q: 2 * (4 * q * q * 2.0**40 / 2.0**256 + 2.0**80 / 2.0**257)
print(f"  twice the term for 2^40 keys of an ideal keyed hash, quantum queries: {reaches(keyed):.2f}")

print("log2 of terms that do not depend on the attacker's work")
print(f"  the first two terms of Theorem 3, doubled: {log2(privacy(0)):.2f}")
proofs = (1 + 40 - 235.8) / 2
print(f"  wallet proofs, 2^40 attempts at divergence 2^-235.8: {proofs:.2f}, six times that {proofs + log2(6):.2f}")
print(f"  refusals at rate 2^-64 over 2^40 signatures, doubled: {1 + 40 - 64}")
print(f"  failures of ML-KEM-512, at 2^-138.8, over 2^30 channels: {log2(KEYS) - 138.8:.1f}")
