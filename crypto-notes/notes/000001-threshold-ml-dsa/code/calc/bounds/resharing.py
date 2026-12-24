#!/usr/bin/env python3
# Numbers of the lower bound on resharing (proofs/lower-bounds/resharing.md, ideas/walls/handover.md).
# Run: python3 code/calc/bounds/resharing.py            prints the tables and checks each printed figure
#      python3 code/calc/bounds/resharing.py --controls changes one constant at a time; each check must then fail
import sys
from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor, log2

Q, N_DEG, K, L = 8380417, 256, 6, 5


def coalition(n, late_factor=2):
    f = (n - 1) // 3
    return f, n - f, n - late_factor * f


def commitment_entropy(gamma1=2**19, gamma2=(Q - 1) // 32):
    """Bits of min-entropy of the high bits of A y, if one entry of A is invertible."""
    return N_DEG * (log2(2 * gamma1) - log2(2 * gamma2 + 1))


def no_invertible_entry(entries=K * L):
    """log2 of a bound on the chance that no entry of A is invertible: each fails with chance at most 256/q."""
    return entries * log2(N_DEG / Q)


def simulation_loss(qs, qh, late, attempts=65536 // L, rnd_bits=256, alpha=None):
    """log2 of the bound on epsilon for hedged ML-DSA-65 own keys with t0 known."""
    alpha = commitment_entropy() if alpha is None else alpha
    terms = [log2(2 * attempts) + qs + qh - alpha, qs + qh - rnd_bits, qs + qh - 512,
             log2(late) + no_invertible_entry()]
    top = max(terms)
    return top + log2(sum(2 ** (t - top) for t in terms))


def verifier_loss(qh, mu_bits=512):
    return 2 * qh - mu_bits


def best_guess(p, n, degree, seen):
    """Best chance to guess a Shamir secret over Z_p from the shares at the points in seen, by enumeration."""
    table = {}
    for coeffs in product(range(p), repeat=degree + 1):
        view = tuple(sum(c * x**j for j, c in enumerate(coeffs)) % p for x in seen)
        table.setdefault(view, [0] * p)[coeffs[0]] += 1
    return Fraction(sum(max(v) for v in table.values()), p ** (degree + 1))


def checks(late_factor=2, gamma1=2**19, entries=K * L, rnd_bits=256, mu_bits=512, revealed=1):
    out = []
    rows = [(n,) + coalition(n, late_factor) for n in (4, 25, 37, 64, 100)]
    out.append(("coalition N - 2f", [r[3] for r in rows], [2, 9, 13, 22, 34]))
    out.append(("quorum N - f", [r[2] for r in rows], [3, 17, 25, 43, 67]))
    alpha = commitment_entropy(gamma1)
    out.append(("min-entropy of w1, bits", floor(alpha), 256))
    out.append(("no invertible entry, log2", ceil(no_invertible_entry(entries)), -449))
    eps = simulation_loss(30, 64, 8, rnd_bits=rnd_bits, alpha=floor(alpha))
    out.append(("epsilon at Qs = 2^30, Qh = 2^64, log2", ceil(eps), -147))
    out.append(("nu at Qh = 2^64, log2", verifier_loss(64, mu_bits), -384))
    # N = 4, f = 1, shares of degree 2 over Z_5: a coalition of c parties beside the revealed shares of late ones.
    guess = [max(best_guess(5, 4, 2, list(z) + list(range(5 - revealed, 5))) for z in combinations(range(1, 5 - revealed), c))
             for c in (1, 2)]
    out.append(("3 of 4 with one revealed share: 1 party, 2 parties", [str(g) for g in guess], ["1/5", "1"]))
    return rows, out


def main():
    if "--controls" in sys.argv:
        for name, change in [("late_factor", 1), ("gamma1", 2**17), ("entries", 5), ("rnd_bits", 128), ("mu_bits", 256),
                             ("revealed", 0)]:
            failed = [c[0] for c in checks(**{name: change})[1] if c[1] != c[2]]
            print(f"control {name} = {change}: {'fails as it must: ' + failed[0] if failed else 'DID NOT FAIL'}")
            assert failed
        return
    rows, out = checks()
    print("N f quorum coalition")
    for r in rows:
        print(*r)
    for name, got, want in out:
        print(f"{name}: {got}")
        assert got == want, (name, got, want)


main()
