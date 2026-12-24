#!/usr/bin/env python3
"""The lower bounds of Theorems 1 and 2, in bits per message (Section H).

Both errors are t / 2^lam, the completeness error is 0, the verifier makes 4n + 2^12 queries,
and t_B = 2^23 n + 2^30.
"""

from math import lgamma, log, log2

ETAS = [2 ** (-i / 50) for i in range(50, 700)]
PROOFS = (130, 50)  # batch proofs in KiB: 133 and 51 kB


def theorem1(n, lam, t_sim):
    """The bound on sigma + |pi| / n at the best eta of the grid, and log2 of that eta."""
    queries, zeta_b = 4 * n + 2**12, (2**23 * n + 2**30) / 2**lam
    return max(
        ((1 - zeta_b - 2 * n * zeta_b - eta) * (log2(eta) + lam - log2(queries * 2 * t_sim)) - 1, log2(eta))
        for eta in ETAS
    )


def stub_alone(n, lam, t_sim, kib):
    return theorem1(n, lam, t_sim)[0] - kib * 8192 / n


def first_positive(lam, kib):
    """The least n at which the bound on the stub alone is positive, for t_S = 2^22."""
    lo, hi = 1, 2**16
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if stub_alone(mid, lam, 2**22, kib) > 0 else (mid, hi)
    return hi


for lam in (128, 256):
    print(f"lambda = {lam}")
    for t_sim in (2**22, 4):
        bits, eta = theorem1(910, lam, t_sim)
        print(f"  Theorem 1, n = 910, t_S = {t_sim}: {bits:.1f} at eta = 2^{eta:.1f}")
    for kib in PROOFS:
        log_n = max((i / 4 for i in range(40, 120)), key=lambda x: stub_alone(2**x, lam, 2**22, kib))
        print(
            f"  stub beside a proof of {kib} KiB: positive from n = {first_positive(lam, kib)}, largest at n = 2^{log_n},",
            "where t_S = 2^22 and 4 give %.1f and %.1f" % tuple(stub_alone(2**log_n, lam, t, kib) for t in (2**22, 4)),
        )
    print("  Theorem 2, one stub tried, t_D = 1, 4, 8:", *(round(lam - log2(2 * t)) for t in (1, 4, 8)))
print("free order, n = 910 and 2^19.5:", *(f"{lgamma(n + 1) / log(2) / n:.1f}" for n in (910, 2**19.5)))
