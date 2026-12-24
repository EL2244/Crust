"""Appendix D: the terms of Theorems A and A', and how often addresses link."""
from fractions import Fraction
from itertools import product
from math import log2
from pathlib import Path

g, nK, n1, nC, qD = 4, 2**36, 2**40, 2**40, 2**74
N = nK * n1
AVERAGE = -174.8  # log2 of the failure rate that FIPS 203 gives for ML-KEM-1024
WORST = -169  # at the worst message: the heuristic estimate in Table 1 of ePrint 2025/1562
PROVED = -95  # at the worst message: the bound from Module-LWE in the same paper


def show(name, x):
    print(f"{name}: 2^{x:.1f}")


print("Theorem A")
tags = (g + 2) * qD + nK * nC
show("  loss of the hybrid, 2N", log2(2 * N))
show("  16-byte tags", log2(tags) - 128)
show("  32-byte tags", log2(tags) - 256)
show("  CR with H2 ideal: classical queries at which q^2 2^-257 reaches 1", 257 / 2)
show("  the same for quantum queries, q^3 2^-256", 256 / 3)
show("  CR among the wallets' g q_D digests u", 2 * log2(g * qD) - 257)
show("  the halt of step 4", log2(2 * nC * (g * qD + nC)) - 256)
show("  2N delta at the average rate", log2(2 * N) + AVERAGE)

print("Theorem A with the published bounds, over both games")
qdec = g * qD // nK
slope = log2(2 * 2 * N * 4) - 128
fail = log2(2 * N * 32)  # only the bound on SPR has a failure term
show("  decapsulations per key", log2(qdec))
show("  hash term per query", slope)
show("  hash term with no oracle query", slope + log2(qdec))
show("  the challenge key shares its rejection secret with another", log2(2 * 2 * N * nK) - 256)
show("  factor of q^2 delta", fail)
show("  queries at which that term reaches 1, at the estimated worst rate", -(fail + WORST) / 2)
show("  factor of delta if all trials go to one wallet", log2(2 * g * n1 * 16 * qD**2))
show("  the failure term with no oracle query, at the proved rate", log2(2 * N * 16 * qdec**2) + PROVED)
ds = log2(2 * N * 2)  # Lemma X(c): 2q sqrt(pr + 2^-256) in each of the 2N games
show("  DS-IND: factor of q sqrt(pr)", ds)
show("  factor of q^2 at pr = q^2 2^-256", ds - 128)
show("  queries at which that term reaches 1", (128 - ds) / 2)
show("  pr with the reduction's g q_D decapsulations as classical calls", log2(g * qD) - 256)
show("  factor of q at that pr", ds + (log2(g * qD) - 256) / 2)

print("Theorem A'")
show("  16-byte tags", log2(tags + 2 * g * qD) - 128)
show("  queries at which the oracle term reaches 1", 256 - log2(2 * N + 2 * nC))
# SPR_CPA <= 2 (2 a_1 + a_2) + q 2^-256, where a_1 expands two seeds and a_2 one.
show("  the same with the expansions of seeds", 256 - log2((2 * N + 2 * nC) * (2 * (2 * 2 + 1) + 1)))
lwe = log2((2 * N + 2 * nC) * 2 * 3)
show("  factor of the Module-LWE term", lwe)
prices = (Path(__file__).resolve().parent / "../../shared/lattice_prices.out").read_text()
primal, dual = map(float, next(x for x in prices.splitlines() if x.startswith("ML-KEM-1024")).split()[2:4])
show("  primal cost over that factor", primal - lwe)
show("  dual hybrid's cost over that factor", dual - lwe)
show("  factor of (q + n_C) delta'", log2(2 * nK))
show("  queries at which that term reaches 1, at the estimated worst rate", -(log2(2 * nK) + WORST))
show("  the same for the quantum sketch, n_K q^2 delta'", -(log2(nK) + WORST) / 2)
show("  the failure term with no query, at the proved rate", log2(2 * nK * nC) + PROVED)
show("  queries at which it reaches 1, at the proved rate", -(log2(2 * nK) + PROVED))
show("  the quantum sketch with no query, at the proved rate", log2(nK * nC**2) + PROVED)

print("Theorem F': log2 of the queries at which e_f reaches 1, classical and quantum")
for rate in (WORST, PROVED):
    for who, keys in (("one wallet", g), ("all wallets", nK)):
        print(f"  rate 2^{rate}, {who}: {-(log2(keys) + rate):.1f}, {-(log2(8 * keys) + rate) / 2:.1f}")

print("Scopes")
for scopes in (1, 2, 4, 8):
    print(f"  g = {scopes}: two addresses link {1 / scopes:.3f},"
          f" one of four links a new one {1 - (1 - 1 / scopes) ** 4:.2f}")
for k in (2, 3):
    hits = sum(bool(set(a[:k]) & set(a[k:])) for a in product(range(g), repeat=2 * k))
    print(f"  g = 4: two payers with {k} addresses each link {float(Fraction(hits, g ** (2 * k))):.2f}")
