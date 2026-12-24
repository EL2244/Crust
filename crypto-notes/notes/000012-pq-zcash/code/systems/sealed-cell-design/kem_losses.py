"""Price the losses of the reductions in C.4, C.6, C.9, D.3 and D.7, and the extra accounts of D.8.

A Module-LWE advantage is modelled as the reduction's work divided by the core-SVP cost,
with each query or call counted as one operation.
"""

from math import log2, sqrt
from pathlib import Path


def show(name, *values):
    print(f"{name:66}" + "".join(f"{v:9.2f}" for v in values))


def classical(b):
    return 0.292 * b


def quantum(b):
    return 0.265 * b


def first(term):
    """log2 of the least x at which the increasing term(x) reaches 1."""
    lo, hi = 0.0, 300.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if term(2.0**mid) >= 1 else (mid, hi)
    return hi


print("log2 of the core-SVP cost, classical and quantum")
for b in (877, 863, 624):
    show(f"  block size {b}", classical(b), quantum(b))

n, l = 2.0**40, 2.0**76
nK = 8 * n
print("\nC.4, C.6: log2 at the counts of C.9")
show("  4 (T + l)^2 at T = 0", log2(4 * l * l))
show("  Corollary V: the work-independent term, and n times it", -46, log2(n) - 46)

print("\nC.9: the Module-LWE terms of Theorem P, doubled, in log2")
show("  n_K n_1; addresses times payments to one address", log2(nK * n), log2(n * n))
for name, factor, b in (
    ("plain ML-KEM, Lemma M'", 24 * nK * n, 877),
    ("padded, Lemma 3 with Lemma M", 12 * nK * n, 877),
    ("L34, the payer's randomness", 2 * n * n, 624),
):
    show(
        f"  {name}: factor, classical queries",
        log2(2 * factor),
        first(lambda T: 2 * factor * (T + l) / 2 ** classical(b)),
    )


def rooted(c, b):
    """The term 2 sqrt(c D Adv), doubled, for a reduction of the given work."""
    return lambda D, work: 4 * sqrt(c * D * work / 2 ** quantum(b))


qm, qd = rooted(3 * nK * n, 877), rooted(1.09 * n * n, 624)
show(
    "  Theorem QM: queries at D = T, and at D = 2^40",
    first(lambda T: qm(T, T + l)),
    first(lambda T: qm(2.0**40, T + l)),
)
show("    the term at one query, with work 4 (T + l)^2", log2(qm(1, 4 * (1 + l) ** 2)))
show("  Theorem QD, L34: queries at D = T", first(lambda T: qd(T, T + l)))

here = Path(__file__).resolve().parent
prices = (here / "../../shared/lattice_prices.out").read_text().splitlines()
for name, row, factors in (
    ("ML-KEM, plain and padded", "ML-KEM-1024", (24 * nK * n, 12 * nK * n)),
    ("L34", "L34, sender side", (2 * n * n,)),
):
    dual = float(next(x for x in prices if x.startswith(row))[len(row) :].split()[2])
    queries = (first(lambda T: 2 * f * (T + l) / 2**dual) for f in factors)
    show(f"  dual hybrid, {name}: cost, classical queries", dual, *queries)
bits = (here / "privacy_bits.out").read_text().splitlines()
failures = 2 ** float(next(x for x in bits if x.startswith("KEM: decryption failures")).split()[-1])
show("  quantum cost at which QM meets the failure line at D = T", log2(48 * nK * n * failures * (failures + l)))

N = 2.0**64
print("\nD.3: the Module-LWE terms of e_DK at counts 2^64: log2 of the loss, bits left")
for name, factor, b in (
    ("MK", 24 * 8 * N * N, 877),
    ("MKs", 12 * 8 * N * N, 877),
    ("D87, the payer's randomness", 2 * N * N, 863),
    ("L34, the payer's randomness", 2 * N * N, 624),
):
    show("  " + name, log2(factor), classical(b) - log2(factor))
depth = first(lambda D: 2 * sqrt(3 * D * 8 * N * N * (D + N) / 2 ** quantum(877)))
show("  Theorem QM: depth at which the rooted term reaches 1", depth)

print("\nD.7: log2 of the queries at which 4 q^2 delta reaches 1")
show("  a picked key, wrapped ML-KEM", (174.8 - 2) / 2)

day = 100 * 86400
rows = (here / "scan_tables.out").read_text().splitlines()
dec = next(r for r in rows if r.startswith("Dec, us, avx2"))[len("Dec, us, avx2") :].split("|")
print("\nD.8: each account at level D, at 100 payments a second")
show("  the server's answers, GB a day", 32 * day / 1e9)
show("  the server's Dec, core-minutes a day: MK, MKs, L34, D87", *(float(t) * day / 6e7 for t in dec))
