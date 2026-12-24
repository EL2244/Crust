"""Evaluate Lemmas 3 and 3C, and the bound on supply integrity in class X."""
from math import ceil, expm1, floor, log1p, log2, sqrt


def growth(T, Tc):
    """(T + Tc)^1.5 - Tc^1.5, without cancellation."""
    return T**1.5 if Tc == 0 else Tc**1.5 * expm1(1.5 * log1p(T / Tc))


def kap(T, D, Tc, eps, p, cN):
    """Lemma 3."""
    q = (T + Tc) * p
    e = sqrt(Tc * eps)
    w = Tc * sqrt(q)
    omega = Tc * q + 2 * sqrt(q * Tc * T)
    u = min(T * sqrt(6 * eps) + 2 / 3 * sqrt(6 * p) * growth(T, Tc),
            sqrt(D * T) * (sqrt(6 * eps) + sqrt(cN * q)))
    return (u + min(sqrt((4 * e + 2 * w) * u) + 3.45 * (e + w),
                    2 * sqrt(e * u) + 4.24 * e + sqrt(omega))) ** 2


def col(T, D, Tc, p0, e0):
    """Lemma 3C."""
    e = sqrt(Tc * (e0 + (T + Tc) * p0))
    u = min(T * sqrt(6 * e0) + 2 / 3 * sqrt(6 * p0) * growth(T, Tc),
            sqrt(D * T * (6 * e0 + 12 * (T + Tc) * p0)))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e) ** 2


# hon: honest work per part, and tX: extraction per part and level, both above the counts of work.py.
# N: tweaks in a merge proof's geometry. ell: calls of the core and the final check.
P1 = dict(eps=2.0**-132, p=2.0**-256, pa=2.0**-256, field=2.0**192,
          hon=2.0**31, tX=2.0**31, N=2**25.2, ell=2.0**77)
P2 = dict(eps=2.0**-264, p=2.0**-392, pa=2.0**-384, field=2.0**320,
          hon=2.0**35, tX=2.0**35, N=2.0**29, ell=2.0**77 + 2.0**83)
PD = dict(eps=2.0**-197, p=2.0**-360, pa=2.0**-360, field=2.0**256,
          hon=2.0**35, tX=2.0**35, N=2.0**29, ell=2.0**77 + 2.0**83)
COLUMNS = [("P1", P1, None), ("P1, depth 2^40", P1, 2.0**40),
           ("P1, depth 2^62", P1, 2.0**62), ("P2", P2, None),
           ("wide PD", PD, 2.0**62)]
PARTS, CLASSES, N_WALLET = 2.0**40, 2.0**10, 2.0**24


def classical_load(P, levels):
    return PARTS * (P["hon"] + levels * P["tX"])


def tower(T, D, P, levels, Tc=None):
    """The sum K of Theorem 5 in class X. D = None means no depth limit."""
    Tc = classical_load(P, levels) if Tc is None else Tc
    D = (T if D is None else D) + levels - 1
    return sum(kap(T, D, Tc, P["eps"], P["p"], 13 * N + 12 * CLASSES)
               for N in [N_WALLET] + [P["N"]] * (levels - 1))


def supply(T, D, P, levels):
    """K + FOLD + COL, with every delta_l = 0."""
    Tc = classical_load(P, levels)
    Db = (T if D is None else D) + levels
    fold = 0 if levels == 1 else kap(T, Db, Tc + 2**14, 63 / P["field"],
                                     max(P["p"], P["pa"]), 2.0**22)
    return (tower(T, D, P, levels) + fold
            + col(T, Db, Tc + P["ell"], P["pa"], 2 * P["pa"]))


def bits(bound):
    """log2 of the T at which an increasing bound reaches 1."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < 1 else (lo, mid)
    return lo


def down(x):
    return floor(10 * x) / 10


if __name__ == "__main__":
    Tc = classical_load(P1, 15)
    cN = 13 * P1["N"] + 12 * CLASSES
    print(f"Classical load at P1, 15 levels: 2^{log2(Tc):.1f}")
    print("Lemma 3 for one level at P1, with that load and an idle attacker")
    print(f"  counted as quantum:   2^{log2(kap(Tc, Tc, 0, P1['eps'], P1['p'], cN)):.1f}")
    print(f"  counted as classical: 2^{log2(kap(0, 0, Tc, P1['eps'], P1['p'], cN)):.1f}")

    print("\nSupply integrity in bits, through 15, 11 and 1 levels")
    for name, P, D in COLUMNS:
        row = [down(bits(lambda T: supply(T, D, P, k))) for k in (15, 11, 1)]
        print(f"  {name:15}" + "".join(f"{x:7.1f}" for x in row))

    print("\nBits that K loses at a larger classical load (15 levels, rounded up)")
    for column, load in [(0, 85), (1, 79), (1, 83)]:
        name, P, D = COLUMNS[column]
        loss = (bits(lambda T: tower(T, D, P, 15))
                - bits(lambda T: tower(T, D, P, 15, 2.0**load)))
        print(f"  {name:15} Tc = 2^{load}: {ceil(10 * loss) / 10:.1f}")

    # A w-bit addition takes 5w - 6 gates and an xor takes w. BLAKE3 (256 bits
    # out) has 336 additions and 232 xors, and BLAKE2b has 576 and 400.
    print("\nFan-in-2 gates per block, with ripple-carry adders")
    print("  BLAKE3  ", 336 * (5 * 32 - 6) + 232 * 32)
    print("  BLAKE2b ", 576 * (5 * 64 - 6) + 400 * 64)
    print("  Keccak-f", 24 * 6400)
