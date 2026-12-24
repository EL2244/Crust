"""Figures on the range of the sealed-cell design's bounds (B.3, B.5, B.11 and B.12).

The bounds themselves come from integrity_bits.py and signature_bits.py. A count of
bits is log2 of the work T at which a bound reaches 1, rounded down.
"""

from dataclasses import replace
from math import inf, log2, sqrt

from integrity_bits import MAX_CLAIMS, Setting, authority, col, kappa, supply
from signature_bits import DEPTHS, TREE_POS, Game, a_std, bits


def show(name, *values):
    print(f"{name:62}" + "".join(f"{v:9.1f}" for v in values))


def young(approvals, honest=0.0):
    """Theorem H(d) at the generic CR(2T) = (2T)^2 / 2^257, with honest work added to T."""
    return lambda T: approvals * sqrt((2 * (T + honest)) ** 2 * 2.0**-257)


def free_budget(s, layers, objects):
    return s.honest * s.cells + objects * (s.tx_p + (layers - 1) * s.tx)


def compounded(s, layers, objects, signature, factor, D, depth_step=0):
    """Theorem T2 or TQ by blocks, if each reduction multiplies the work by the factor."""
    Tc = free_budget(s, layers, objects)
    e_f, p = (MAX_CLAIMS - 1) * 2.0**-s.field, 2.0**-s.proof
    g = replace(s.signer, Tc=Tc + 330 * objects, R=Tc + s.core, omega=2)

    def depth(j):
        return D if D is None else D + depth_step * j

    def f(T):
        total = sum(kappa(T * factor**j, depth(j), Tc, s.eps, 2, s.c, p) for j in range(layers))
        TL, DL = T * factor**layers, depth(layers)
        total += kappa(TL, DL, Tc + 2**17, e_f, 1 if D is None else 2, s.c_fold, p)
        total += col(TL, DL, Tc + s.core, 2.0**-s.other)
        if signature:
            total += a_std(g, TL, DL)
        return total

    return f


def passes(s, targets, length):
    """s passes of the closed-points lemma: (2s + 1)^2 q^2 e, with e = targets / 2^length."""
    return lambda q: (2 * s + 1) ** 2 * q * q * targets * 2.0**-length


def main():
    s, base = Setting(), Game()

    print("Theorems H(d) and T4(d)")
    show("  bits at 2^66 approvals, calls to the header hash", bits(young(2.0**66)))
    f = young(2.0**40, 2.0**68)
    show("  2^40 approvals, honest work 2^68: bits, log2 at T = 0", bits(f), log2(f(0)))
    show("  fresh bits needed, 2^66 approvals and 2^24 blocks", 2 * 66 + 24)
    show("  log2 of their term at kappa = 256", 66 + (24 - 256) / 2)

    print("Theorem M against quantum queries, bits")
    show("  part (c): 2 passes, 2^41 gates", bits(passes(2, 2.0**41, 256)))
    show("  part (d): 10 passes, 2^40 targets, L = 247", bits(passes(10, 2.0**40, 247)))

    print("log2 of the bounds of B.5 at T = 0, classical and quantum")
    for name, f in (
        ("supply integrity", supply(s)),
        ("spend authority", authority(s)),
        ("supply integrity, 2^48 cells", supply(replace(s, cells=2.0**48))),
    ):
        show("  " + name, log2(f(0, None)), log2(f(0, inf)))

    print("A price for recording at each rank: supply integrity, spend authority")
    both = ((19, s.cells, False), (40, 128, True))
    show("  classical bits, 1/15 on top of each query", *(bits(compounded(s, *x, 16 / 15, None)) for x in both))
    show(
        "  quantum bits, associative memory, 5,186 gates per 2^15",
        *(bits(compounded(s, *x, 1 + 5186 / 2**15, inf, 3)) for x in both),
    )
    Tc = s.honest * s.cells
    show(
        "  log2 of one layer's term, honest work 2^68 as quantum work",
        log2(kappa(Tc, inf, Tc, s.eps, 2, s.c, 2.0**-s.proof)),
    )

    print("The range of Theorem A-STD")
    show(
        "  log2 of mu at N_1 = 2^95, 2^115, 2^118",
        *(log2(TREE_POS * base.sets * 2.0 ** (2 * n) * base.p / 2) for n in (95, 115, 118)),
    )
    for n in (120, 121):
        g = replace(base, omega=2, per_key=2.0 ** (n - 31), runs=2.0**n, Tc=330)
        show(f"  log2 at T = 0, N_1 = 2^{n}: classical, quantum", log2(a_std(g, 0, None)), log2(a_std(g, 0, inf)))
    heads = ("classic", "quantum", "D=2^40", "D=2^62", "T=0")
    print(f"{'':62}" + "".join(f"{c:>9}" for c in heads))
    many = replace(base, users=2.0**36)
    for name, g in (
        ("2^36 users, q = 2^64, omega = 32", replace(many, runs=2.0**100)),
        ("2^36 users, q = 2^84, omega = 2", replace(many, omega=2, per_key=2.0**84, runs=2.0**120)),
    ):
        show("  " + name, *(bits(lambda T: a_std(g, T, D)) for D in DEPTHS), log2(a_std(replace(g, Tc=330), 0, inf)))

    # With 2^31 users, a key of c + 32 bits makes 2U / 2^key equal to 2^-c.
    print("One-wayness at 2^-c per unit")
    last = dict(omega=2, per_key=2.0**84, runs=2.0**115)
    for c in (224, 144, 128):
        g = replace(base, key=c + 32)
        for name, x in (
            ("q = 2^64, omega = 32", g),
            ("2^66 runs in all, omega = 32", replace(g, runs=2.0**66)),
            ("q = 2^64, omega = 2", replace(g, omega=2)),
            ("q = 2^84, omega = 2", replace(g, **last)),
        ):
            show(f"  c = {c}, {name}", *(bits(lambda T: a_std(x, T, D)) for D in DEPTHS))
        for name, omega in (("spend authority", 0), ("the same at omega = 32", 32)):
            f = authority(replace(s, omega=omega, signer=replace(s.signer, key=c + 32)))
            show(f"  c = {c}, {name}", *(bits(lambda T: f(T, D)) for D in DEPTHS))


if __name__ == "__main__":
    main()
