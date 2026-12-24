"""Evaluate Theorems T2, T4 and TQ of the sealed-cell design: the tables of B.0, B.5 and B.11.

A count of bits is log2 of the work T at which a bound reaches 1, rounded down.
Every use of the recursion heuristic is taken to lose nothing. The honest work per
cell and the cost of an extraction are estimates.
"""
from dataclasses import dataclass, replace
from math import inf, log2, sqrt

from signature_bits import DEPTHS, Game, a_ck, a_std, bits, rise

# The registry of A.3: shape, levels as (d, t), and the ranks at which a parent admits it.
SHAPES = {
    "W": ((11, 198), (10, 82), (9, 30)), "D": ((12, 59), (11, 20)),
    "A": ((14, 39), (13, 15)), "S": ((14, 36), (13, 16)),
    "P": ((12, 35), (11, 17)), "P, d = 24": ((12, 36), (11, 16)),
    "Au": ((13, 43), (12, 16)), "J": ((11, 68), (12, 17)),
}
CHILD_RANKS = {"P": 1, "Au": 22, "J": 21, "W": 16, "D": 16, "A": 13}
FOLD_RANKS = {"Au": 21, "Arr": 7, "J": 7, "nine inner steps": 9 * 16, "rel": 5, "top": 1, "seal": 1}
MAX_STEPS, MAX_CLAIMS, MAX_SLOTS = 1023, 160, 64


def slot_constant(levels):
    """c of the lemma on two budgets, for the keys of one shape at one rank."""
    c = 0
    for i in range(max(d for d, _ in levels)):          # heights below the roots
        m = sum(t << (d - i) for d, t in levels if i < d)
        c += 13 * m * min(2**i, m) + 12
    return c + 13 * len(levels)**2 + 12 + MAX_STEPS * (13 + 12)


FOLD_CLASSES = MAX_STEPS * (sum(CHILD_RANKS.values()) + sum(FOLD_RANKS.values())) + 4
M_PRICE1 = 2 * max(t for levels in SHAPES.values() for _, t in levels)


@dataclass(frozen=True)
class Setting:
    eps: float = 2.0**-132
    proof: int = 256            # bits of the digests in proofs and folds
    other: int = 256            # bits of all other digests
    field: int = 192
    cells: float = 2.0**40
    honest: float = 2.0**28     # honest work per cell
    tx: float = 2.0**34         # extraction from a recursive object
    tx_p: float = 2.0**31       # extraction from P
    core: float = 2.0**80
    blocks: bool = True         # a long hash input is charged by its blocks
    plus: bool = True           # the heuristic in plus form: a break is paid once
    c: float = 2.0**27
    c_fold: float = 2.0**36
    signer: Game = Game(runs=2.0**66)
    tweak: bool = False         # the signature's term of B.10 in place of B.12
    omega: int = 0              # overrides the signature's price


def kappa(T, D, Tc, e, m, c, p):
    """Lemma D(a) if classical, else the lemma on two budgets with m names."""
    Tb = T + Tc
    if D is None:
        return Tb * e + m * Tb**2 * p / 2
    q, eta = m * Tb * p, sqrt(Tc * e)
    w, om = Tc * sqrt(q), Tc * q + 2 * sqrt(q * Tc * T)
    u = min(T * (sqrt(6 * e) + sqrt(6 * q)),
            sqrt(min(D, T) * T) * (sqrt(6 * e) + sqrt(c * Tb * p)))
    return (u + min(sqrt((4 * eta + 2 * w) * u) + 3.45 * (eta + w),
                    2 * sqrt(eta * u) + 4.24 * eta + sqrt(om)))**2


def col(T, D, Tc, p):
    """Lemma 3C of tower-quantum-theorem, with both densities p: Col and TD."""
    Tb = T + Tc
    if D is None:
        return Tb * p + Tb**2 * p / 2
    e = sqrt(Tc * (p + Tb * p))
    u = min(T * sqrt(6 * p) + 2 / 3 * sqrt(6 * p) * rise(Tc, T),
            sqrt(min(D, T) * T * (6 * p + 12 * Tb * p)))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


def bound(s, layers, objects, signature, fold=True, value_facts=0):
    """Theorem T2 over the given layers, with that many objects at each rank.

    Further value facts have an object at each of the 18 tower ranks, and a P."""
    Tc = (s.honest * s.cells + objects * (s.tx_p + (layers - 1) * s.tx)
          + value_facts * (s.tx_p + 18 * s.tx))
    e_f, p = (MAX_CLAIMS - 1) * 2.0**-s.field, 2.0**-s.proof
    g = replace(s.signer, Tc=Tc + 330 * objects, R=Tc + s.core,
                omega=s.omega or (2 if s.blocks else 32))

    def f(T, D):
        Dl = D if D is None else D + layers
        total = layers * kappa(T, Dl, Tc, s.eps, 2 if s.blocks else M_PRICE1, s.c, p)
        if fold:
            # By blocks Lemma Fo has one name of a class in a block; its quantum form takes two.
            m = 16 if not s.blocks else 1 if D is None else 2
            total += (1 if s.plus else layers - 1) * kappa(T, Dl, Tc + 2**17, e_f, m, s.c_fold, p)
        # The plain form pays Col at every rank and once more in the bottom game.
        total += (1 if s.plus else layers + 1) * col(T, Dl, Tc + s.core, 2.0**-s.other)
        if signature:
            total += (a_ck if s.tweak else a_std)(g, T, Dl)
        return total
    return f


def supply(s, layers=19):
    return bound(s, layers, s.cells, False)


def authority(s, signature=True):
    return bound(s, 40, 128, signature)


def burn(s):
    return bound(s, 40, 128, True, value_facts=s.cells)


def expiry(s, approvals=2.0**66):
    """Theorem T4(c): spend authority, and a late header among T queries to the header hash."""
    f = authority(s)
    return lambda T, D: f(T, D) + (approvals * T + T * T / 2) * 2.0**-256


def row(name, f, target=1.0, depths=DEPTHS):
    print(f"{name:56}" + "".join(f"{bits(lambda T: f(T, D), target):9.1f}" for D in depths))


def main():
    print("Constants of B.11")
    for name, levels in SHAPES.items():
        print(f"  c for shape {name:10} 2^{log2(slot_constant(levels)):.1f}")
    c_f = FOLD_CLASSES * (13 * MAX_SLOTS**2 + 12)
    print(f"  m at price 1: {M_PRICE1}; classes of FOLD's model: 2^{log2(FOLD_CLASSES):.1f}; "
          f"c_f = 2^{log2(c_f):.1f}, or 2^{log2(2**20 * (13 * MAX_SLOTS**2 + 12)):.1f} at 2^20 classes")
    e_f, p = 159 * 2.0**-192, 2.0**-256
    print(f"  e_f = 2^{log2(e_f):.1f}; Lemma Fo by the leading terms of Lemma D: "
          f"{-log2(16 * p / 2) / 2:.1f} classical and {-log2(160 * p) / 3:.1f} quantum bits at price 1, "
          f"{-log2(p / 2) / 2:.1f} classical by blocks")
    for layers in (19, 40):
        print(f"  Lemma D(b), one object, {layers} layers:",
              bits(lambda Q: layers * 10 * Q * Q * (2.0**-132 + 2 * Q * p)))

    s, head = Setting(), "".join(f"{c:>9}" for c in ("classic", "quantum", "D=2^40", "D=2^62"))
    one, tw = replace(s, blocks=False), replace(s, tweak=True)
    print(f"\n{'The first table of B.5, and the table of B.11':56}{head}")
    row("  supply integrity, 19 layers", supply(s))
    row("  the same, at price 1", supply(one))
    row("  spend authority, 40 layers and the signature", authority(s))
    row("  the same, the signature at omega = 32", authority(replace(s, omega=32)))
    row("  the same, all at price 1", authority(one))
    row("  spend authority before the signature's term", authority(s, False))
    row("  the same, at price 1", authority(one, False))
    row("  expiry of approvals, Theorem T4(c)", expiry(s), depths=(None,))
    print(f"  the added term of Theorem T4(d), collisions only{'':6}"
          f"{bits(lambda T: 2.0**66 * sqrt((2 * T)**2 * 2.0**-257)):9.1f}")
    row("  one transaction's balance, bare", bound(s, 1, 32, False, fold=False))
    row("  one transaction's authority, bare, term of B.10", bound(tw, 22, 64, True))
    row("  the same, term of B.12", bound(s, 22, 64, True))
    for layers in (40, 49):
        row(f"  supply integrity, joined variant, {layers} layers", supply(s, layers))

    print(f"\n{'One condition changed':56}{head}")
    for name, x, target in (
            ("the bound reaches 1/2", s, 0.5), ("the bound reaches 2^-20", s, 2.0**-20),
            ("Col and FOLD are paid at every rank", replace(s, plus=False), 1),
            ("round error 2^-136", replace(s, eps=2.0**-136), 1),
            ("2^48 cells", replace(s, cells=2.0**48), 1),
            ("2^48 cells, price 1", replace(one, cells=2.0**48), 1)):
        print("  " + name)
        row("    supply integrity", supply(x), target)
        row("    spend authority", authority(x), target)
        row("    spend authority, term of B.10", authority(replace(x, tweak=True)), target)
        row("    burning or blocking", burn(x), target)
        row("    burning or blocking, term of B.10", burn(replace(x, tweak=True)), target)
    print("  supply integrity at 2^-20, quantum")
    slow = dict(tx=2.0**37)
    for name, x in (("price 1", one), ("t_X = 2^37", replace(s, **slow)), ("both", replace(one, **slow))):
        row("    " + name, supply(x), 2.0**-20, (inf,))

    print("  honest work of 2^31 per cell")
    for name, x in (("by blocks", s), ("price 1", one)):
        x = replace(x, honest=2.0**31)
        row("    supply integrity, " + name, supply(x))
        row("    spend authority before the signature, " + name, authority(x, False))
    for head, change in (("2^83 mining calls in the third budget of Col", dict(core=2.0**80 + 2.0**83)),
                         ("2^83 mining calls charged as honest work", dict(honest=2.0**28 + 2.0**43))):
        print("  " + head)
        for name, x in (("by blocks", s), ("price 1", one)):
            x = replace(x, **change)
            row("    supply integrity, " + name, supply(x))
            row("    spend authority before the signature, " + name, authority(x, False))

    print("\nlog2 of the quantum bound at T = 0")
    for name, f in (("supply integrity", supply(s)), ("spend authority", authority(s)),
                    ("supply integrity, 2^48 cells", supply(replace(s, cells=2.0**48)))):
        print(f"  {name:54}{log2(f(0, inf)):9.1f}")

    print("\nProfile P2 by analogy, quantum bits, with the signature's term of B.10")
    wide = Game(digest=392, key=304, ck=272, seed=296, eps=2.0**-262, runs=2.0**66)
    p2 = Setting(eps=2.0**-266, proof=400, other=392, field=320, tx=2.0**37, core=2.0**83,
                 c=2.0**30, signer=wide, tweak=True)
    row("  supply integrity", supply(p2), depths=(inf,))
    for form, widths in (("S", (256, 296)), ("S+", (256, 272))):
        for ck in widths:
            row(f"  spend authority, form {form}, randomness key of {ck} bits",
                authority(replace(p2, signer=replace(wide, form=form, ck=ck))), depths=(inf,))


if __name__ == "__main__":
    main()
