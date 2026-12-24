"""The losses of Theorem A under each rule, the levels that a move uses, and the lattice parameters."""

import os
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import log2

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "capped-fixed-size-merging"))
import params
from params import ITEMS as N_ITEMS, N0, NU_F, SLOTS, bits_left

ROWS = [("coin", 24, 4), ("A", 24, 4), ("B", 24, 4), ("names", 24, 3), ("A", 38, 4), ("B", 38, 5), ("names", 38, 3)]
# a payload holds a proof of level 1 with its list and advice
P_BITS = {"names": 76, "coin": 78, "A": 78, "B": 78}


def growth(keys):
    return 1 + Fr(1, 2 ** (keys + 1) - 2)


def weight(rule, items, level, keys=2):
    if rule == "coin":
        return Fr(SLOTS * 2 ** (level - 1))
    if rule == "A":
        return max(items, SLOTS) * growth(keys) ** (level - 1)
    if level == 1:
        return Fr(SLOTS, SLOTS // items)
    return Fr(16, 9) * items * growth(keys) ** (level - 1)


def sums(rule, D):
    """Wt, Sp, S3, Sx, cp_12 and cp_23. Rules A and B have two keys per level."""
    top = weight(rule, N_ITEMS, D)
    dm = Fr(1, 2) if rule == "coin" else Fr(1, 7)

    def fm(l):
        return top / dm if l == D + 1 else weight(rule, 1, l)

    def cp(j, i):
        if j == 1:
            return min(1, SLOTS / (dm * fm(i)))
        return min(1 / fm(1), 1 / (dm * fm(j)), 1 / (dm * dm * fm(i)))

    pairs = [(j, i) for i in range(2, D + 2) for j in range(1, i) if rule == "B" or j > 1 or i in (2, D + 1)]
    Sp = sum(cp(j, i) for j, i in pairs)
    S3 = sum(j * cp(j, i) for j, i in pairs if j > 1)
    Sx = sum(cp(i, i + 1) for i in range(3, D + 1))
    return [float(x) for x in (top, Sp, S3, Sx, cp(1, 2), cp(2, 3))]


def errors(rule, D, u):
    """delta, delta_3 and the least slack, in bits, in the conditions on them and on epsilon."""
    top, Sp, _, Sx, cp12, cp23 = sums(rule, D)
    Sw = cp23 + (1 + u * NU_F) * Sx
    eps = params.least_eps(u)
    delta = 1 / (8 * top * (Sp - cp12 + Sx + cp23)) - 3 * eps
    delta3 = 1 / (8 * top * Sw)
    least = ((1 + eps) / N0) ** u
    ratio = min(delta / 2 / least, delta3 / least, delta / (8 * u * eps), delta * (cp23 + Sx) / (eps * Sw))
    return delta, delta3, log2(ratio) if ratio > 0 else float("-inf")


@lru_cache(None)
def design(rule, D, u, kp=None):
    """The lattice parameters of a row. The named scheme has its list in the statement, and leaves in halves."""
    kp = kp or P_BITS[rule]
    if rule == "names":
        return params.design(D, kp, u, lists=False)
    return params.solve(
        D, u, *errors(rule, D, u)[:2], kp, names=False, lists=False, halves=False, faces=1 if rule == "coin" else 2
    )


def losses(rule, D, u):
    """Bits lost on CS, on Ring-LWE and on collisions."""
    d = design(rule, D, u)
    if rule == "names":
        return params.losses(d, 16, eras=False)
    top, Sp, S3, *_ = sums(rule, D)
    nu = params.games(u, False) + 2
    return log2(top * (2 * nu * Sp + 2 * S3)), log2(top * 2 * (nu + 1) * Sp * sum(d["hops"])), log2(2 * top * Sp)


def rise(rule, keys, children, items):
    """Least rise in level for a move whose children are at one level above 1."""
    faces = 2 ** (keys + 1) - 1
    w = [weight(rule, c, 2, keys) for c in children] + [0]
    for k in range(1, 100):
        parent = weight(rule, items, 2 + k, keys)
        for wd in (Fr(m, faces) for m in range(2**keys)):
            if w[0] <= (1 - wd) * parent and w[1] <= wd * parent:
                return k


def main():
    print("Losses, and bits left with rounds of 147 bits")
    print("rule    D  u  log2 Wt     CS  Ring-LWE  collisions   left  slack")
    for rule, D, u in ROWS:
        cs, lwe, col = losses(rule, D, u)
        wt, slack = ("", "") if rule == "names" else (f"{log2(sums(rule, D)[0]):.1f}", f"{errors(rule, D, u)[2]:.2f}")
        print(f"{rule:5} {D:3} {u:2} {wt:>8} {cs:6.1f} {lwe:9.1f} {col:11.1f}" f" {bits_left(cs):6.1f} {slack:>6}")

    print("\nCoin rule")
    print("at D = 24, Sp = %.4f and S3 = %.4f" % tuple(sums("coin", 24)[1:3]))
    for u in (4, 5, 6, 7):
        D = max(D for D in range(3, 45) if errors("coin", D, u)[2] > 0)
        print(f"u = {u}: greatest depth {D}, slack {errors('coin', D, u)[2]:.2f}")

    print("\nLevels that a move uses, under rule A / rule B")
    print(f"{'':34}growth 7/6  growth 15/14")
    for name, children, items in [
        ("512 + 512, disjoint", (512, 512), 1024),
        ("1000 + 16, disjoint", (1000, 16), 1016),
        ("64 + 1, disjoint", (64, 1), 65),
        ("1 + 1, disjoint", (1, 1), 2),
        ("512 + 512, one item shared", (512, 512), 1023),
        ("512 + 512, all but one shared", (512, 512), 513),
        ("cut 1000 to 500", (1000,), 500),
        ("cut 1000 to 250", (1000,), 250),
        ("cut 1000 to 100", (1000,), 100),
    ]:
        cols = ["%d / %d" % tuple(rise(r, k, children, items) for r in "AB") for k in (2, 3)]
        print(f"{name:34}{cols[0]:>10}{cols[1]:>14}")

    for row in ROWS:
        print("\nLattice parameters: %s, D = %d, u = %d" % row)
        params.report(design(*row))


if __name__ == "__main__":
    main()
