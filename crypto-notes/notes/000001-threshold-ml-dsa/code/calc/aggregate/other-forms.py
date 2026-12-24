#!/usr/bin/env python3
"""Exact round errors of the other forms of the aggregate: unregistered keys, the ring digest, the tree and the form near category 3.

Run from code/calc:

    python3 aggregate/other-forms.py

It prints the figures of proofs/aggregate-rounds.md, section 12, and ends with PASS. It takes the formulas of
round-errors.py. A control takes away one query, one bit or one sample. Controls that must miss the target are
counted, and a parameter with room to spare is named.
"""
from fractions import Fraction as Fr
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, isqrt
from pathlib import Path
import sys

spec = spec_from_file_location("base", Path(__file__).with_name("round-errors.py"))
base = module_from_spec(spec)
spec.loader.exec_module(base)
bits, passes, QI, EPS = base.bits, base.passes, base.QI, base.EPS

# ---------------------------------------------------------------- outer proofs over GF(2^128)
# Levels as (folds, rate, grind, queries, A, L), named by their first use.
a1, a2 = (6, 11, 411, 21, 772707, 538), (5, 15, 86, 16, 93175, 63839)
b1, b2 = (6, 8, 342, 30, 265977, 522), (5, 13, 402, 19, 46671, 13999)
c1, c2 = (6, 11, 214, 22, 774219, 513), (5, 16, 86, 15, 131818, 71481)
d1, d2 = (6, 9, 213, 27, 379079, 489), (5, 14, 87, 17, 65870, 53729)
e1, f1, f2 = (6, 9, 218, 26, 1538342, 295), (6, 8, 87, 30, 1076211, 289), (4, 10, 86, 24, 131538, 4880)
g13, g12 = (4, 13, 89, 18, 372557, 9825), (4, 12, 86, 20, 263266, 8072)
h16, h15, h14, h13 = (4, 16, 150, 15, 66283, 23074), (4, 15, 150, 16, 46835, 18807), (4, 14, 151, 17, 33099, 15048), (4, 13, 402, 19, 23335, 36850)
i2 = (5, 12, 86, 20, 32905, 125137)
t1, t2 = (6, 13, 218, 18, 390907, 853), (4, 17, 87, 14, 93260, 469738)
u1 = (6, 10, 342, 24, 133470, 884)
v1, v2 = (6, 12, 215, 20, 549868, 665), (5, 17, 151, 14, 93825, 39845)
w1, w2 = (6, 9, 85, 27, 188325, 696), (5, 14, 272, 18, 33041, 122478)

# system byte: (mu, lu, nb, na, m - 5, sl), gm, levels
ANY = {
    109: ((20, 6, 134, 1, 14, 8), 401, [a1, a2]), 111: ((20, 6, 134, 1, 14, 8), 401, [b1, b2]),
    13: ((20, 6, 152, 1, 14, 8), 401, [a1, a2]), 15: ((20, 6, 152, 1, 14, 8), 401, [b1, b2]),
    29: ((22, 6, 605, 2, 16, 9), 465, [e1, g12, h16]), 31: ((22, 6, 605, 2, 16, 9), 465, [f1, f2, h13]),
    141: ((20, 6, 172, 1, 14, 8), 401, [c1, c2]), 143: ((20, 6, 172, 1, 14, 8), 401, [b1, i2]),
    169: ((22, 6, 686, 2, 16, 9), 465, [(6, 9, 469, 27, 1536144, 307), g12, h16]),
    171: ((22, 6, 686, 2, 16, 9), 465, [(6, 7, 471, 34, 754850, 289), (4, 11, 85, 22, 186053, 6623), h15]),
}
RING = {
    17: ((20, 6, 128, 1, 13, 8), 401, [a1, a2]), 19: ((20, 6, 128, 1, 13, 8), 401, [b1, b2]),
    21: ((22, 6, 510, 2, 16, 9), 465, [e1, g13, h15]), 23: ((22, 6, 510, 2, 16, 9), 465, [f1, f2, h14]),
    113: ((20, 6, 149, 1, 14, 8), 401, [a1, a2]), 115: ((20, 6, 149, 1, 14, 8), 401, [b1, b2]),
    117: ((22, 6, 593, 2, 16, 9), 465, [e1, g12, h16]), 119: ((22, 6, 593, 2, 16, 9), 465, [f1, f2, h13]),
    25: ((20, 6, 179, 1, 14, 9), 465, [c1, c2]), 27: ((20, 6, 179, 1, 14, 9), 465, [d1, d2]),
    121: ((22, 6, 713, 2, 16, 10), 18, [e1, g13, h16]), 123: ((22, 6, 713, 2, 16, 10), 18, [f1, f2, h14]),
}
TREE = {
    157: ((18, 6, 46, 1, 12, 8), 401, [t1, t2]), 159: ((18, 6, 46, 1, 12, 8), 401, [u1, h14]),
    161: ((19, 6, 91, 1, 13, 8), 401, [v1, v2]), 163: ((19, 6, 91, 1, 13, 8), 401, [w1, w2]),
    165: ((20, 6, 181, 1, 14, 8), 401, [c1, c2]), 167: ((20, 6, 181, 1, 14, 8), 401, [b1, i2]),
    173: ((18, 5, 94, 1, 12, 9), 465, [t1, t2]), 175: ((18, 5, 94, 1, 12, 9), 465, [u1, h14]),
    177: ((19, 5, 185, 1, 13, 9), 465, [v1, v2]), 179: ((19, 5, 185, 1, 13, 9), 465, [w1, w2]),
    181: ((20, 6, 185, 1, 14, 9), 465, [c1, c2]), 183: ((20, 6, 185, 1, 14, 9), 465, [b1, i2]),
    205: ((18, 5, 95, 2, 12, 9), 465, [t1, t2]), 207: ((18, 5, 95, 2, 12, 9), 465, [u1, h14]),
    209: ((19, 6, 94, 2, 13, 9), 465, [(6, 13, 346, 18, 789557, 715), v2]),
    211: ((19, 6, 94, 2, 13, 9), 465, [w1, (4, 13, 402, 19, 46672, 10686)]),
    213: ((20, 6, 186, 4, 14, 9), 465, [c1, c2]), 215: ((20, 6, 186, 4, 14, 9), 465, [b1, i2]),
}


def outer(name, systems, known):
    ok, missed, new, least, rounds, sums = True, 0, {}, {}, set(), []
    for byte, (lay, gm, levels) in systems.items():
        sy = (byte, 0, 0, "", lay, gm, levels)
        ok &= base.meets(sy)
        errors = base.labelled_errors(sy)
        rounds.add(len(errors))
        sums.append(sum(x for _, x in errors) / base.TARGET)
        for kind, x in errors:
            least[kind] = max(least.get(kind, 0), x)
        n = lay[0]
        for i, lv in enumerate(levels):
            n -= lv[0]
            ok &= base.level(n, lv)["L"] == lv[5]
            if (n,) + lv not in known:
                new.setdefault((n,) + lv, []).append(byte)
            for f in (lambda l: l[:3] + (l[3] - 1,) + l[4:], lambda l: l[:2] + (base.eighth_less(l[2]),) + l[3:]):
                ok &= not base.meets(base.changed(sy, i, f))
                missed += 1
        for kw in (dict(s=4), dict(fold_g=15), dict(merge_g=13)):
            ok &= not base.meets(sy, **kw)
            missed += 1
        ok &= not base.meets(sy[:5] + (base.eighth_less(gm),) + sy[6:])
        missed += 1
    print(f"{name}: {len(systems)} systems, rounds {sorted(rounds)}, least line {bits(max(least.values()))}, greatest sum {base.up(max(sums), 2)} kappa")
    print("  first points", bits(least["first points of a level"], 2), "folds", bits(least["a fold, with the next points"], 2),
          "batching", bits(least["batching"], 2), "top point", bits(least["top point of the Keccak layers"], 2))
    for key in sorted(new, reverse=True):
        n, lv = key[0], key[1:]
        e = base.level(n, lv)
        print("  new level:", n, lv[0], lv[1], lv[3], base.grind_bits(lv[2]), lv[4], e["L"], bits(e["first"], 2), bits(max(e["folds"]), 2), bits(e["query"]), new[key])
    known.update(new)
    print("  controls that missed the target:", missed)
    return ok


# ---------------------------------------------------------------- codes read at the Johnson radius over GF(2^256)
def code(n, rate, queries, mp):
    """The code with the least agreement of at least (1 + 1/(2 mp)) sqrt(M d)."""
    square = 2 ** (n + rate) * (2 ** n - 1) * (2 * mp + 1) ** 2
    root = isqrt(square)
    root += root * root < square
    return base.Code(n, rate, -(-root // (2 * mp)), queries, mp)


def chosen(n, rate, queries, grind, target, cap):
    """The least list parameter at which the queries keep target + 0.001 bits, among those whose folds meet the target."""
    fits = [mp for mp in range(3, cap + 1) if code(n, rate, queries, mp).fold <= Fr(1, 2 ** target)] or [3]
    for mp in fits:
        c = code(n, rate, queries, mp)
        if (c.alpha ** queries * passes(grind)) ** 1000 <= Fr(1, 2 ** (1000 * target + 1)):
            return c
    return code(n, rate, queries, fits[-1])


# ---------------------------------------------------------------- the inner proof for unregistered keys
ANY_INNER = {
    6: dict(t=20, reg=19, lr=13, lclear=13, g0=(16, 4, 104, 13), g1=(12, 6, 72, 5), levels=[(4, 6, 72, 8), (4, 8, 52, 13)], pow=[16, 12, 13]),
    8: dict(t=25, reg=19, lr=14, lclear=13, g0=(18, 4, 104, 10), g1=(13, 6, 72, 5), levels=[(5, 6, 72, 6), (4, 8, 52, 10)], pow=[18, 14, 14]),
    10: dict(t=34, reg=17, lr=15, lclear=14, g0=(20, 4, 104, 6), g1=(15, 6, 72, 4), levels=[(5, 7, 64, 3), (5, 10, 44, 3)], pow=[23, 17, 17]),
}
ANY_NONCES = dict(w=17, r=21, slot=13, phi=16, key=13, r0=22)


def any_inner(n, c, g):
    c0, c1 = code(*c["g0"]), code(*c["g1"])
    bounds, run = [], c0
    for i in range(3):
        joins = i == 1
        assert not joins or c1.n == run.n
        tot = run.n + joins
        nxt = code(tot - c["levels"][i][0], *c["levels"][i][1:]) if i < 2 else None
        bounds.append((run, joins, tot, nxt, c["pow"][i]))
        run = nxt
    e0, e1, L0, L1 = EPS[0], EPS[1], c0.L, c1.L
    index = []
    for run, joins, _, nxt, p in bounds:
        sets = [run, c1] if joins else [run]
        index.append((max(s.alpha ** s.t for s in sets) + Fr((nxt.L if nxt else 1) * (sum(s.t for s in sets) + 1), QI)) / 2 ** p)
    return {
        "samples": Fr(comb(L0, 2) * (c0.n + 7 + 6) + comb(L1, 2) * (c1.n + 7 + 6), QI),
        "batching weights": max(33 * e0, 27 * e1) / 2 ** g["w"],
        "ring point": 511 * e1 / 2 ** g["r"],
        "slot round": max(3 * e0, 2 * e1) / 2 ** g["slot"],
        "weights of the pairs": 10 * e1 / 2 ** g["phi"],
        "pair-table queries": (Fr(64 * 2 ** n - 1, 2 ** 22) ** c["t"] + c["t"] * e1) / 2 ** c["reg"],
        "pair-table round": 2 * e1 / 2 ** g["key"],
        "exponent bases": Fr(2 ** 59 + 2 ** 23 + 9 + 2 ** (c["lclear"] + 1) + 2 ** (c["lr"] + 1), QI) / 2 ** g["r0"],
        "cell twist": Fr(2 ** 22 * L0 * L1, QI),
        "link twist": Fr(2 ** 23 * L0 * L1, QI),
        "points of digest words and records": Fr((1 + 2 ** 13 + 2 ** (13 + n)) * L0 * L1, QI),
        "other rounds": Fr(127 * L0 * L1, QI),
        "batching claims": Fr(7 * max(L0, L1), QI),
        "ring switch": Fr((2 ** 32 + 2 ** 31) * max(L0, L1), QI),
        "folds and join": max([c0.fold + Fr(9 * L1, QI), c1.fold] + [b[0].fold + (Fr(b[0].L * L1, QI) if b[1] else 0) for b in bounds]),
        "outside sample": max(Fr(b[3].L ** 2 * 2 ** (b[2] - 1), QI) for b in bounds if b[3]),
        "queries": max(index),
        "final round": Fr(2, QI),
    }, (L0, L1)


def unregistered_inner():
    rows = {n: any_inner(n, c, ANY_NONCES) for n, c in ANY_INNER.items()}
    print("inner proof for unregistered keys, nu = 6, 8, 10: lists", {n: r[1] for n, r in rows.items()})
    for name in rows[6][0]:
        print(" ", name, *[bits(rows[n][0][name], 2) for n in rows])
    meets = lambda n, c, g: max(any_inner(n, c, g)[0].values()) <= base.INNER
    ok, missed, room = all(meets(n, c, ANY_NONCES) for n, c in ANY_INNER.items()), 0, []
    for n, c in ANY_INNER.items():
        controls = [(k, c, {**ANY_NONCES, k: v - 1}) for k, v in ANY_NONCES.items()]
        controls += [(k, {**c, k: c[k] - 1}, ANY_NONCES) for k in ("t", "reg")]
        controls += [("queries of group 0", {**c, "g0": c["g0"][:2] + (c["g0"][2] - 1, c["g0"][3])}, ANY_NONCES)]
        controls += [(f"pow_{i}", {**c, "pow": c["pow"][:i] + [c["pow"][i] - 1] + c["pow"][i + 1:]}, ANY_NONCES) for i in range(3)]
        for name, cc, g in controls:
            if meets(n, cc, g):
                room.append((n, name))
            else:
                missed += 1
    print("  controls that missed the target:", missed, "; one less still meets it:", room)
    # A link row on the matrix sums 6 (S - 16) products of a limb and a coefficient, each below 2^23.
    widest = max(6 * (2 ** n - 16) * (2 ** 23 - 1) ** 2 for n in ANY_INNER)
    print("  greatest link row on the matrix: below 2^59:", widest < 2 ** 59)
    print("  ring digest, batching weights at 17 bits:", bits(max(33 * EPS[0], 27 * EPS[1]) / 2 ** 17, 2), "; at 16 bits:", bits(max(33 * EPS[0], 27 * EPS[1]) / 2 ** 16, 2))
    return ok and missed >= 24 and widest < 2 ** 59


# ---------------------------------------------------------------- scalar folds: the middle proof and the form near category 3
def opening(mu, levels, target, fixed=None):
    """The codes and lines of an opening with scalar folds; levels are (folds, rate, grind, queries)."""
    codes, n = [], mu
    for i, (k, rate, grind, t) in enumerate(levels):
        n -= k
        codes.append(code(n, rate, t, fixed[i]) if fixed else chosen(n, rate, t, grind, target, 64 if i == 0 else 1024))
    lines = {"folds": max(c.fold for c in codes), "final round": Fr(2, QI)}
    after = [c.L for c in codes[1:]] + [1]
    lines["outside sample"] = max(Fr(comb(L, 2) * 2 ** c.n, QI) for c, L in zip(codes, after) if L > 1)
    lines["queries"] = max((c.alpha ** c.t + Fr(L * (c.t + 2), QI)) * passes(lv[2]) for c, L, lv in zip(codes, after, levels))
    return codes, lines


def middle(lay, levels, fixed=None):
    mu, lu, nb, na, m, sl = lay
    codes, lines = opening(mu, levels, 218, fixed)
    fv, L0 = lu + 1 + (nb + na - 1).bit_length(), codes[0].L
    lines["top point"] = Fr((2 ** (9 + fv) + 3) * L0, QI)
    lines["layers, linear check, rows"] = Fr(5 * L0, QI)
    lines["ring switch and row point"] = Fr((2 ** 32 + 2 ** 31 + 2 ** m - 1) * L0, QI)
    lines["batching"] = Fr((2 ** (sl - 1) + 6) * L0, QI)
    lines["fold of five claims"] = Fr(4, QI)
    return codes, lines


def high(lay, levels, fixed=None, extra=14):
    mu, lu, nb, na, m, sl = lay
    codes, lines = opening(mu, levels, 206, fixed)
    fv, L0 = lu + 1 + (nb + na - 1).bit_length(), codes[0].L
    lines["first sample"] = Fr(max(comb(L0, 2), 1) * 2 ** mu, QI)
    lines["layers and linear check"] = max(Fr(d, 2 ** 192) / 2 ** ((d - 1).bit_length() + extra) for d in (13 + fv, 2, 3, 5))
    lines["switch and row point"] = Fr(8 + 2 ** m - 1, QI)
    lines["rows"] = Fr(4, QI)
    lines["batching"] = Fr(2 ** (sl - 1) + 8 + L0, QI)
    return codes, lines


def scalar(name, f, target, systems):
    ok, missed = True, 0
    for label, (lay, levels) in systems.items():
        codes, lines = f(lay, levels)
        ok &= all(c.ok for c in codes) and max(lines.values()) <= Fr(1, 2 ** target)
        print(f"{name} {label}: list parameters {[c.mp for c in codes]}, lists {[c.L for c in codes]}, least line {bits(max(lines.values()))}")
        print("  " + ", ".join(f"{k} {bits(v, 2)}" for k, v in lines.items()))
        for i in range(len(levels)):
            less = levels[:i] + [levels[i][:3] + (levels[i][3] - 1,)] + levels[i + 1:]
            ok &= max(f(lay, less)[1].values()) > Fr(1, 2 ** target)  # at the best list parameter
            missed += 1
    print("  controls that missed the target:", missed)
    return ok


MIDDLE_LEVELS = [(6, 7, 22, 60), (5, 10, 20, 41)]
MIDDLE = {"lc = 8": ((20, 6, 128, 29, 19, 13), MIDDLE_LEVELS), "lc = 10, 14": ((20, 6, 149, 29, 19, 14), MIDDLE_LEVELS)}
SMALL, FAST = [(6, 12, 406, 31), (5, 15, 404, 25)], [(6, 10, 86, 37), (5, 14, 281, 26)]
HIGH = {61: ((20, 6, 128, 1, 18, 12), SMALL), 63: ((20, 6, 128, 1, 18, 12), FAST),
        93: ((20, 6, 149, 1, 19, 12), SMALL), 95: ((20, 6, 149, 1, 19, 12), FAST)}

if __name__ == "__main__":
    known = set()
    for sy in base.SYSTEMS:
        n = sy[4][0]
        for lv in sy[6]:
            n -= lv[0]
            known.add((n,) + lv)
    good = outer("ring digest", RING, known) & outer("unregistered keys", ANY, known) & outer("tree", TREE, known)
    good &= unregistered_inner()
    good &= scalar("middle proof", middle, 218, MIDDLE) & scalar("near category 3", high, 206, HIGH)
    thin = max(high(*HIGH[93], extra=13)[1].values())
    print("near category 3 with one bit less in the layers' nonces:", bits(thin, 2))
    good &= thin > Fr(1, 2 ** 206)
    print("PASS" if good else "FAIL")
    sys.exit(0 if good else 1)
