#!/usr/bin/env python3
"""Exact round errors of two-layer Moraine's outer and inner proofs.

Run from code/calc:

    python3 aggregate/round-errors.py

It prints the tables of proofs/aggregate-rounds.md and ends with PASS. Every
error is an exact fraction, and bits are printed rounded down. Each control
takes away one query, an eighth of a bit, one bit or one sample, and must miss
the target; a control that passes prints FAIL. It needs Python 3.11 or later and
nothing else.
"""
from fractions import Fraction as Fr
from math import comb, isqrt
import sys

EIGHTHS = [256, 234, 215, 197, 181, 165, 152, 139]


def bits(x, digits=3):
    """-log2(x), rounded down, by exact comparison."""
    s = 10 ** digits
    whole = x.denominator.bit_length() - x.numerator.bit_length() - 1
    while Fr(1, 2 ** (whole + 1)) >= x:
        whole += 1
    m = x * 2 ** whole  # in (1/2, 1]
    prec = 400
    top = -((-m.numerator << prec) // m.denominator)  # an upper bound on m 2^prec
    lo, hi = 0, s  # largest h with m^s <= 2^-h
    power = top ** s
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if power << mid <= 1 << (prec * s):
            lo = mid
        else:
            hi = mid
    return f"{whole + lo // s}.{lo % s:0{digits}d}"


def passes(gv):
    return Fr(EIGHTHS[gv // 64], 2 ** (gv % 64 + 8))


def grind_bits(gv):
    return bits(passes(gv), 2)


def pow_grind(deg):
    return (deg - 1).bit_length() + 14


def eighth_less(gv):
    g, e = gv % 64, gv // 64
    return gv - 64 if e > 0 else (g - 1) + 64 * 7


# ---------------------------------------------------------------- outer proof
Q = 2 ** 128
TARGET = Fr(1, 2 ** 142)

# class byte, keys, inner proofs, row, (mu, lu, nb, na, mi, sl), gm, levels (folds, rate, grind, queries, A, L)
SYSTEMS = [
    (16, 256, 1, "small", (20, 6, 136, 1, 14, 8), 401, [(6, 11, 411, 21, 772707, 538), (5, 15, 86, 16, 93175, 63839)]),
    (18, 256, 1, "fast", (20, 6, 136, 1, 14, 8), 401, [(6, 8, 342, 30, 265977, 522), (5, 13, 402, 19, 46671, 13999)]),
    (20, 256, 4, "small", (22, 6, 540, 2, 16, 9), 465, [(6, 9, 218, 26, 1538342, 295), (4, 13, 89, 18, 372557, 9825), (4, 15, 150, 16, 46835, 18807)]),
    (22, 256, 4, "fast", (22, 6, 540, 2, 16, 9), 465, [(6, 8, 87, 30, 1076211, 289), (4, 10, 86, 24, 131538, 4880), (4, 14, 151, 17, 33099, 15048)]),
    (24, 1024, 1, "small", (20, 6, 157, 1, 14, 8), 401, [(6, 11, 411, 21, 772707, 538), (5, 15, 86, 16, 93175, 63839)]),
    (26, 1024, 1, "fast", (20, 6, 157, 1, 14, 8), 401, [(6, 8, 342, 30, 265977, 522), (5, 13, 402, 19, 46671, 13999)]),
    (28, 1024, 4, "small", (22, 6, 624, 2, 16, 9), 465, [(6, 9, 218, 26, 1538342, 295), (4, 12, 86, 20, 263266, 8072), (4, 16, 150, 15, 66283, 23074)]),
    (30, 1024, 4, "fast", (22, 6, 624, 2, 16, 9), 465, [(6, 8, 87, 30, 1076211, 289), (4, 10, 86, 24, 131538, 4880), (4, 13, 402, 19, 23335, 36850)]),
    (48, 16128, 1, "small", (20, 6, 187, 1, 14, 9), 465, [(6, 11, 214, 22, 774219, 513), (5, 16, 86, 15, 131818, 71481)]),
    (50, 16128, 1, "fast", (20, 6, 187, 1, 14, 9), 465, [(6, 9, 213, 27, 379079, 489), (5, 14, 87, 17, 65870, 53729)]),
    (52, 16128, 4, "small", (22, 6, 744, 2, 16, 10), 18, [(6, 9, 218, 26, 1538342, 295), (4, 13, 89, 18, 372557, 9825), (4, 16, 150, 15, 66283, 23074)]),
    (54, 16128, 4, "fast", (22, 6, 744, 2, 16, 10), 18, [(6, 8, 87, 30, 1076211, 289), (4, 10, 86, 24, 131538, 4880), (4, 14, 151, 17, 33099, 15048)]),
]


def points(M, D, L, cols, s):
    a, K = 3 * Q // 2, max(Q, comb(M, 2))
    rho = Fr(D + cols, Q)
    few = Fr((Q * Q * L) ** 3) * rho ** s / (a * (a - 1) * (a - K))
    near = comb(L, 2) * comb(s, 2) * rho ** (s - 2)
    return few + near


def level(n, lv, s=5, fold_g=16, merge_g=14):
    """The errors of one level with n variables left, or None if a condition fails."""
    k, rate, gq, t, A, _ = lv
    M, D = 2 ** (n + rate), 2 ** n - 1 + k
    if not (M * D < (A - 1) ** 2 and A + k <= M and n + rate <= 27):
        return None
    L = M * (A - 1 - D) // ((A - 1) ** 2 - M * D)
    first = points(M, D, L, 2 ** (k - 1), s)
    folds = [(Fr(2 * Q + 3 * Q // 2 + L, Q * Q) + (points(M, D, L, 2 ** (c - 1), s) if c else 0)) * passes(fold_g) for c in range(k)]
    merge = Fr(1, Q) * passes(merge_g)
    query = (Fr(A + k - 2, M) ** t + Fr(1, Q)) * passes(gq)
    return dict(M=M, D=D, L=L, first=first, folds=folds, merge=merge, query=query)


def labelled_errors(sy, **kw):
    """Each round of one check as (kind, error after grinding), or None if a condition fails."""
    _, _, _, _, (mu, lu, nb, na, mi, sl), gm, levels = sy
    lf = (nb + na - 1).bit_length()
    fv, m = lu + 1 + lf, mi + 5
    deg = lambda d: Fr(d, Q) * passes(pow_grind(d))
    out = [("top point of the Keccak layers", deg(13 + fv))]
    top_rounds = [2] * (6 + lu) + [3] * (4 + lf)
    out += [(f"sumcheck round of degree {d}", deg(d)) for d in top_rounds] + [("a layer's close", deg(5))]
    for _ in range(5):
        out += [("sumcheck round of degree 3", deg(3))] * 9 + [("sumcheck round of degree 2", deg(2))] * fv + [("a layer's close", deg(5))]
    out += [("sumcheck round of degree 2", deg(2))] * (6 + lf)
    out += [("ring switch and row point", deg(m + 7))]
    out += [("row round, high coordinate (2 + 1)", Fr(3, Q) * passes(pow_grind(3)))] * (m - 5) + [("row round, low coordinate (3 + 1)", deg(4))] * 5
    out += [("batching", Fr(sl + 5, Q) * passes(gm))]
    n = mu
    for lv in levels:
        n -= lv[0]
        e = level(n, lv, **kw)
        if e is None:
            return None
        out += [("first points of a level", e["first"]), ("queries and their coins", e["query"])]
        out += [("a fold, with the next points", f) for f in e["folds"]] + [("a merge", e["merge"])] * (lv[0] - 1)
    return out + [("final round", deg(2))] * n


def all_errors(sy, **kw):
    e = labelled_errors(sy, **kw)
    return None if e is None else [x[1] for x in e]


def up(x, digits=3):
    """x rounded up."""
    s = 10 ** digits
    return f"{-(-x.numerator * s // x.denominator) / s:.{digits}f}"


def meets(sy, **kw):
    e = all_errors(sy, **kw)
    return e is not None and max(e) <= TARGET


def changed(sy, i, f):
    levels = list(sy[6])
    levels[i] = f(levels[i])
    return sy[:6] + (levels,)


def outer():
    ok, failed, seen = True, 0, {}
    print("outer proof: byte keys k row rounds least sum/kappa batching")
    for sy in SYSTEMS:
        e = all_errors(sy)
        ok &= meets(sy)
        sl, gm = sy[4][5], sy[5]
        print(sy[0], sy[1], sy[2], sy[3], len(e), bits(max(e)), up(sum(e) / TARGET), bits(Fr(sl + 5, Q) * passes(gm)), grind_bits(gm))
        n = sy[4][0]
        for i, lv in enumerate(sy[6]):
            n -= lv[0]
            ok &= level(n, lv)["L"] == lv[5]
            seen.setdefault((n,) + lv, []).append(sy[0])
            controls = [changed(sy, i, lambda l: l[:3] + (l[3] - 1,) + l[4:]),
                        changed(sy, i, lambda l: l[:2] + (eighth_less(l[2]),) + l[3:])]
            for c in controls:
                ok &= not meets(c)
                failed += 1
        for kw in (dict(s=4), dict(fold_g=15), dict(merge_g=13)):
            ok &= not meets(sy, **kw)
            failed += 1
        ok &= not meets(sy[:5] + (eighth_less(gm),) + sy[6:])
        failed += 1
    least = {}
    for sy in SYSTEMS:
        for kind, x in labelled_errors(sy):
            least[kind] = max(least.get(kind, 0), x)
    print("least line of each kind of round over the twelve systems:")
    for kind, x in sorted(least.items(), key=lambda kx: -kx[1]):
        print(" ", kind, bits(x, 2))
    print("levels: n folds rate queries grind A L first fold query systems")
    for key in sorted(seen, reverse=True):
        n, lv = key[0], key[1:]
        e = level(n, lv)
        print(n, lv[0], lv[1], lv[3], grind_bits(lv[2]), lv[4], e["L"], bits(e["first"], 2), bits(max(e["folds"])), bits(e["query"]), seen[key])
    print("least agreement that keeps samples and folds at the target: level n rate queries A query, one query less, an eighth less")
    firsts = {(sy[4][0] - sy[6][0][0],) + sy[6][0] for sy in SYSTEMS}
    for key in sorted(seen, reverse=True):
        n, (k, rate, gq, t, A, _) = key[0], key[1:]
        good = lambda a: (lambda e: e and e["first"] <= TARGET and max(e["folds"]) <= TARGET)(level(n, (k, rate, gq, t, a, 0)))
        lo, hi = isqrt(2 ** (n + rate) * (2 ** n - 1 + k)) + 2, A
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if good(mid) else (mid + 1, hi)
        best, less, eighth = (level(n, (k, rate, g, u, lo, 0))["query"] for g, u in ((gq, t), (gq, t - 1), (eighth_less(gq), t)))
        ok &= less > TARGET and (key in firsts or eighth > TARGET)
        print("first" if key in firsts else "later", n, rate, t, lo, bits(best), bits(less), bits(eighth))
    print("yardstick: a scalar fold at the same agreement, with 16 bits of grinding (the inner proof's count of bad challenges, at degree 2^n - 1)")
    for key in sorted(seen, reverse=True):
        n, (k, rate, gq, t, A, _) = key[0], key[1:]
        M, d, mp = 2 ** (n + rate), 2 ** n - 1, 3
        while (2 * mp * A) ** 2 < M * d * (2 * mp + 1) ** 2:
            mp += 1
        Ls = M * (A - d) // (A * A - M * d)
        line = (8 * M * (Fr(mp) + Fr(1, 2)) ** 3 / Fr(3 * d, M) + 2 * Ls) / Q * passes(16)
        print("first" if key in firsts else "later", n, rate, A, "list parameter", mp, "bits", bits(line, 2))
    four = [bits(level(k[0], k[1:], s=4)["first"], 1) for k in seen]
    print("first points with four samples:", min(four, key=float), max(four, key=float))
    print("a fold whose count pays for the claim once for each tuple, (3Q/2 + 2QL)/Q^2 after 16 bits, beside the fold's own line:")
    for key in sorted(seen, reverse=True):
        n, lv = key[0], key[1:]
        e = level(n, lv)
        plain = Fr(3 * Q // 2 + 2 * Q * e["L"], Q * Q) * passes(16)
        fold = Fr(2 * Q + 3 * Q // 2 + e["L"], Q * Q) * passes(16)
        print(" ", n, lv[1], e["L"], bits(plain, 2), bits(fold, 2))
    print("controls that missed the target:", failed)
    return ok


# ---------------------------------------------------------------- inner proof
QI = 2 ** 256
INNER = Fr(1, 2 ** 218)
PRIMES = (8380417, 8257537)
EPS = [Fr(-(-2 ** 46 // p), 2 ** 46) ** 9 for p in PRIMES]


class Code:
    def __init__(self, n, rate, agree, queries, mp):
        self.n, self.M, self.d, self.a, self.t, self.mp = n, 2 ** (n + rate), 2 ** n - 1, agree, queries, mp
        self.ok = self.M * self.d * (2 * mp + 1) ** 2 <= (2 * mp * agree) ** 2 and (2 * mp * (agree - 1)) ** 2 < self.M * self.d * (2 * mp + 1) ** 2
        self.L = self.M * (agree - self.d) // (agree ** 2 - self.M * self.d)
        self.alpha = Fr(agree - 1, self.M)
        self.fold = (8 * self.M * (Fr(mp) + Fr(1, 2)) ** 3 / Fr(3 * self.d, self.M) + 2 * self.L) / QI


CLASSES = {
    8: dict(t=25, reg=19, r0=22, width=2 ** 59, lr=12, g0=(15, 4, 136112, 104, 13), g1=(12, 6, 36041, 72, 5),
            levels=[(3, 6, 72, 34812, 8), (4, 8, 52, 8499, 13)], pow=[16, 12, 13]),
    10: dict(t=34, reg=17, r0=22, width=2 ** 59, lr=13, g0=(17, 4, 544451, 104, 13), g1=(13, 6, 72086, 72, 5),
             levels=[(4, 6, 72, 70213, 7), (4, 8, 52, 17195, 10)], pow=[16, 12, 14]),
    12: dict(t=50, reg=19, r0=23, width=2 ** 60 + 2 ** 42, lr=15, g0=(19, 4, 2228222, 104, 8), g1=(15, 6, 294908, 72, 4),
             levels=[(4, 7, 64, 432509, 3), (5, 9, 48, 54052, 3)], pow=[20, 16, 16]),
}
NONCES = dict(w=18, r=21, slot=13, phi=16, key=13)


def inner_errors(n, c, g):
    c0, c1 = Code(*c["g0"]), Code(*c["g1"])
    bounds, run, joined = [], c0, False
    for i in range(len(c["levels"]) + 1):
        joins = not joined and c1.n == run.n
        joined |= joins
        tot = run.n + joins
        nxt = None
        if i < len(c["levels"]):
            f, rate, t, a, mp = c["levels"][i]
            nxt = Code(tot - f, rate, a, t, mp)
        bounds.append((run, joins, tot, nxt, c["pow"][i]))
        run = nxt
    if not (joined and c1.ok and all(b[0].ok for b in bounds)):
        return None
    e0, e1, L0, L1, N = EPS[0], EPS[1], c0.L, c1.L, 2 ** n
    index = []
    for run, joins, _, nxt, p in bounds:
        sets = [run, c1] if joins else [run]
        index.append((max(s.alpha ** s.t for s in sets) + Fr((nxt.L if nxt else 1) * (sum(s.t for s in sets) + 1), QI)) / 2 ** p)
    return {
        "samples": Fr(comb(L0, 2) * (c0.n + 6 + 6) + comb(L1, 2) * (c1.n + 7 + 6), QI),
        "batching weights": max(113 * e0, 107 * e1) / 2 ** g["w"],
        "ring point": 511 * e1 / 2 ** g["r"],
        "slot round": max(3 * e0, 2 * e1) / 2 ** g["slot"],
        "key-side weights": 17 * e0 / 2 ** g["phi"],
        "key-list queries": (Fr(64 * N - 1, 2 ** 22) ** c["t"] + c["t"] * e1) / 2 ** c["reg"],
        "key-list round": 2 * e1 / 2 ** g["key"],
        "exponent bases": Fr(c["width"] + 2 ** 23 + 2 * N + 86 + 2 ** 15 + 2 ** (c["lr"] + 1), QI) / 2 ** c["r0"],
        "cell twist": Fr(2 ** 22 * L0 * L1, QI),
        "link twist": Fr(2 ** 23 * L0 * L1, QI),
        "digest point": Fr(2 ** 15, QI),
        "other rounds": Fr(127 * L0 * L1, QI),
        "batching claims": Fr(9 * max(L0, L1), QI),
        "ring switch": Fr((2 ** 32 + 2 ** 31) * max(L0, L1), QI),
        "folds and join": max([c0.fold + Fr(9 * L1, QI), c1.fold] + [b[0].fold + (Fr(b[0].L * L1, QI) if b[1] else 0) for b in bounds]),
        "outside sample": max(Fr(b[3].L ** 2 * 2 ** (b[2] - 1), QI) for b in bounds if b[3]),
        "queries": max(index),
        "final round": Fr(2, QI),
    }, (L0, L1)


def inner_meets(n, c, g):
    e = inner_errors(n, c, g)
    return e is not None and max(e[0].values()) <= INNER


def inner():
    ok, failed = True, 0
    rows = {n: inner_errors(n, c, NONCES) for n, c in CLASSES.items()}
    print("inner proof: eps", bits(EPS[0]), bits(EPS[1]), "lists", {n: r[1] for n, r in rows.items()})
    print("queries to the key list and their grinding bits:", {n: (c["t"], c["reg"]) for n, c in CLASSES.items()})
    for name in rows[8][0]:
        print(name, *[bits(rows[n][0][name], 2) for n in rows])
    for n, c in CLASSES.items():
        ok &= inner_meets(n, c, NONCES)
        controls = [(c, {**NONCES, k: v - 1}) for k, v in NONCES.items()]
        controls += [({**c, k: c[k] - 1}, NONCES) for k in ("t", "r0")]
        controls += [({**c, "g0": c["g0"][:3] + (c["g0"][3] - 1,) + c["g0"][4:]}, NONCES)]
        for cc, g in controls:
            ok &= not inner_meets(n, cc, g)
            failed += 1
    for J in (6, 24):
        print("fold of", J, "claims", bits(Fr(J - 1, QI), 2), bits(Fr(2, QI), 2))
    print("controls that missed the target:", failed)
    return ok


if __name__ == "__main__":
    good = outer() & inner()
    print("PASS" if good else "FAIL")
    sys.exit(0 if good else 1)
