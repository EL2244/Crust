#!/usr/bin/env python3
"""Exact round errors of flat Moraine: the whole and half forms at category 3, and the registered form.

Run from code/calc:

    python3 aggregate/flat-rounds.py

It prints the figures of proofs/aggregate-rounds.md, section 13, and ends with PASS. A control takes away one
query or one bit of grinding. Controls that miss the target are counted, and those with room to spare are named.
"""
from fractions import Fraction as Fr
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, isqrt, log2
from pathlib import Path
import sys

spec = spec_from_file_location("base", Path(__file__).with_name("round-errors.py"))
base = module_from_spec(spec)
spec.loader.exec_module(base)
bits = base.bits

Q, P = 8380417, 2 ** 41 - 1318911
EPS_F = Fr(-(-2 ** 46 // Q), 2 ** 46) ** 9  # the greatest chance of one drawn value of F
EPS_P = Fr(-(-2 ** 64 // P), 2 ** 64) ** 5  # the same for F'
SWITCH = 2 ** 32 + 2 ** 31


def code(n, rate, queries, mp):
    """The code with the least agreement of at least (1 + 1/(2 mp)) sqrt(M d). Its field 'bad' counts bad fold challenges."""
    square = 2 ** (n + rate) * (2 ** n - 1) * (2 * mp + 1) ** 2
    root = isqrt(square)
    root += root * root < square
    c = base.Code(n, rate, -(-root // (2 * mp)), queries, mp)
    c.bad = c.fold * base.QI
    return c


def level(n, rate, queries, grind, before, field):
    """A level's code at the list parameter from 3 to 1,024 that makes its weakest line strongest."""
    def weakest(mp):
        c = code(n, rate, queries, mp)
        return min(field - log2(max(c.bad, c.L ** 2 * 2 ** (before - 1))), grind - queries * log2(c.alpha))
    return code(n, rate, queries, max(range(3, 1025), key=lambda mp: (weakest(mp), -mp)))


def opening(c, field):
    """The lines of the opening, and the codes of the first commitments."""
    e = 2 ** field
    size, rate, t, mp = c["c1"]
    first = [code(size, rate, t, mp)]
    lines = {"batching": Fr(2 * first[0].L, e), "ring switch": Fr(SWITCH * first[0].L, e), "folds": first[0].bad / e}
    if "c2" in c:
        first.append(code(*c["c2"]))
        a, b = first
        lines["batching"] = max(lines["batching"], Fr(2 * b.L, e))
        lines["ring switch"] = max(lines["ring switch"], Fr(SWITCH * b.L, e))
        lines["folds"] = max((a.bad + 2 * b.L) / e, (b.bad + a.L * b.L) / e)
        size += 1
    sets, lines["queries"], lines["outside sample"] = first, Fr(0), Fr(0)
    for i, grind in enumerate(c["pow"]):
        nxt = None
        if i < len(c["levels"]):
            fold, rate, t = c["levels"][i]
            nxt = level(size - fold, rate, t, c["pow"][i + 1], size, field)
            lines["outside sample"] = max(lines["outside sample"], Fr(nxt.L ** 2 * 2 ** (size - 1), e))
            lines["folds"] = max(lines["folds"], nxt.bad / e)
            size -= fold
        count = sum(s.t for s in sets)
        miss = max(s.alpha ** s.t for s in sets) + Fr((nxt.L if nxt else 1) * (count + 1), e)
        lines["queries"] = max(lines["queries"], miss / 2 ** grind)
        sets = [nxt]
    return first, lines


def rounds(c):
    field, n = c["field"], c["n"]
    e = 2 ** field
    first, lines = opening(c, field)
    big = first[0].L
    lines["first sample"] = Fr(comb(big, 2) * (n + c["lj"] + 6), e)
    lines["first draw"] = ((n + 8) * EPS_F + 4095 * EPS_P) / 2 ** c["g2"]
    lines["ring round"] = 2 * EPS_F + 2 * EPS_P
    lines["bases"] = Fr(2 ** c["row bits"] + c["r"], e) / 2 ** c["g6"]
    lines["trees and tables"] = Fr((n + 6) * big, e)
    if c["lj"] == 13:
        lines["Boolean half"] = Fr(127 * big, e)
    if "c2" in c:
        position = Fr(-(-2 ** 51 // 1023), 2 ** 64)
        lines["weights of the key rows"] = EPS_F
        lines["second sample"] = Fr(comb(first[1].L, 2) * (n + 9), e)
        lines["key queries"] = (((2 ** (n + 6) - 1) * position) ** c["tq"] + (c["tq"] + 1) * (EPS_F + EPS_P)) / 2 ** c["gr"]
        lines["sides, twist, tree of powers"] = Fr(22, e)
    return [x.L for x in first], lines


def flat(n, lj, lo, kw, rate, t, levels, pow_):
    return dict(field=256, target=203, n=n, lj=lj, r=2 + n // 2, g2=11, g6=12, c1=(lo + lj - kw, rate, t, 64),
                levels=levels, pow=pow_, **{"row bits": 64})


def registered(category, n, top, tree, c1, c2, levels, pow_, lists=(64, 64)):
    one = category == 1
    return dict(field=192 if one else 256, target=142 if one else 203, n=n, lj=13, r=9 if n == 14 else 1 + n // 2,
                g2=0 if one else 11, g6=top - (49 if one else 52), tq=tree[0], gr=tree[1],
                c1=(c1[0] + 13, c1[1], c1[2], lists[0]), c2=c2 + (lists[1],), levels=levels, pow=pow_, **{"row bits": top})


FORMS = {
    "whole, category 3": [
        flat(6, 13, 0, 0, 8, 46, [(4, 10, 37)], [20, 19]),
        flat(8, 13, 2, 0, 7, 52, [(4, 9, 41), (3, 12, 31)], [22, 19, 18]),
        flat(10, 13, 3, 0, 7, 52, [(4, 11, 33), (4, 14, 26)], [22, 22, 22])],
    "half, category 3": [
        flat(6, 10, 2, 3, 12, 31, [], [18]),
        flat(8, 10, 5, 3, 10, 37, [(4, 12, 31)], [19, 18]),
        flat(10, 10, 6, 3, 9, 41, [(4, 13, 28)], [19, 22])],
    "registered, category 1": [
        registered(1, 6, 68, (11, 22), (0, 7, 35), (11, 9, 27), [(4, 9, 27), (3, 12, 21)], [21, 21, 17]),
        registered(1, 8, 70, (14, 17), (2, 6, 40), (13, 8, 30), [(4, 9, 27), (4, 12, 21)], [23, 21, 17]),
        registered(1, 10, 70, (17, 24), (4, 6, 40), (15, 9, 27), [(4, 9, 27), (4, 12, 20), (3, 14, 18)], [23, 21, 23, 17], (64, 35)),
        registered(1, 12, 71, (24, 23), (6, 6, 39), (17, 7, 34), [(5, 8, 30), (4, 12, 20), (4, 14, 17)], [26, 23, 23, 24], (56, 56)),
        registered(1, 14, 71, (39, 26), (7, 6, 39), (18, 7, 34), [(5, 9, 26), (4, 12, 20), (4, 15, 16)], [26, 26, 23, 24], (45, 45))],
    "registered, category 3": [
        registered(3, 6, 68, (17, 17), (0, 7, 53), (10, 10, 37), [(5, 10, 37)], [19, 19]),
        registered(3, 8, 70, (21, 15), (2, 6, 61), (13, 8, 46), [(4, 8, 46), (4, 12, 31)], [21, 20, 18]),
        registered(3, 10, 70, (26, 22), (3, 7, 52), (14, 8, 46), [(5, 10, 37), (4, 13, 28)], [22, 19, 22]),
        registered(3, 12, 71, (36, 24), (6, 5, 72), (16, 8, 45), [(5, 8, 45), (4, 12, 30), (3, 15, 24)], [24, 24, 24, 24]),
        registered(3, 14, 71, (60, 24), (8, 5, 72), (18, 7, 52), [(5, 8, 45), (4, 11, 33), (4, 15, 24)], [24, 24, 23, 24])],
}


def meets(c):
    return max(rounds(c)[1].values()) <= Fr(1, 2 ** c["target"])


def controls(c):
    less = lambda x, i: x[:i] + type(x)([x[i] - 1]) + x[i + 1:]
    out = [(k, {**c, k: c[k] - 1}) for k in ("g2", "g6", "tq", "gr") if c.get(k, 0) > 0]
    out += [("queries of " + k, {**c, k: less(c[k], 2)}) for k in ("c1", "c2") if k in c]
    out += [(f"pow_{i}", {**c, "pow": less(c["pow"], i)}) for i in range(len(c["pow"]))]
    out += [(f"queries of level {i}", {**c, "levels": c["levels"][:i] + [less(v, 2)] + c["levels"][i + 1:]})
            for i, v in enumerate(c["levels"])]
    return out


if __name__ == "__main__":
    good = True
    for name, classes in FORMS.items():
        rows = [rounds(c) for c in classes]
        print(name, ": lists", [r[0] for r in rows], ", least line", bits(max(max(r[1].values()) for r in rows), 2))
        for key in rows[-1][1]:
            print("  ", key, bits(max(r[1].get(key, Fr(0)) for r in rows), 2))
        missed, room = 0, []
        for c in classes:
            good &= meets(c)
            for label, changed in controls(c):
                if meets(changed):
                    room.append((c["n"], label))
                else:
                    missed += 1
        print("   controls that missed the target:", missed, "; one less still meets it:", room)
        good &= missed > len(room)
    print("PASS" if good else "FAIL")
    sys.exit(0 if good else 1)
