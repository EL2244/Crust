#!/usr/bin/env python3
"""catalogue.py: comb shapes and near misses; writes NistP/Scalar/CombShapes/*.lean and NistP/Scalar/CombCatalogue.lean"""
import os, random, sys
sys.dont_write_bytecode = True
from combs import *
from schedule import ORDER, Schedule, shape

half = lambda L: {"kind": "half", "digits": L}
blocks = lambda A, T: [(min(T, 520 // A - s), A) for s in range(0, 520 // A, T)]
H = F(1, 2)
SHAPES = [
    chain("chain_13x6", "p521", blocks(13, 6), top=True, doc="Classical signed comb, 13 columns, tables of 6 teeth, entries added one by one, the lowest table last."),
    chain("chain_2x6", "p521", blocks(2, 6), top=True, doc="Classical signed comb, 2 columns, tables of 6 teeth."),
    chain("chain_2x7", "p521", blocks(2, 7), top=True, doc="Classical signed comb, 2 columns, tables of 7 teeth."),
    chain("chain_20_low7", "p521", [(7, 20)] * 3 + [(6, 17)], doc="Multi-comb of 20 columns, the set of 17 columns at the top."),
    chain("chain_20_low6", "p521", [(6, 17)] + [(7, 20)] * 3, doc="Multi-comb of 20 columns, the set of 17 columns at the bottom."),
    chain("pairs_2x6", "p521", [(6, 2)] * 43 + [(3, 2)], levels=1, doc="Two columns of 44 entries, added in pairs and then in a chain."),
    chain("fours_2x6", "p521", [(6, 2)] * 43 + [(3, 2)], levels=2, doc="Two columns of 44 entries, two levels of a tree and then a chain."),
    chain("tree_2x6", "p521", [(6, 2)] * 43 + [(3, 2)], levels=6, doc="Two columns of 44 entries, each column a whole tree."),
    columns4("columns_7776", "p521", [(7, 20), (7, 19), (7, 19), (6, 20)], doc="Columns of four entries without a doubling."),
    columns4("columns_7776_ragged", "p521", [(7, 20), (7, 19), (7, 20), (6, 18)], doc="Columns of four entries without a doubling, the second column with three."),
    columns4("columns_9999", "p521", [(9, 15), (9, 14), (9, 14), (9, 15)], doc="Columns of four entries without a doubling, tables of 9 teeth."),
    columns4("columns_7776_paired", "p521", [(7, 20), (7, 19), (7, 19), (6, 20)], pairs=((0, 3), (1, 2)),
             doc="Columns of four entries, the two longer sets in one pair."),
    lanes("lanes8_double_add", "p521", 8, [6] + [5] * 12, half(528), H, "dbl", doc="Eight lanes with shared tables, joined by doubling and adding."),
    lanes("lanes8_fused_opp", "p521", 8, [6] + [5] * 12, half(528), H, "opp", doc="Eight lanes, joined by a fused 2R + A that is right for A = -R."),
    lanes("lanes8_fused", "p521", 8, [6] + [5] * 12, half(528), H, "fused", doc="Eight lanes, joined by (R + A) + R."),
    lanes("lanes8_offset159", "p521", 8, [5] * 12 + [6], half(521), H, "fused", pattern=(1, 1, 1, 1, -1, 1, 0, 1),
          doc="Eight lanes joined by (R + A) + R, the top tooth being 2^520/159 times G/2, with signs + + + + - + 0 +."),
    lanes("lanes8_offset191", "p521", 8, [5] * 12 + [6], half(521), H, "dbl", pattern=(1, 1, 1, 1, 1, 1, 0, 1),
          doc="Eight lanes joined by doubling and adding, the top tooth being 2^520/191 times G/2, with signs + + + + + + 0 +."),
    lanes("columns6_offset63", "p521", 6, [10] * 7 + [9, 8], {"kind": "offset", "c": (2**522 + 1 - ORDER["p521"]) // 2}, H, "opp",
          offset=F(-1, 63), zero=False, doc="Six columns joined by a fused 2R + A, every entry of the top table having -G/63 besides."),
    lanes("columns6_plain", "p521", 6, [10] * 7 + [9, 8], half(522), H, "opp", zero=False, doc="Six columns joined by a fused 2R + A, without an offset."),
    two_columns("two_columns_95", [8] * 6 + [9, 9], 0x95, doc="Four lanes of two columns, top tooth 2^520/43 times G/2 with the signs 0x95."),
    two_columns("two_columns_55", [8] * 6 + [9, 9], 0x55, doc="Four lanes of two columns, top tooth -2^520/85 times G/2 with the signs 0x55."),
    eights("trees8_spare6", 6, doc="Eight columns as trees of eight; set 6 gives up its place in the last column."),
    eights("trees8_spare5", 5, doc="Eight columns as trees of eight; set 5 gives up its place in the last column."),
    eights("trees8_low_last", None, doc="Eight columns as trees of eight; the lowest ten digits are added last."),
    lanes("p384_lanes8_double_add", "p384", 8, [6] * 8, {"kind": "odd", "digits": 384}, F(1), "dbl", doc="Eight lanes with shared tables, joined by doubling and adding."),
    lanes("p384_lanes8_fused_opp", "p384", 8, [6] * 8, half(384), H, "opp", doc="Eight lanes, joined by a fused 2R + A that is right for A = -R, without an offset."),
]


def witness(S, i, rel):
    """an x of the range for which the combination rel of step i vanishes as an integer"""
    val = lambda x: values(S, x, i, rel)
    L = S.hi.bit_length(); c0 = val(0)
    ts = sorted(((p, val(1 << p) - c0) for p in range(L) if val(1 << p) != c0), key=lambda t: t[1] & -t[1])
    low = [c & -c for _, c in ts] + [0]
    r = random.Random(1)
    for _ in range(10000):
        st = [(-c0, r.randrange(S.lo, S.hi))]
        for (p, c), g in zip(ts, low[1:]):
            new = {}
            for v, x in st:
                for w, y in r.sample([(v, x & ~(1 << p)), (v - c, x | 1 << p)], 2):
                    if w % g == 0 if g else w == 0: new.setdefault(w, y)
            st = list(new.items())
        for _, x in st:
            if S.lo <= x <= S.hi and min(S.scalars(x)) > 0: return x
    raise ValueError("no witness")


def values(S, x, i, rel):
    sg = lambda s: 1 if s == "+" else -1 if s == "-" else -sg(int(s[1:])) if isinstance(s, str) else 2 * (x >> s & 1) - 1
    regs = []
    for s in S.d["steps"][:i]:
        if s[0] == "look":
            top, low = S.tables[s[1]]
            regs.append(sum(sg(b) * c for b, c in zip([s[2]] + s[3], [top] + low)))
        else: regs.append(sum(a * regs[r] for a, r in shape(s)[0]))
    return sum(a * regs[r] for a, r in rel)


def settle(d):
    """(schedule with its exceptions listed, a scalar that breaks a near miss or None)"""
    S = Schedule(d); bad = S.check(); open_ = [b for b in bad if b[2] is None]
    if open_ or any(0 in S.scalars(b[2]) for b in bad):
        d["zero"] = False
        d["steps"][d["out"]] = [x for x in d["steps"][d["out"]] if x != "z"]
        S = Schedule(d); bad = S.check()
    if open_: return S, max(S.scalars(witness(S, *open_[0][:2])))
    d["except"] = [hex(max(S.scalars(x))) for x in sorted({b[2] for b in bad})]
    return S, None


if __name__ == "__main__":
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "NistP", "Scalar")
    os.makedirs(os.path.join(out, "CombShapes"), exist_ok=True)
    def write(f, t):
        if os.path.exists(f) and open(f).read() == t: return
        if "--check" in sys.argv: sys.exit("differs: " + os.path.relpath(f))
        open(f, "w").write(t); print("wrote", f)
    mods, heads = [], []
    for d in SHAPES:
        S, miss = settle(d)
        heads.append(S.headline(bool(miss)))
        m = "".join(w.capitalize() for w in d["name"].split("_")); mods.append(m)
        write(os.path.join(out, "CombShapes", m + ".lean"), S.lean(miss).replace("schedule.py", "catalogue.py") + "\n")
    write(os.path.join(out, "CombCatalogue.lean"), "\n".join(
        ["import NistP.Scalar.CombSpec", "import NistP.Spec.P384", "import NistP.Spec.P521"] + ["import NistP.Scalar.CombShapes." + m for m in mods] +
        ["", "/-! # A catalogue of comb shapes, with the scalars that break the near misses\n\nP-521 unless the name says otherwise. Generated by tools-schedule/catalogue.py. -/", "namespace NistP.Sched", "", "set_option exponentiation.threshold 600", ""] + heads + ["end NistP.Sched", ""]))
