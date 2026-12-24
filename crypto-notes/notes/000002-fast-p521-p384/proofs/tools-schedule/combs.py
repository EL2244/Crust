#!/usr/bin/env python3
"""Comb shapes as schedules."""
from fractions import Fraction as F
from schedule import Builder


def places(sets, order):
    """lowest place of each set (teeth, columns); order lists the sets from the lowest digits up"""
    base, b = [0] * len(sets), 0
    for q in order: base[q] = b; b += sets[q][0] * sets[q][1]
    return base, b


def columns4(name, curve, sets, doc="", zero=True, pairs=((0, 1), (2, 3))):
    """Four tables (teeth, columns); place base + columns u + j is tooth u of column j; no doubling:
    R := (R + (E0 + E1)) + (R + (E2 + E3)). The sets lie from the top digits down."""
    base, L = places(sets, (3, 2, 1, 0))
    B = Builder(name, curve, {"kind": "odd", "digits": L}, doc, zero)
    T = [B.table([1 << base[q] + c * u for u in range(t)]) for q, (t, c) in enumerate(sets)]
    R = None
    for j in range(max(c for _, c in sets) - 1, -1, -1):
        E = {q: B.look(T[q], [base[q] + c * u + j for u in range(t)]) for q, (t, c) in enumerate(sets) if j < c}
        e = list(E.values())
        if len(e) == 1: A = e
        elif len(e) == 2: A = [B.add(*e)]
        elif len(e) == 3: A = [B.add(e[0], e[1]), e[2]]
        else: A = [B.add(E[a], E[b]) for a, b in pairs]
        R = B.col(R, *A) if R is not None else A[0] if len(A) == 1 else B.add(*A)
    return B.done(last_may_vanish=zero)


def chain(name, curve, sets, order=None, doc="", zero=True, top=False, levels=0):
    """The classical multi-comb: columns from the top, a doubling between them, the entries of a column added one by one
    from the last set of order down (after levels rounds of sums of neighbours). top: one more digit, always +, starts the sum."""
    order = order or range(len(sets))
    base, L = places(sets, order)
    C = max(c for _, c in sets)
    B = Builder(name, curve, {"kind": "odd", "digits": L + top}, doc, zero)
    T = [B.table([1 << base[q] + c * u for u in range(t)]) for q, (t, c) in enumerate(sets)]
    R = B.look(B.table([1 << L - C + 1]), ["+"]) if top else None
    for j in range(C - 1, -1, -1):
        if j < C - 1: R = B.dbl(R)
        E = [B.look(T[q], [base[q] + c * u + j for u in range(t)]) for q, (t, c) in reversed(list(enumerate(sets))) if j < c]
        for _ in range(levels): E = [B.add(a, b) for a, b in zip(E[::2], E[1::2])] + E[len(E) // 2 * 2:]
        for e in E: R = e if R is None else B.add(R, e)
    return B.done(last_may_vanish=zero)


def lanes(name, curve, W, teeth, recoding, unit, join, doc="", zero=True, pattern=None, offset=None):
    """W lanes (or columns) share the tables: lane j has the bit positions W u + j; its entries are added as a tree; then
    R := 2 R + A_j by join = 'dbl' (doubling and addition), 'fused', or 'opp' (fused, right for A = -R).
    pattern: the top tooth is 2^N / c, c = sum p_j 2^j, with the sign p_j times that of bit N (absent for p_j = 0), N = W (teeth - 1).
    offset: a multiple of G that every entry of the last set has besides."""
    B = Builder(name, curve, recoding, doc, zero)
    start = [sum(teeth[:i]) for i in range(len(teeth))]
    U = sum(teeth); N = W * (U - 1)
    w = lambda u: unit * (1 << W * u)
    T = [B.table([w(s + u) for u in range(t)]) for s, t in zip(start, teeth)][:-1] if pattern or offset else None
    if T is None: T = [B.table([w(s + u) for u in range(t)]) for s, t in zip(start, teeth)]
    else:
        B.d["tables"].pop()
        low = [w(u) for u in range(start[-1], U - (1 if pattern else 0))]
        if offset: T.append(B.table(low + [offset]))
        else:
            c = sum(p << j for j, p in enumerate(pattern))
            T.append(B.table(low + [unit * F(1 << N, c)]))
            if 0 in pattern: T0 = B.table(low)
    A = []
    for j in range(W):
        E = [B.look(T[i], [W * (s + u) + j for u in range(t)]) for i, (s, t) in enumerate(zip(start[:-1], teeth))]
        last = [W * u + j for u in range(start[-1], U)]
        if offset: E.append(B.look(T[-1], last + ["+"]))
        elif not pattern: E.append(B.look(T[-1], last))
        elif pattern[j]: E.append(B.look(T[-1], last[:-1] + [N if pattern[j] > 0 else "~%d" % N]))
        else: E.append(B.look(T0, last[:-1]))
        A.append(B.tree(E))
    R = A[-1]
    for a in reversed(A[:-1]):
        R = B.add(B.dbl(R), a) if join == "dbl" else B.dbladd(R, a) if join == "fused" else B.dbladd(R, a, "opp")
    return B.done(last_may_vanish=zero)


def two_columns(name, teeth, pattern, doc="", zero=True):
    """P-521, four lanes of two columns: bit positions 8 v + 2 j + c, v < 65, and a top tooth 2^520 / c with signs by the bits of pattern;
    a lane's sum is 2 A_1 + A_0 (right for A_1 = -A_0), the join R := 4 R + L_j."""
    p = [1 if pattern >> i & 1 else -1 for i in range(8)]; c = sum(x << i for i, x in enumerate(p))
    B = Builder(name, "p521", {"kind": "half", "digits": 521}, doc, zero)
    start = [sum(teeth[:i]) for i in range(len(teeth))]
    T = [B.table([F(1 << 8 * v, 2) if v < 65 else F(1 << 520, 2 * c) for v in range(s, s + t)]) for s, t in zip(start, teeth)]
    def column(i):
        return B.tree([B.look(T[q], [8 * v + i if v < 65 else 520 if p[i] > 0 else "~520" for v in range(s, s + t)])
                       for q, (s, t) in enumerate(zip(start, teeth))])
    S = [B.dbladd(column(2 * j + 1), column(2 * j), "opp") for j in range(4)]
    R = S[3]
    for s in reversed(S[:3]): R = B.add(B.dbl(B.dbl(R)), s)
    return B.done(last_may_vanish=zero)


def eights(name, spare, doc="", zero=True):
    """P-521, 522 digits: eight sets of eight teeth in eight columns, each column a tree, and two entries for the even and the odd
    ones of the lowest ten digits. In column 0 the even entry changes places with that of the set spare; the two entries left over
    are added to each other and then, last, to the sum."""
    B = Builder(name, "p521", {"kind": "odd", "digits": 522}, doc, zero)
    T = [B.table([1 << 10 + 64 * (7 - m) + 8 * u for u in range(8)]) for m in range(8)]
    low = [B.look(B.table([1 << 2 * u + h for u in range(5)]), [2 * u + h for u in range(5)]) for h in (0, 1)]
    R = None
    for j in range(7, -1, -1):
        E = [B.look(T[m], [10 + 64 * (7 - m) + 8 * u + j for u in range(8)]) for m in range(8)]
        if j == 0 and spare is not None: E[spare], low[0] = low[0], E[spare]
        s = B.tree(E)
        R = s if R is None else B.add(B.dbl(R), s)
    B.add(R, B.add(*low))
    return B.done(last_may_vanish=zero)
