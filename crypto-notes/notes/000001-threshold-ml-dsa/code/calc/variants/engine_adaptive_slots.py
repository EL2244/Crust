"""Yedoma on slots under falls and quantum queries (proofs/exact-on-slots-adaptive.md).

Run: python3 engine_adaptive_slots.py        (under two minutes)
1. Exact distances for packed places under falls, modulo 11. 2. Factors and bytes. 3. Terms that add.
"""
import sys
from itertools import combinations
from math import comb, log2
from pathlib import Path

import engine_adaptive_exact as EA
import exact_slots_costs as SC

HERE, done = Path(__file__).resolve().parent, []
def say(good, text): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

p = EA.p = 11
EA.INV = INV = [0] + [pow(x, -1, p) for x in range(1, p)]
plain = EA.rref
EA.rref = lambda A, m=p: plain(A, m)
add, num, scale = EA.add, EA.num, EA.scale
def through(zeros, at, x):
    """The polynomial with these zeros and the value 1 at the point at, read at x."""
    out = 1
    for z in zeros: out = out * (x - z) * INV[(at - z) % p] % p
    return out


class Packed(EA.Game):
    """M parties at 1..M and k slots at 0, -1, ... Round 0 opens y, round 1 opens y + c s, round 2 opens s, each in all slots under covers.
    real: the protocol. late: the shift is made at the closing, and moves under a cover when its holder falls. B: members of B add it as they send."""
    def __init__(g, prog, mode, plan, path):
        g.M, g.f, g.k = prog; g.mode, g.plan, g.path, g.at, g.mass = mode, plan, path, 0, 1.0
        g.all, g.slots = range(1, g.M + 1), [-s % p for s in range(g.k)]
        g.sets = list(combinations(g.all, g.f)); half = g.M // 2
        anchors = [a for part in (g.all[:half], g.all[half:]) for a in combinations(part, g.k)]
        g.keys = sorted({tuple(sorted(a + (x,))) for a in anchors for x in g.all if x not in a})
        g.ids, g.sub, g.seen, g.public, g.C, g.flags = {}, {}, [], [], set(), set()
        g.view, g.sent, g.more, g.delta, g.shut = {j: (plan.get("M", {}).get(j, 0),) for j in g.all}, {}, {}, {}, set()
    def z(g, B, j): return through(g.slots + [l for l in g.all if l not in B], B[0], j)
    def point(g, name, s, x):
        out = {}
        for U in g.sets: EA.into(out, g.var(name, s, U), through(U, g.slots[s], x))
        return out
    def form(g, r, view, get):
        c = (1 + 2 * view[0] + view[1]) % (p - 1) + 1 if r == 1 else 0
        return [get("y", s) if r == 0 else get("s", s) if r == 2 else add(get("y", s), get("s", s), c) for s in range(g.k)]
    def true(g, r, view): return g.form(r, view, lambda n, s: g.point(n, s, g.slots[s]))
    def shown(g, r, view): return g.true(r, view) if g.mode == "real" else g.form(r, view, lambda n, s: g.var("other", n, s))
    def spread(g, lab, zeros):
        """The points of the polynomial of degree under M that has the shifts on the slots and these zeros."""
        d, out = [add(a, b, -1) for a, b in zip(g.shown(*lab), g.true(*lab))], {j: {} for j in g.all}
        for s, a in enumerate(g.slots):
            for j in g.all: EA.into(out[j], d[s], through(list(zeros) + [b for b in g.slots if b != a], a, j))
        return out
    def cover(g, B, lab):
        if (B, lab) not in g.more:
            g.more[B, lab] = {}
            if g.C & set(B): g.see(("cover", B, lab), g.var("cover", B, lab))
        return add(g.var("cover", B, lab), g.more[B, lab])
    def close(g, lab, last=None):
        A = set(g.sent[lab]) - g.C
        if lab in g.shut or len(A) < g.M - len(g.C) - g.k + 1: return
        g.shut.add(lab)
        if g.mode == "late" and not (last in g.C and g.plan.get("blind")): g.delta[lab] = g.spread(lab, sorted(g.C - {last} | A - {last})[:g.M - g.k])
    def send(g, r, j):
        if j in g.C or len(g.view[j]) != min(r, 1) + 1 + (r == 2): return
        lab = (r, g.view[j]); g.sent.setdefault(lab, []).append(j); g.close(lab, j)
        a = {}
        for s, x in enumerate(g.form(r, g.view[j], lambda n, s: g.point(n, s, j))): EA.into(a, x, through([b for b in g.slots if b != g.slots[s]], g.slots[s], j))
        for B in g.keys:
            if j in B: EA.into(a, g.cover(B, lab), g.z(B, j))
        if g.mode == "B" and j in g.plan["B"]: EA.into(a, g.spread(lab, [l for l in g.all if l not in g.plan["B"]][:g.M - g.k])[j])
        g.see((r, j), add(a, g.delta.get(lab, {}).get(j, {})))
    def fall(g, j):
        old = set(g.C); g.C.add(j); g.public.append(("fall", j))
        for lab in g.sent:
            g.close(lab, j)
            d = g.delta.get(lab)
            if d and d[j] and g.plan.get("move", 1):
                B = next(B for B in g.keys if j in B and not old & set(B)); g.more.setdefault((B, lab), {}); t = scale(d[j], INV[g.z(B, j)])
                g.more[B, lab] = add(g.more[B, lab], t)
                for l in g.all: d[l] = add(d[l], t, -g.z(B, l))
        for B in g.keys:
            if j in B and not old & set(B):
                for lab in g.sent: g.more.setdefault((B, lab), {}); g.see(("cover", B, lab), add(g.var("cover", B, lab), g.more[B, lab]))
        for U in g.sets:
            if j not in U and old <= set(U):
                for n in "ys":
                    for s in range(g.k): g.see((n, s, U), g.var(n, s, U))
    def run(g):
        for r in range(3):
            for act in g.plan.get(r, ()) or [("send", j) for j in g.all]:
                if act[0] == "send": g.send(r, act[1])
                else: g.fall(act[1] if isinstance(act[1], int) else act[1][g.public[-1][-1] % len(act[1])])
            for view in sorted({g.view[j] for j in g.all if j not in g.C}):
                e = g.force(g.shown(r, view)[0]) if r == 0 and (r, view) in g.shut else 0
                g.public.append((r, view, e))
                for j in g.all:
                    if g.view[j] == view: g.view[j] = view + ((e + g.plan.get("err", 0) * (r == 0)) % p,)


class Few(Packed):
    """Only the first kk slots hold designated places. The others hold a kept place with the form zero, or nothing if mask is 0."""
    def form(g, r, view, get):
        kk = g.plan["kk"]
        return Packed.form(g, r, view, get)[:kk] + [get(("m", r), s) if g.plan.get("mask", 1) else {} for s in range(kk, g.k)]
    def spread(g, lab, zeros):
        kk = g.plan["kk"]; d, out = [add(a, b, -1) for a, b in zip(g.shown(*lab), g.true(*lab))][:kk], {j: {} for j in g.all}
        for s, a in enumerate(g.slots[:kk]):
            for j in g.all: EA.into(out[j], d[s], through([l for l in g.all if l not in g.plan["B"]] + [b for b in g.slots[:kk] if b != a], a, j))
        return out
    def fall(g, j):
        old = set(g.C); Packed.fall(g, j)
        for U in g.sets:
            if j not in U and old <= set(U):
                for r in range(3):
                    for s in range(g.plan["kk"], g.k): g.see(("m", r, s, U), g.var(("m", r), s, U))


EA.Game = lambda prog, mode, plan, path: (Few if "kk" in plan else Packed)(prog, mode, plan, path)
S = lambda *js: [("send", j) for j in js]
F = lambda j: [("fall", j)]
LATE = [((4, 1, 2), "nobody falls until the end", {2: S(1, 2, 3, 4) + F(4)}),
        ((4, 1, 2), "the closing sender falls", {0: S(1, 2, 3) + F(3) + S(4)}),
        ((4, 1, 2), "the place closes by a fall", {0: S(1, 2) + F(3) + S(4)}),
        ((4, 1, 2), "a sender falls before the closing", {0: S(1) + F(1) + S(2, 3, 4)}),
        ((4, 1, 2), "split requests, then one side falls", {"M": {4: 1}, 0: S(1, 2, 3, 4) + F(4)}),
        ((4, 1, 2), "an even split, closed by a fall", {"M": {3: 1, 4: 1}, 0: S(1, 2, 3, 4) + F(4)}),
        ((4, 1, 2), "the victim is read off the reply", {1: F((1, 2, 3, 4)) + S(1, 2, 3, 4)}),
        ((4, 1, 2), "a false reply, and a fall after the release", {"err": 3, 1: S(4, 3, 2, 1) + F(2)}),
        ((6, 2, 2), "two holders of the shift fall", {0: S(1, 2, 3, 4, 5, 6) + F(5) + F(6)}),
        ((6, 2, 2), "two that hold back fall, one after the other", {0: S(1, 2, 3) + F(4) + F(5) + S(6)}),
        ((7, 2, 3), "closed with two behind, who send after a fall", {0: S(1, 2, 3, 4, 5) + F(5) + S(6, 7), 2: S(7, 6, 4, 3, 2, 1) + F(1)}),
        ((7, 2, 3), "a fall closes the release, two stay behind", {1: S(1, 2, 3, 4) + F(5), 2: S(1, 2, 3, 4) + F(4)}),
        ((7, 2, 3), "a split of four and three, one falls on each side", {"M": {5: 1, 6: 1, 7: 1}, 0: S(1, 2, 3, 4, 5, 6, 7) + F(5) + F(1)}),
        ((7, 2, 3), "a split of four and three, two of the four fall", {"M": {5: 1, 6: 1, 7: 1}, 0: S(1, 2, 3, 4, 5, 6, 7) + F(1) + F(2)})]
WITH = [((4, 1, 2), "two carry, another falls at the end", {"B": (1, 3), 2: S(1, 2, 3, 4) + F(4)}),
        ((4, 1, 2), "one of the two never sends", {"B": (1, 3), 0: S(1, 2) + F(4), 1: S(1, 2), 2: S(1, 2)}),
        ((4, 1, 2), "the two hold different requests", {"B": (1, 3), "M": {3: 1}, 0: S(1, 2, 3, 4) + F(2)}),
        ((7, 2, 3), "three carry, two others fall", {"B": (2, 4, 6), 0: S(1, 2, 3, 4) + F(5) + S(6, 7), 2: S(1, 2, 3, 4, 6, 7) + F(7)}),
        ((4, 1, 2), "masked fill, one carries, a fall at the end", {"kk": 1, "B": (1,), 2: S(1, 2, 3, 4) + F(4)}),
        ((4, 1, 2), "masked fill, the carrier lags", {"kk": 1, "B": (1,), 0: S(2, 3, 4) + S(1), 2: S(2, 3, 4) + F(3)}),
        ((7, 2, 3), "masked fill, two carry, two fall", {"kk": 2, "B": (2, 6), 0: S(1, 2, 3, 4) + F(5) + S(6, 7), 2: S(1, 2, 3, 4, 6, 7) + F(7)}),
        ((7, 2, 3), "masked fill, both carriers lag for two rounds", {"kk": 2, "B": (6, 7), 0: S(1, 2, 3, 4, 5), 1: S(1, 2, 3, 4, 5), 2: S(1, 2, 3, 4, 5, 6, 7) + F(1)}),
        ((7, 2, 3), "masked fill, both lag, closed by falls", {"kk": 2, "B": (6, 7), 0: S(1, 2, 3) + F(4) + F(5), 1: S(1, 2, 3), 2: S(1, 2, 3, 6, 7)}),
        ((7, 2, 3), "masked fill, one carries, split requests", {"kk": 1, "B": (2,), "M": {7: 1}, 0: S(1, 2, 3, 4, 5, 6, 7) + F(5) + F(1)})]
BAD = [("B", (7, 2, 3), "two carry, and the fill is zero", {"kk": 2, "mask": 0, "B": (2, 6), 2: S(1, 2, 3, 4, 5, 6, 7) + F(7)}),
       ("late", (4, 1, 2), "the shift stays at a party that falls", {"move": 0, 2: S(1, 2, 3, 4) + F(4)}),
       ("late", (7, 2, 3), "no shift at a closing by a fall", {"blind": 1, 0: S(1, 2, 3, 4) + F(5)}),
       ("late", (7, 2, 3), "the same, two of the four fall", {"blind": 1, "M": {5: 1, 6: 1, 7: 1}, 0: S(1, 2, 3, 4, 5, 6, 7) + F(1) + F(2)}),
       ("B", (4, 1, 2), "one carries for two slots", {"B": (1,)}),
       ("B", (4, 1, 2), "a carrier falls", {"B": (1, 3), 2: S(1, 2, 3, 4) + F(3)})]

print("1. Packed places under falls: distance from the real view, on a fresh nonce and key")
for mode, rows in (("late", LATE), ("B", WITH)):
    for size, text, plan in rows:
        X, Y = EA.views((size, "real", plan))[0], EA.views((size, mode, plan))[0]; d, exact = EA.distance(X, Y)
        say(d < 1e-9 and exact, f"{mode}, M, f, slots = {size}, {text}: {d:.3f} over {len(X)} classes of views")
for mode, size, text, plan in BAD:
    d, exact = EA.distance(EA.views((size, "real", plan))[0], EA.views((size, mode, plan))[0])
    say(d > 0.01, f"control, {mode}, {size}, {text}: {'' if exact else 'at least '}{d:.3f}")

AC = {"__name__": "costs"}
exec((HERE / "engine_adaptive_costs.py").read_text().split('print("Controls")')[0], AC)
ROWS = ((4, 1, 2), (7, 2, 3), (10, 3, 4), (13, 4, 5), (21, 8, 5), (25, 8, 9))
print("\n2. Theorem 4, bits on the stock signer and kB sent: guess | as printed | Top on panels that go round | disjoint panels | all send | Top, Low, Release packed, Band from all | erasure: Top from all")
a, y, e1, e2, e3 = SC.wave(1)
say([round(SC.Row(*r).later()["up"]) for r in ROWS] == [77, 73, 71, 62, 72, 46], "the count of the slot file returns its rows 77, 73, 71, 62, 72 and 46")
for M, f, k in ROWS:
    R = SC.Row(M, f, k); base, pk = R.later()["up"], SC.Row(M, f, k, packed=True).later()["up"]
    share, mean = SC.OLD["BAND"][f]; half, band = (f + 1) / M, e3 * share * mean * 23 / 8
    top0, tail = a * -(-6144 // (k * 8 * R.w)) * R.w, e3 * 4416 + band + 3680
    new = lambda t, x: base + (a * 768 * t - top0 + tail * (x - half)) / 1e3
    arcs, b = AC["cyclic"](M, f, f + 1), min(len(x) for x in AC["hitting"](M, f + 1)); g, x = AC["apart"](M, f)
    fill = comb(M - b, k - b) / comb(M - b - f, k - b) if k > b else 1
    print(f"{f} of {M}, {k} slots: %.3f | at most %.3f, %.2f | %.3f, %.2f | %.3f, %.2f | %.3f, %.2f | %.3f, %.2f | 0, %.2f" % (
        log2(sum(comb(M, j) for j in range(f + 1))), log2(arcs * fill), base, log2(arcs), new(half, half), log2(x), new(1 / g, 1 / g), log2(M / (M - f)), new(1, 1),
        log2(comb(M, f) / comb(M - k, f)), pk + band * (1 - half) / 1e3, new(1, half)))
print("Top, Low and Release in k' slots, masked fill, Band from all: k': bits, kB")
for M, f, k in ROWS:
    R = SC.Row(M, f, k, packed=True); share, mean = SC.OLD["BAND"][f]; band = e3 * share * mean * 23 / 8
    sent = lambda j: a * -(-6144 // (j * 8 * R.w)) * R.w + e3 * -(-1536 // j) * 23 / 8 + (-(-768 // j) - (-512 // j)) * 23 / 8
    print(f"{f} of {M}:", "; ".join("%d: %.3f, %.2f" % (j, log2(comb(M, f) / comb(M - j, f)), R.later()["up"] + (sent(j) - sent(k) + band * (1 - (f + 1) / M)) / 1e3) for j in range(2, min(k, 4) + 1)))
print("masks of the fill among 25, core-seconds on AES:", {j: round(float((a * 6144 + (e3 * 1536 + 1280) * 40) * (9 - j) / j * comb(24, 8) / SC.CO.AES), 1) for j in (2, 3, 4)}, "; a start of the chains, kB sent:", round((64 + 1568 + 24 * (1568 + 32)) / 1e3))
print("any T of M online, all of O send: bits, kB before and after; erasure")
for M, f, k in ROWS:
    T = 2 * f + 1; base = SC.Row(M, f, k, T).later()["up"]; share, mean = SC.OLD["BAND"][f]
    print(f"{T} of {M}: %.3f, %.2f, %.2f; %.2f" % (log2(comb(M, f) / comb(T - 1, f)), base, base + ((e3 * 4416 + e3 * share * mean * 23 / 8 + 3680) * f / T + 32 * (T - 1)) / 1e3, base + 32 * (T - 1) / 1e3))

print("\n3. Terms that add, log2")
Q, P = 8380417, 1021
# Calls, tests and short verdicts: exact-on-slots.md, sections 4 and 5. Keys of covers: 11,792 among 25, and at most 102 at each of 13 holders (its Table 3).
PS = log2(25 / 17), log2(comb(25, 8) / comb(21, 8)), log2(comb(25, 8) / comb(16, 8)), log2(arcs * fill)      # among 25: all send, four slots with masked fill, all packed, as printed
link, key, core = Q ** -9.0 + P ** -20.0 + (Q + 1) * 2.0 ** (43 - 256), 2.0 ** -128, 2.0 ** -123.6      # core: the middle term in exact_seeds_rates.out
for M, f, k, call, kmin in ((13, 4, 5, -251, Q ** 11), (21, 8, 5, -248.9, Q ** 11), (25, 8, 9, -251, Q ** 11), (25, 8, 9, -248.9, Q ** 11), (25, 8, 9, -251, 2.0 ** 159.9)):
    once, tests, lk, n = 3 * 2.0 ** -256 + 2.0 ** (128 + call), 2.0 ** 73 * (2.0 ** -256 + 1 / kmin), 2.0 ** 64 * link, comb(M, f)
    hidden = lambda c: tests + ((M - f) * (M - f - 1) + 1 + c) * key      # each end of a pair may hold a key of its own
    cell = lambda c: once + (M * (M - 1) + 2) * key + n * (hidden(c) + lk + key + 1.07 * (core + hidden(c)))
    print(f"{f} of {M}, a call at 2^{call}, a test at 2^%.1f: Theorem 3 %.2f; Theorem 4 (b) %.2f, and %.2f with no keys of covers" % (-log2(kmin), log2(once + tests + lk + 1.07 * core + 4 * key), log2(cell(M - f - k)), log2(cell(0))))
    if M == 25: print("    Theorem 4 (a) at P of 0.6, 2.5, 6.4 and 8.4 bits:", ", ".join("%.1f" % log2(once + tests + lk + 4 * key + 1.07 * 2 ** x * (core + tests)) for x in PS))
src = (HERE / "engine_quantum_terms.py").read_text().split("def table_yedoma")[0]
assert src.count("seeds, th = R + sets,") == 1 and src.count("P_ = log2(N / (N - f)) + THETA") == 1 and src.count("log2((N - f) * (N - f - 1) + 1) + adv)") == 1 and src.count("log2(N * (N - 1) + 1) + adv)") == 1
src = src.replace("seeds, th = R + sets,", "seeds, th = R + add(sets, COV),").replace("P_ = log2(N / (N - f)) + THETA", "P_ = BITS + THETA").replace("log2((N - f) * (N - f - 1) + 1) + adv)", "log2((N - f) * (N - f - 1) + 1 + MORE) + adv)").replace("log2(N * (N - 1) + 1) + adv)", "log2(N * (N - 1) + 1 + MORE + f * (MORE > 0)) + adv)")
QT = {"__name__": "terms"}; exec(src, QT)
QT.update(COV=-1e9, BITS=log2(25 / 17), MORE=0); r = QT["yedoma"](25, 8, 128, 64, False)
say([QT["up"](r[i]) for i in (1, 3, 4, 6)] == ["-54.8", "-49.3", "-46.5", "-46.6"], "with no covers the quantum count returns its row for 8 of 25: %s" % [QT["up"](r[i]) for i in (1, 3, 4, 6)])
print("quantum, Q = 2^128, D = 2^64: static; Theorem 3; Theorem 4 (a) and (b), bare and priced")
for M, f, k, keys, call, bits in ((13, 4, 5, 13 * 102, -251, log2(13 / 9)), (25, 8, 9, 11792, -251, PS[0]), (25, 8, 9, 11792, -251, PS[1]), (25, 8, 9, 11792, -251, PS[3]), (25, 8, 9, 11792, -248.9, PS[2])):
    QT.update(COV=log2(keys), BITS=bits, MORE=M - f - k)
    u, v = (QT["yedoma"](M, f, 128, 64, x, call=call) for x in (False, True))
    print(f"{f} of {M}, a call at 2^{call}, P = 2^{bits:.1f}:", "; ".join("%s (%s)" % (QT["up"](u[i]), QT["up"](v[j])) for i, j in ((1, 0), (3, 3), (4, 4), (6, 6))))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
