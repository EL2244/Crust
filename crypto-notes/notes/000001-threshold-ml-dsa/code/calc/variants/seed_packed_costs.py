"""Prices of the engine with spare parties (proofs/seed-engine-packed.md), on the counts of the two cost scripts for the engine and of the designs that use it.

Run:  python3 seed_packed_costs.py

Each row is priced by the printed formulas (base) and with the steps of the file (spare parties). kB are sent by the busiest party unless said.
"""
import sys
from itertools import combinations
from math import ceil, comb, log2
from pathlib import Path

import _cores as CO
import _rounding_costs as RC

HERE, Q, bad = Path(__file__).resolve().parent, 8380417, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


SE, DE = part("seed_engine_costs.py", 'print("1. Controls")'), part("seed_dealt_costs.py", 'print("1. Table 1')


def family(M, f, k):
    """Anchors from groups, keys, and the least and largest number of keys at a party."""
    g = max(g for g in range(1, M + 1) if M - f > g * (k - 1))
    parts = [range(i, f + g * (k - 1) + 1, g) for i in range(g)]
    anchors = [c for p in parts for c in combinations(p, k)]
    sets = {tuple(sorted(c + (j,))) for c in anchors for j in range(M) if j not in c}
    held = [sum(j in B for B in sets) for j in range(M)]
    return len(anchors), len(sets), min(held), max(held), anchors


print("1. Families of keys for covers: anchors, keys, least and most at a party")
FAM = {x: family(*x) for x in ((7, 2, 3), (13, 4, 5), (25, 8, 5), (25, 8, 7), (25, 8, 9))}
for x, v in FAM.items():
    print("  ", x, v[:4])
hit = lambda M, f, sets: all(any(not m & c for c in sets) for m in (sum(1 << j for j in C) for C in combinations(range(M), f)))
mask = lambda sets: [sum(1 << j for j in c) for c in sets]
check("each set of f misses an anchor at (7, 2), (13, 4) and (25, 8) with five slots", all(hit(M, f, mask(FAM[M, f, k][4])) for M, f, k in ((7, 2, 3), (13, 4, 5), (25, 8, 5))))
check("control: one more cheater meets all anchors at (13, 4)", not hit(13, 5, mask(FAM[13, 4, 5][4])))
print("   bits that a party sends for an AND on seeds: panels, three bits in five on packed wires, slots:",
      [((M, f), round((2 * f + 1) / M, 2), round(5 / (3 * ((M - 2 * f + 1) // 2)), 2), round(1 / (M - 2 * f), 3)) for M, f in ((7, 2), (13, 4), (25, 8))])
print("   set-up, kB sent in the mean and kept at most: keys for covers | seeds:",
      [((M, f, k), round(FAM[M, f, k][1] * (k - 1) * 32 / M / 1e3, 1), round(FAM[M, f, k][3] * 32 / 1e3, 1), round(comb(M, f) * (M - f - 2) * 32 / M / 1e3)) for M, f, k in ((13, 4, 5), (25, 8, 9))],
      "; 239 keys of four:", round(239 * 2 * 32 / 25 / 1e3, 1))
print("   bits moved for an AND over all 25 parties: slots %.0f, packed wires %.0f, replies in points (36 elements of five bits for 15 gates) %.0f" % (25 / 9 + 25, 25 / 3 + 25, 36 * 5 / 15))


def floored(s, items, online=0.0, batch=None, per=1.0):
    """As Engine.total, but where all M send no signer falls under its own Shows."""
    part, fixed = lambda key: sum(l[key] * c * n for l, c, n in items), lambda key: batch[key] * per if batch else 0
    sh, sg = part("show") * s.show / 8, part("signer") / 8 + online
    pool, cap = s.win * sh + part("deal") / 8, sh + sum(l["deal"] * c * n / l["dealers"] for l, c, n in items if l["dealers"]) / 8
    rest = max(pool - (s.M - s.T) * cap, s.T * sh + sum(l["deal"] * c * n for l, c, n in items if not l["dealers"]) / 8 if s.win == s.M else 0)
    up = part("every") / 8 + part("masks") * s.mask / 8 + fixed("sent") + max((pool + s.T * sg) / s.M, sg + rest / s.T)
    return (up / 1e3,) + CO.Engine.total(s, items, online, batch, per)[1:]


class Old(CO.Engine):
    total = floored


class Slots(SE["Cores"]):
    """Section 2 on cores: no fold, and check rings of l bits (256 for points in GF(256), 260 in GF(32))."""
    total = floored

    def __init__(s, M, f, T, k, l=256):
        super().__init__(M, f, T)
        s.win, s.show, s.d, s.cover, s.l, s.opt = M, 1 / k, M - 1, FAM[M, f, k][3] / k, l, dict(l=l, lr=l, flat=True)

    def _masks(s, n): return super()._masks(n) + n * s.cover

    def batch(s, rows, leaves, ring=0, key_tags=0):      # a blind is added up once for each slot
        x = super().batch(rows, leaves, ring, key_tags)
        return dict(x, stream=x["stream"] + 8 * (1 / s.show - 1) * s.M * s.keys * (s.l / 8 + s.l / 2 * bool(ring)))


class SlotRounding(SE["Rounding"]):
    panel = False

    def __init__(s, N, f, T, k):
        super().__init__(N, f, T)
        s.win, s.slots, s.opt = N, k, dict(flat=True)

    def ahead(s, form, b, r, K):      # a slot is filled to whole elements of a tag; panel: tags come from 2f + 1 senders
        out, t = [], (2 if form == "window" else 1) * 32 * s.T * s.panel
        for x in super().ahead(form, b, r, K):
            n = K * 1536 // {1: 64, 2: 64, 3: 192, 4: 64}[x[7]]
            out.append((x[0] / n * ceil(n / s.slots) + t * (2 * s.f + 1) / s.M,) + x[1:3] + (x[3] - t,) + x[4:6] + (x[6] + 8 * (s.slots - 1) * s.M * s.keys * 32 / RC.AES / K,) + x[7:])
        return out


def batch(M, f, g, k, entries, ring, leaves, wires=21, wits=2):
    """Sections 3 and 4: bytes sent and received for a batch beside its places."""
    K, RH, F, out, D = DE["K"], DE["RH"], DE["F"], M - f, f + k - 1
    tg, tq = (M - D - g) / (g - 1), (M - f - g) / (g - 1)
    d, n = ceil(log2(leaves / M + 66 * 9)) if leaves else 0, DE["spares"](leaves / 23 / M)
    main = DE["blocks"](entries + M * d / k + 3)
    kept = lambda b: sum(2 * x - 2 for x in b)
    p = dict(echoes=96 + 5 * 32 * (M - 1), form=K * (1 + tg / out) + (RH * bool(ring) + F) * (1 + tq / out))
    p["folds"] = K * kept(main) * (1 + tq / out) + (RH * kept(DE["blocks"](ring + 3, len(main))) * bool(ring) + F * 2 * bool(leaves)) * ((2 * f + 1) / M + tq / out)
    p["last"] = K * (11 + 5 * (3 * tg + 1 / (g - 1)) / out) + RH * bool(ring) * (11 + 10 * tq / out) + F * bool(leaves) * (4 + 3 * tq / out)
    p["link"] = d * (d + 1) * K * (1 + tg / k) + 9 * (66 * (1 + tg / k) + 23 * (1 + tq)) / 8 + 2 * K * ((f + 1) / M + tq / out) if leaves else 0
    p["spares"] = n * (wires * (5 * tg + 2 * k) + 3 * DE["low"](wits) * tg) / 8
    down = 96 * (M - 1) + 160 + (M - 1) * (12 * (K + RH * bool(ring)) + 4 * F) + 2 * p["folds"] + p["last"] + (M - 1) * n * (5 * wires + 3 * DE["low"](wits) * (g - 1) * tg / (M - 1)) / 8
    return p, down + ((M - 1 + (g - 1) * tg / k) * (d * (d + 1) * K + 100) if leaves else 0)


class Packed(DE["Dealt"]):
    """Units of 'show' are thirds of a bit from all 25, so a place by values counts three times its share of senders.
    fill: wires that are not full are paid for. only: matrices with this many lines. A receiver gets one point for each wire with a domain."""
    total, fill, only, attfill = floored, True, None, 1

    def matrices(s): return [m for m in super().matrices() if s.only in (None, m["k"])]
    def digits(s, r2): return [(0, r2 - 4, r2 - 4)] + [(a, 3 * b, b) for a, b in CO.DIGITS[r2 - 4]]

    def _fill(s, m, n):
        w = 3 * s.k * m["k"]
        if not s.fill:
            return 1
        if s.only:      # 51 blocks of 30 places, and one more set for the last six
            return 52 * w / 1536
        if n == 1280:
            return ceil(n / w) * w / n
        sets, p = ceil(1536 / w), 0.32      # three stages of whole sets, the short one last, weighed by the chance that a stage opens
        a, s.attfill = ceil(sets / 3), sets * w / 1536
        return (a + a * p ** (a * w / 1536) + (sets - 2 * a) * p ** (2 * a * w / 1536)) * w / 512 / (1 + p ** (1 / 3) + p ** (2 / 3))

    def _item(s, x, m, b, nu, n, units=0, values=0, lifts=0):
        k, D, out = s._fill(m, n), m["dealers"] / m["k"], s.M - s.f
        y = dict(x, show=(x["show"] - units) * k + units, masks=x["masks"] * k, deal=x["deal"] * k - 23 * DE["senders"](m) * (k - 1), stream=x["stream"] * k)      # terms of exact sums are not packed
        wires, wit = D * (b + 2 * (nu - 1)) + x["masks"] + (3 * (s.f + 1) if nu == 3 else 0), D * DE["low"](24 - b - nu)
        down = D * (nu - 1) * k + wires * k / 3 + wit * k * (s.g - 1) * s.tg / (s.M - 1) / s.k + 23 + 23 * (out - s.g) / out + lifts * 20 / 3
        return dict(y, down=down - units + values - y["masks"] * s.rd / out)

    def core(s, b, m, top="binary", pre=0):
        c, lin = super().core(b, m, top, pre), (s.d + 1) / s.win
        if top != "ring":
            return s._item(c, m, b, 4, 1536)
        units = 27 * (2 * s.f + 1) / s.M + 12 * lin      # nine bits of squares, and four top bits by values, the last under a single wire over E
        c = dict(c, show=c["show"] - 9 - 3 * lin + units, every=c["every"] + (s.w * s.tq + 2) / 3 / (s.M - s.f))
        c = s._item(c, m, b, 4, 1536, units, 13, 3)
        return dict(c, down=c["down"] + 5 / 3)

    def nonce(s, b, m):
        y = super().nonce(b, m)
        return s._item(dict(y, show=y["show"] + 3 - 3 * (s.d + 1) / s.win), m, b, 3, 1280)

    def attempt(s, r, r2, top, low, masks):
        a, out, k, byv = CO.Engine.attempt(s, r, r2, top, low, masks), s.M - s.f, s.attfill if s.fill else 1, low != masks
        if top == "ring":
            blind = 260 * (20 * s.tq + 4) / out / 1536
            a = dict(a, every=a["every"] + blind, show=a["show"] - 4 + 12 * (2 * s.f + 1) / s.M + 2 * (low == masks))
            down = r2 + masks + 4 + (masks - 1) / 3 + 20 / 3 + 260 * min(20, (out - s.g) / out * 20 + 4) / 1536 + s.T * 64 * 8 / 1536
            return dict(a, down=down - a["show"] - a["masks"] * s.rd / out)
        a = dict(a, masks=a["masks"] - 4, every=0 if s.tags() else 4 * (s.w * s.tq + 2) / 3 / out)
        if s.tags():      # the top is handed off, and not unpacked
            a["show"] += 4 * (s.d + 1) / s.M - 4
        keep, t = low if byv else 0, CO.column_shows([s.f + 3] + [s.f + 2] * 3)
        a = dict(a, show=(a["show"] - keep) * k + keep, masks=a["masks"] * k, deal=a["deal"] * k)
        down = r2 + (t + (0 if s.tags() else 4)) * k + masks + (4 * (s.f + 1) + t + masks) * k / 3 + (0 if s.tags() else 20 / 3)
        return dict(a, down=down - a["show"] - a["masks"] * s.rd / out)

    def tags_ahead(s, top): return CO.E * s.T * (1 + (2 * s.f + 1) / s.M + 2 * (s.tg / (s.M - s.f) + (s.d + 1) / s.M) / s.k) if s.tags() else 0

    def batch(s, rows, leaves, ring=0, key_tags=0):
        p, down = batch(s.M, s.f, s.g, s.k, 2 * rows / 15, ring / 3, leaves)
        return dict(sent=sum(p.values()), down=down, stream=CO.Engine.batch(s, rows, leaves, ring, key_tags)["stream"])


class PackedRounding(RC.Eng):
    def __init__(s, g):
        super().__init__(25, 8, 17, "keys", g, 5)
        s.show = 1 / 3

    def fixed(s, rows, leaves): return sum(batch(25, 8, s.g, 5, 2 * rows / 15, 0, leaves, 22, 5)[0].values()) + 1100 + 32 * 24 + 4 * 32 * 16

    def ahead(s, form, b, r, K):
        out, hand, w = [], 13 / 25, form == "window"
        for a in super().ahead(form, b, r, K):
            each = a[3] - 4 * s.mask * 192 + (1 + w) * 32 * s.T * (s.wit / 17 + hand / 5) - w * 23 * (4 / (s.g - 1) / 17 + 1 - hand) / 5 * 192
            sh, D, raw = a[5], a[8], 13 - s.g
            k = ceil(1536 / (15 * a[7])) * 15 * a[7] / 1536      # wires that are not full
            fixed = batch(25, 8, s.g, 5, 2 * K * 1536 * sh / 15, 0, K * 1536 * 23 * D * w, 22, 5)[1] + 1100 + 32 * 24
            wit = DE["low"](23 - b)      # a witness serves the numbers of one skipped unit only
            add = w * D * (wit - (23 - b)) * s.wit * 192
            bits = k * (sh + sh / 3 + D * (b + 4) / 3) + (k * D * wit * raw / 120 + 46 + 23 * raw / 85 + D * 4 / 25 * 23 / 5 if w else b + 4)
            down = bits * 192 + (1 + w) * 32 * (1 + s.T * raw / 85) + fixed / K
            out.append(((sh + 4 * hand) * s.show * 192 * k, (a[1] + add) * k, (a[2] + add / D / a[7]) * k, each + sh * s.mask * 192 * (k - 1)) + a[4:9] + (down,))
        return out


def table_row(e):
    one, best = lambda l, n=1536: e.total([(l, 1, n)]), []
    pre, low, mk = e.digits(9)[-1]
    m = min(e.matrices(), key=lambda m: one(e.core(18, m, "ring", pre))[0] * (1 + CO.cut(m["weight"], 18) * 1536 / Q))
    c = e.core(18, m, "ring", pre)
    fx = e.batch(1536 * (24 * c["rows"] + 128 * mk), 1536 * 24 * c["leaves"], 1536 * (72 + 128))
    return (e.show * e.win / e.M + e.mask, *one(c), one(e.attempt(11, 9, "ring", low, mk))[0], one(e.attempt(11, 9, "binary", low, mk))[0], one(e.nonce(20, m), 1280)[0], fx["sent"] / 1e3, fx["down"] / 1e3, m["k"])


pair = lambda T, g, old=CO.Engine: (old(25, 8, T, g, 5), Packed(25, 8, T, g, 5) if g else Slots(25, 8, T, 9))
name = lambda g: "keys of %d" % g if g else "all seeds"
print("\n2. Table 1 on cores, 8 corrupt among 25: AND | core sent, received, seconds | attempt ring, binary | nonce | batch sent, received | outputs")
good = True
for g, printed in ((None, (0.33, 8, 39, 2.5, 3.4, 6, 71)), (5, (0.41, 13, 43, 3.0, 4.9, 10, 89)), (3, None), (2, (0.59, 26, 40, 4.1, 9.1, 20, 134))):
    old, new = map(table_row, pair(25, g))
    good &= not printed or all(abs(x - y) <= max(0.51 * (y >= 6), 0.051 * (y > 1), 0.006) for x, y in zip(old[:3] + old[4:8], printed))
    print("  ", name(g), *("| %.2f | %.1f, %.0f, %.2g | %.2f, %.2f | %.1f | %.0f, %.0f | %d |" % x for x in (old, new)))
check("the base prices are the printed rows", good)
for g in (5, 2):
    e = Packed(25, 8, 25, g, 5)
    e.fill = False
    print("   with full wires,", name(g), "| %.2f | %.1f, %.0f, %.2g | %.2f, %.2f | %.1f | %.0f, %.0f | %d" % table_row(e))
print("   the main engine with panels and no fold:", "%.2f | %.1f, %.0f, %.2g | %.2f, %.2f | %.1f | %.0f, %.0f | %d" % table_row(SE["variant"](SE["Cores"], 25, 8, 25, flat=True)))
print("   seven slots in GF(32):", "%.2f | %.1f, %.0f, %.2g | %.2f, %.2f | %.1f | %.0f, %.0f | %d" % table_row(Slots(25, 8, 25, 7, l=260)))
for g in (5, 2):
    e = Packed(25, 8, 25, g, 5)
    c = e.core(18, [m for m in e.matrices() if m["k"] == 6][0], "ring", 5)
    print("   parts of this batch,", name(g), {k: round(v / 1e3, 1) for k, v in batch(25, 8, g, 5, 2 * 1536 * (24 * c["rows"] + 128) / 15, 1536 * 200 / 3, 1536 * 24 * c["leaves"])[0].items()})

print("\n3. Nunatak on cores, binary top, three stages, batches of 32: sent/received, base as printed | base with the floor | spare parties")
gc, good = part("nunatak_cores_costs.py", "show = lambda"), True
for among, printed in ((None, (96, 126, 150, 233)), (17, (79, 114, 145, 212))):
    for g, p in zip((None, 5, 3, 2), printed):
        old, low, new = (gc["best"](e, "binary", 3, among=among) for e in (pair(9, g)[0], *pair(9, g, Old)))
        good &= abs(old[0] - p) < 1
        print("   %s, %s: %.0f/%.0f, %.2g s | %.0f/%.0f | %.0f/%.0f, %.2g s" % ("nine in turns among 17" if among else "nine sign", name(g), *old[:3], *low[:2], *new[:3]), flush=True)
check("the base prices are the printed rows", good)
x = gc["best"](SE["variant"](SE["Cores"], 25, 8, 9, flat=True), "binary", 3, among=17)
print("   the main engine with panels and no fold, in turns: %.0f/%.0f, %.2g s" % x[:3])

print("\n4. Local tests on cores, 17 of 25, batches of 128, within 9.7 and 16 rounds and with no limit: base | spare parties; at 16 rounds received as the design counts, and in full; rounds, attempts, seconds")
lc, good = part("local_cores_costs.py", 'print("1. Controls")'), True


def full(x, e, top):
    """Bytes received with the replies and lists after the message in place of the bytes sent there."""
    n, own = x[1], isinstance(e, Packed)
    point = (5 * 130 + 33 + 48 if own else 160 + 5 * (e.k > 1) + 48 * bool(e.g)) if top == "ring" else 66
    return x[0][1] - x[0][3] + (n["attempts"] * 769 + n["cores"] * 4416 + n["releases"] * 16 * ((96 if e.g and top == "ring" else 64) + point)) / 1e3


same = lambda rows: [x for x in rows if x[3][1:3] == (11, 9)]      # the printed cells and digits
for top, printed in (("ring", (64, 82, 98, 128)), ("binary", (68, 96, 121, 171))):
    for g, p in zip((None, 5, 3, 2), printed):
        es = pair(17, g)
        rows = [lc["table"](e, lc["RAMP"], top, 128, zbits=23) for e in es]
        good &= abs(lc["pick"](rows[0], 16)[0][0] - p) < 1
        rows[1] = rows[1] if g else same(rows[1])
        at = [lc["pick"](r, 16) for r in rows]
        print("   %s top, %s:" % (top, name(g)), " | ".join(", ".join("%.0f" % lc["pick"](r, n)[0][0] for n in (9.7, 16, 99)) for r in rows), ";",
              " | ".join("%.0f, %.0f; %.1f, %.1f, %.2g" % (x[0][1], full(x, e, top), x[1]["rounds"], x[1]["attempts"], x[0][2]) for x, e in zip(at, es)), flush=True)
check("the base prices are the printed rows", good)
print("   (the rows with a binary top on keys let wires run over blocks, which the file admits for the ring top only)")
e = SE["variant"](SE["Cores"], 25, 8, 17, flat=True)
x = lc["pick"](lc["table"](e, lc["RAMP"], "ring", 128, zbits=23), 16)
print("   the main engine with panels and no fold, ring top: %.0f; %.0f, %.0f" % (x[0][0], x[0][1], full(x, e, "ring")))
for g in (5, 2):
    e = Packed(25, 8, 17, g, 5)
    e.only = 2
    x = lc["pick"](lc["table"](e, lc["RAMP"], "ring", 128, zbits=23), 16)
    print("   one block to a wire, so two lines,", name(g), "%.0f; %.0f" % (x[0][0], full(x, e, "ring")))

print("\n5. The secret rounding: margins 196, 166, 119, 90, 75 and the coarse form; received at 196, and with one bit for each reply; base | spare parties")
good = True
for label, old, new, K, p in (("5 of 7", RC.Eng(7, 2, 5), SlotRounding(7, 2, 5, 3), 32, 43), ("9 of 13", RC.Eng(13, 4, 9), SlotRounding(13, 4, 9, 5), 32, 57),
                              ("17 of 25, seeds", RC.Eng(25, 8, 17, k=5), SlotRounding(25, 8, 17, 9), 32, 55), ("17 of 25, keys of 3", RC.Eng(25, 8, 17, "keys", 3, 5), PackedRounding(3), 30, 88),
                              ("17 of 25, pair keys", RC.Eng(25, 8, 17, "keys", 2, 5), PackedRounding(2), 30, 108)):
    def row(e, K, more):
        x = RC.window(e, 196, K=K)
        return "%.0f, %.0f, %.0f, %.0f, %.0f, %.1f; %.0f, %.0f, %.2g s" % (*(RC.window(e, m, K=K)["kB"] for m in (196, 166, 119, 90, 75)), RC.coarse_eng(e, 7, K)["kB"], x["down"],
                                                                        x["down"] + more * x["A"] * 192 * (x["shows"] + 4) * (1 - e.show) / 1e3, x["secs"])
    good &= round(RC.window(old, 196)["kB"]) == p
    print("  ", label, "|", row(old, 32, 1), "|", row(new, K, 0))
check("the base prices are the printed rows", good)
check("control: with four slots the row on pair keys is not the printed one", round(RC.window(RC.Eng(25, 8, 17, "keys", 2, 4), 196)["kB"]) != 108)
print("   9 of 13 on three packed slots, by the design's formulas: %.0f" % RC.window(RC.Eng(13, 4, 9, k=3), 196)["kB"])
for M, f, T, k in ((7, 2, 5, 3), (13, 4, 9, 5), (25, 8, 17, 9)):
    x, e = RC.window(SE["variant"](SE["Rounding"], M, f, T, flat=True), 196), SlotRounding(M, f, T, k)
    e.panel = True
    print("   %d of %d: the main engine with panels and no fold %.0f/%.0f, %.2g s; slots with tags from 2f + 1 senders %.1f" % (T, M, x["kB"], x["down"], x["secs"], RC.window(e, 196)["kB"]))

print("   with no stages, margins 196 and 119; rounds | a signature of the smoothed rounding, at the places and the pass rate 0.885 of its table; core-seconds")
for label, e, K, b in (("5 of 7, seeds", SlotRounding(7, 2, 5, 3), 32, 7), ("9 of 13, seeds", SlotRounding(13, 4, 9, 5), 32, 7), ("17 of 25, seeds", SlotRounding(25, 8, 17, 9), 32, 8),
                       ("17 of 25, keys of 3", PackedRounding(3), 30, 8), ("17 of 25, pair keys", PackedRounding(2), 30, 8)):
    x, c = [RC.window(e, m, K=K, lean=False) for m in (196, 119)], RC.coarse_eng(e, b, K)
    print("    ", label, "| %.0f, %.0f; %.1f, %.1f | %.1f; %.2g" % (x[0]["kB"], x[1]["kB"], x[0]["rounds"], x[1]["rounds"], c["kB"] / 0.885, c["secs"] / 0.885))
print("   with no stages on nine slots at 17 of 25, margins 196 and 119, received:", ", ".join("%.0f" % RC.window(SlotRounding(25, 8, 17, 9), m, lean=False)["down"] for m in (196, 119)))
check("control: the same rule gives the printed 13.3 kB of the smoothed rounding on five packed slots", round(RC.coarse_eng(RC.Eng(25, 8, 17, k=5), 8)["kB"] / 0.885, 1) == 13.3)

print("\n6. Other mixes at (25, 8) on dealt values, bits for an AND: single wires in seven slots; wires of three slots sent two at a time; five slots")
for g in (2, 3, 5, 7):
    cost = lambda k1, sent: sent + (5 * (25 - 7 - k1 - g) / (g - 1) + 2 * k1) / (3 * k1) / 17
    print("   keys of %d: %.2f, %.2f, %.2f" % (g, cost(1, 5 / 21), cost(3, 5 / 18), cost(5, 1 / 3)))
sys.exit(1 if bad else 0)
