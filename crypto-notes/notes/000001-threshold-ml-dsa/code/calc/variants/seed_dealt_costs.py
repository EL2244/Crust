"""Prices of the engine on dealt values (proofs/seed-engine-dealt.md), on the counts of _cores.py and _rounding_costs.py.

Run:  python3 seed_dealt_costs.py

Each row is priced twice, by the printed formulas (base) and with the steps of the file (dealt). kB are sent by the busiest party unless said.
The search functions are read from the cost scripts of the two signers on cores, so that both prices come from one search.
"""
import json
import sys
from collections import Counter
from itertools import combinations
from math import ceil, comb, log2, prod
from pathlib import Path

from scipy.stats import poisson

import _rounding_costs as rc
from _cores import DIGITS, E, MATRICES, Q, Engine, cut, shows

HERE, bad = Path(__file__).resolve().parent, []
K, RH, F = 32.5, 130, 32                      # bytes of an element of GF(2^260), GR(16, 260) and F_(q^11)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def blocks(n, levels=None, most=8):
    """Block counts of least total 2b - 2 whose product reaches n, on the given number of levels or on the fewest."""
    least = next(l for l in range(1, 99) if most ** l >= n)
    levels = max(least, min(levels or least, ceil(log2(n))))
    b = [next(x for x in range(2, most + 1) if x ** levels >= n)] * levels
    for i in range(levels):
        if b[i] > 2 and prod(b) // b[i] * (b[i] - 1) >= n:
            b[i] -= 1
    return b


def spares(values):
    """Spare triples, so that a dealer runs out with chance under 2^-40."""
    return int(poisson.isf(2.0 ** -40, values * 8191 / 2 ** 23)) + 1 if values else 0


low = lambda n: ceil(3 * n / 5) * 5 / 3      # witness bits for n low bits of a number, since a witness serves one triple of numbers only
senders = lambda m: m["dealers"] if m["k"] == 1 else sum(c for p, c in m["cols"] for v in p if v) / m["k"]


def reads(M, f, g):
    """Bits that a party receives, on average, for a bit of an owned wire, of a witness and of a drawn wire, and for a drawn whole value."""
    t = M - f - g
    return (5 * t + 2 * (M - 1 - t)) / (3 * M), t / M, (5 * (t + 1) + 2 * (M - 1 - t)) / (3 * M), (t + 1) / M


def batch(M, f, g, entries, ring, leaves, a=8, wires=21, wits=2):
    """Bytes sent and received for name, echoes, test of form, levels, last lists, link and spares; and the number of levels."""
    tg, out, (ow, wt, _, dv) = (M - f - g) / (g - 1), M - f, reads(M, f, g)
    drawn, share, main = tg / out, (2 * f + 1) / M + tg / out, blocks(entries + 3, None, a)
    rings = [(K, 5, main)] + ([(RH, 5, blocks(ring + 3, len(main), a))] if ring else []) + ([(F, 1, [2])] if leaves else [])
    part = dict(echoes=64 + 32 + 5 * 32 * (M - 1), form=sum(e * (1 + drawn) for e, _, _ in rings) + (0 if leaves else F * (1 + drawn)))
    kept = [sum(2 * x - 2 for x in bl) for _, _, bl in rings]
    part["levels"] = sum(e * k * share for (e, _, _), k in zip(rings, kept))
    part["last"] = sum(e * (2 * w * (1 + drawn) + 1) for e, w, _ in rings)
    d = ceil(log2(leaves / M + 66 * 9)) if leaves else 0
    one, n = d * (d + 1) * K + 9 * 89 / 8, spares(leaves / 23 / M)
    part["link"] = one * (1 + tg) + 2 * K * ((f + 1) / M + drawn) if leaves else 0
    part["spares"] = n * 3 * (wires * (5 * tg + 2) / 3 + low(wits) * tg) / 8
    down = 96 * (M - 1) + 5 * 32 + sum(e * ((M - 1) * (2 * w + 2) + (2 * w + 1) * dv + k * (1 + dv)) for (e, w, _), k in zip(rings, kept))
    down += (M - 1 + M * wt) * one + 2 * K * (1 + dv) + M * n * 3 * (wires * ow + low(wits) * wt) / 8 if leaves else 0
    return part, down, len(main)


class Dealt(Engine):
    """lift: 'trace' (three lifted bits to an element, a trace test over the ring), 'bits' (the same test on bits, one more round) or 'plain'.
    xi: 'sum' (exact sums) or 'input' (each dealer inputs its residue). pool: blinds of trace tests made for 1.5 times the checks, not for each attempt."""
    lift, arity, xi, pool = "trace", 8, "sum", False

    def __init__(s, *a, **k):
        super().__init__(*a, **k)
        s.ow, s.wt, s.dw, s.dv = reads(s.M, s.f, s.g)
        s.rd = s.dw * (s.M - s.f)

    def digits(s, r2): return [(a, b, b) for a, b in DIGITS[r2 - 4]]

    def _deal(s, m, b, nu):
        D, st, w, x = m["dealers"] / m["k"], super()._deal(m, b, nu)[2], b + nu - 1, low(24 - b - nu)
        bits, down = D * (w * s.rnd + x * s.witr + (nu - 1) * s.inp), D * ((w + nu - 1) * s.ow + x * s.wt + (nu - 1) * (s.M - 1) / s.M)
        if s.xi == "input":
            return bits + D * s.qin, 0, st, down + 23 * D * ((s.M - 1) / s.M + s.wt)
        return bits + 23 * senders(m), 23 * s.tq / (s.M - s.f), st, down + 23 * (1 + s.dv)

    def _lift(s, n):
        n = 12 if n == 9 else n                                       # all lifted values are dealt modulo 16
        return n * (5 * s.tq + 4 if s.lift == "plain" else (5 * s.tq + 2) / 3) / (s.M - s.f)

    def _lifted(s, n): return n * (5 * s.dv + 4 * (1 - s.dv) if s.lift == "plain" else s.dw)
    def _blind(s): return {"trace": (20 * s.tg + 4, 20 * s.dv + 4 * (1 - s.dv)), "bits": (5 * s.tg + 1, 5 * s.dv + 1 - s.dv), "plain": (0, 0)}[s.lift]

    def core(s, b, m, top="binary", pre=0):
        c = super().core(b, m, top, pre)
        if top == "ring":
            c["down"] += s._lifted(12) + 3 * (1 - (s.d + 1) / s.win)
        return c

    def nonce(s, b, m):
        y = super().nonce(b, m)
        y["down"] += 3 * (s.f + 1) * s.ow + 3 * (1 - (s.d + 1) / s.win)
        return y

    def attempt(s, r, r2, top, low, masks):
        a = super().attempt(r, r2, top, low, masks)
        if top == "binary":
            return dict(a, down=r2 + 4 * (s.f + 1) * s.ow)
        up, down = (0 if s.pool else 260 * x / 1536 for x in s._blind())
        return dict(a, every=a["every"] + up / (s.M - s.f), down=r2 + s._lifted(4) + down + (s.T - 1) / 3)

    def check(s, top):
        size, rounds = super().check(top)
        if top == "ring":
            size += {"trace": 4 * RH, "bits": 5 * K - RH + 32 * (s.T - 1) * (not s.tags()), "plain": 0}[s.lift] + s.pool * 1.5 * 260 * s._blind()[0] / (s.M - s.f) / 8
        return size, rounds + (top == "ring" and s.lift == "bits")

    def batch(s, rows, leaves, ring=0, key_tags=0):
        part, down, _ = batch(s.M, s.f, s.g, 2 * rows / 3, ring / 3, leaves, s.arity)
        return dict(sent=sum(part.values()), down=down, stream=super().batch(rows, leaves, ring, key_tags)["stream"])


def make(M, f, T, g, **o):
    e = Dealt(M, f, T, g)
    e.__dict__.update(o)
    return e


def load(name, stop):
    space = {"__file__": str(HERE / name), "__name__": "part"}
    exec((HERE / name).read_text().split(stop)[0], space)
    return space


def table_row(e):
    one, (pre, lo, mk) = lambda l, n=1536: e.total([(l, 1, n)]), e.digits(9)[-1]
    m = min(e.matrices(), key=lambda m: one(e.core(18, m, "ring", pre))[0] * (1 + cut(m["weight"], 18) * 1536 / Q))
    c = e.core(18, m, "ring", pre)
    fx = e.batch(1536 * (24 * c["rows"] + 128 * lo), 1536 * 24 * c["leaves"], 1536 * (72 + 128))
    return one(c)[0], one(e.attempt(11, 9, "ring", lo, mk))[0], one(e.attempt(11, 9, "binary", lo, mk))[0], one(e.nonce(20, m), 1280)[0], fx["sent"] / 1e3, fx["down"] / 1e3, one(c)[1]


print("1. Table 1 on cores, 12 corrupt among 25: core, attempt (ring, binary), nonce, batch sent, batch received, core received")
PRINTED = {7: (38, 3.6, 7.6, 32, 60), 5: (44, 3.7, 8.8, 37, 74), 3: (62, 4.2, 12.3, 54, 115), 2: (96, 5.1, 19.4, 84, 196)}
good, row = True, "%.1f, %.2f, %.2f, %.1f, %.0f, %.0f, %.0f"
for g in (7, 5, 3, 2):
    old, new, inp = table_row(Engine(25, 12, 25, g)), table_row(make(25, 12, 25, g)), table_row(make(25, 12, 25, g, xi="input"))
    good &= all(abs(x / y - 1) < 0.015 for x, y in zip(old, PRINTED[g]))
    print("   keys of %d: base" % g, row % old, "| dealt", row % new, "| with inputs of residues, core %.1f, received %.0f" % (inp[0], inp[6]))
check("the base prices are the printed rows", good)
check("control: with keys of 4 in place of 3 they are not", not all(abs(x / y - 1) < 0.015 for x, y in zip(table_row(Engine(25, 12, 25, 4)), PRINTED[3])))
M5, se = next(m for m in MATRICES if (m["f"], m["k"], m["weight"]) == (12, 5, 14)), load("seed_engine_costs.py", 'print("1. Controls")')
for g in (7, 5, 3, 2):
    c = Dealt(25, 12, 25, g).core(18, M5, "ring", 5)
    part, down, lv = batch(25, 12, g, 2 * 1536 * (24 * c["rows"] + 128) / 3, 1536 * 200 / 3, 1536 * 24 * c["leaves"])
    s, keys = (13 - g) / (g - 1), comb(24, g - 1)
    print("   parts of this batch, keys of %d: %s; levels %d | spare triples %d, one whole deal in each ring %.1f kB | keys kept %.3f MB, tag keys and their products in key generation %.2f MB" % (
        g, ", ".join("%s %.1f" % (k, v / 1e3) for k, v in part.items()), lv, spares(1536 * 24 / 5), comb(11, g - 1) * 48 / 8e3, keys * 32 / 1e6, (s * (256 * F + 40 * K) + 25 * 256 * F * (1 + s / 13)) / 1e6))

print("\n2. Ways to hold lifted bits: core, ring attempt, bytes and rounds of a check among 25")
for g in (7, 3, 2):
    for lift in ("trace", "bits", "plain"):
        e = make(25, 12, 25, g, lift=lift)
        print("   keys of %d, %-5s: %.1f, %.2f, %d, %d" % (g, lift, *table_row(e)[:2], *e.check("ring")))
REST = {x: 5 * E + 48 + y for x, y in (("trace", 4 * RH), ("bits", 5 * K - RH), ("plain", 0))}      # points, the bytes of the dither, and what the trace test adds
macs = lambda M, f: [size - REST[x] == 24 * 32 * rounds for x in REST for size, rounds in [make(M, f, M, 3, lift=x).check("ring")]]
check("beside its points, each check sends 24 MACs of 32 bytes in each of its rounds", all(macs(25, 12)))
check("control: among 24 signers, with 23 MACs a round, no check does", not any(macs(24, 11)))
print("   step 8 in the ring form, bytes received: %d, with bare points %d" % (24 * (F + 5 * RH + 48 + 96), 24 * (F + RH + 48 + 96)))

print("\n3. Nunatak on cores, binary top, three stages: sent/received, base | dealt")
gc, good = load("nunatak_cores_costs.py", "show = lambda"), True
for size in (32, 128):
    for M, f, g, printed in ((25, 12, 7, (299, 292)), (25, 12, 5, (347, 338)), (25, 12, 3, (488, 474)), (25, 12, 2, (759, 733)), (17, 8, 3, (353, 342)), (9, 4, 2, (333, 321))):
        old, new = (gc["best"](c(M, f, f + 1, g), "binary", 3, size=size) for c in (Engine, Dealt))
        good &= abs(old[0] - printed[size == 128]) < 1
        tags = (new[4] + 1) * 66 * (1 + (f + 1) * reads(M, f, g)[3]) - 1.6 * 66 * (f - 1)      # masks and replies of tags ahead; a signer gets one sum of tags
        print("   %d of %d, keys of %d, batches of %d: %.0f/%.0f | %.0f/%.0f (%+.1f%%)" % (f + 1, M, g, size, *old[:2], new[0], new[1] + tags / 1e3, 100 * (new[0] / old[0] - 1)), flush=True)
check("the base prices are the printed rows", good)
for g in (7, 5):
    new = gc["best"](make(25, 12, 13, g, xi="input"), "binary", 3, size=32)
    print("   13 of 25, keys of %d, batches of 32, with inputs of residues: %.0f/%.0f" % (g, new[0], new[1] + ((new[4] + 1) * 66 * (1 + 13 * reads(25, 12, g)[3]) - 1.6 * 66 * 11) / 1e3))

print("\n4. Local tests on cores, all 25 sign, batches of 128, within 9.7 and 16 rounds and with no limit: base | dealt; received within 16 rounds, base | dealt")
lc = load("local_cores_costs.py", 'print("1. Controls")')
for top, o in (("ring", {}), ("ring", dict(pool=True)), ("ring", dict(lift="bits")), ("ring", dict(lift="plain")), ("binary", {})):
    for g in (7, 5, 3, 2):
        e = make(25, 12, 25, g, **o)
        rows = [lc["table"](x, lc["ALL"], top, 128) for x in (Engine(25, 12, 25, g), e)]
        old, (new, n, *_) = lc["pick"](rows[0], 16)[0], lc["pick"](rows[1], 16)
        lists = {"trace": F + 5 * RH + 144, "bits": F + 5 * K + 176, "plain": F + RH + 144}[e.lift] if top == "ring" else F + K + 64
        after = (n["attempts"] * 768 + n["cores"] * 4416 + n["releases"] * (24 * lists + e.pool * 1.5 * 260 * e._blind()[1] / 8)) / 1e3
        print("   %s top %s, keys of %d:" % (top, o, g), " | ".join(", ".join("%.0f" % lc["pick"](r, x)[0][0] for x in (9.7, 16, 99)) for r in rows), "; %.0f | %.0f" % (old[1], new[1] - new[3] + after), flush=True)


class Round(rc.Eng):
    def part(s, rows, leaves): return batch(s.M, s.f, s.g, 2 * rows / 3, 0, leaves, 8, 22, 5)
    def fixed(s, rows, leaves): return sum(s.part(rows, leaves)[0].values()) + 1100 + 32 * (s.M - 1) + 3 * 32 * (s.M - s.f - 1)      # the ledger, as printed, and seeds of three sets

    def ahead(s, form, b, r, K):
        w, (ow, wt, dw, dv), out = form == "window", reads(s.M, s.f, s.g), []
        for a in super().ahead(form, b, r, K):
            sh, D = a[5], a[8]
            add = w * (D * (low(23 - b) - (23 - b)) * s.wit + 23 * (s.f + 1)) * 192
            down = (sh * (1 + dw) + D * ((b + 4) * ow + w * low(23 - b) * wt) + (23 * (2 + dv) if w else b + 4)) * 192 + (1 + w) * 32 * (1 + s.T * dv) + (s.part(K * 1536 * sh, w * K * 1536 * 23 * D)[1] + 1100 + 32 * s.M) / K
            out.append((a[0], a[1] + add, a[2] + add / D / a[7], a[3] - w * 23 * 192, *a[4:9], down))
        return out


print("\n5. The secret rounding, 13 of 25, batches of 32: margins 196, 166, 119, 90, 75 and the coarse form, base | dealt; received at 196 and coarse, base | dealt")
good = True
for g, printed in ((7, 198), (5, 224), (3, 303), (2, 463)):
    es = rc.Eng(25, 12, 13, "keys", g), Round(25, 12, 13, "keys", g)
    out = [[rc.window(e, m)["kB"] for m in (196, 166, 119, 90, 75)] + [rc.coarse_eng(e, 7)["kB"]] for e in es]
    good &= abs(out[0][0] - printed) < 1
    print("   keys of %d:" % g, " | ".join(", ".join("%.0f" % x if x > 60 else "%.1f" % x for x in r) for r in out), ";", " | ".join("%.0f, %.1f" % (rc.window(e, 196)["down"], rc.coarse_eng(e, 7)["down"]) for e in es))
check("the base prices are those of the rounding's script", good)
print("   a fresh tag key of 40 elements, kB from its owner:", [(g, round(40 * K * (13 - g) / (g - 1) / 1e3, 1)) for g in (2, 3, 7)])

print("\n6. Rounds before the message and work of the check, 12 corrupt among 25")
add, word, more, least = se["add"], se["word"], se["more"], lambda n: len(blocks(n))


def code_rounds(k, cols, f, n, public, of_set, pub):
    cnt, one = Counter(cols), [1] * n
    ready = {v: add([one] * c) if c > 1 else one for v, c in cnt.items() if v & (v - 1)}
    rows, new = [{v for v in ready if v >> s & 1} for s in range(k)], 1 << k
    while True:
        pairs = Counter(p for r in rows for p in combinations(sorted(r), 2))
        if not pairs or max(pairs.values()) < 2:
            break
        (a, b), _ = max(pairs.items(), key=lambda kv: (kv[1], kv[0]))
        ready[new] = add([ready[a], ready[b]])
        for r in rows:
            if a in r and b in r:
                r -= {a, b}
                r.add(new)
        new += 1
    last = lambda s: [of_set] * n if sum(c for v, c in cnt.items() if v >> s & 1) == f else [pub if i in public else None for i in range(n)]
    return max(max(add([ready[v] for v in r] + [one] * cnt.get(1 << s, 0) + [last(s)])) for s, r in enumerate(rows))


for k, cols in rc.CODES[25, 12]:
    for b, r in ((18, 12), (19, 12), (7, 0)):
        pub = range(b - r + 4, b) if r else range(b)
        P = se["net_products"](k, cols, 12, b + 4, pub)
        print("   rounding, %d columns, b %d: seeds %d, dealt %d" % (len(cols), b, 4 + code_rounds(k, cols, 12, b + 4, pub, 1, 1) + least(32 * 1536 * P), 3 + code_rounds(k, cols, 12, b + 4, pub, 3, 2) + least(32 * 512 * P + 500)))


def core_rounds(bp, groups, top, new, J, sq):
    w, t, at = word(M5, bp + 4) if new else [0] * (bp + 4), J, bp - sum(groups)
    for i, x in enumerate(groups):
        t, at = max(t, max(w[at:at + x]) + new * (x - 1).bit_length()) + (i > 0), at + x
    return max(t, new * (max(w[bp:bp + 3]) + 1), w[-1], sq) if top == "ring" else max(add([w[bp:], [t, None, None, None]] + [[1 if sq > 1 else 0] * 4] * 13))


tk = se["T256"] * (5 / 4) ** 1.58                  # a product in GF(2^260), in the units of the main file
products = lambda bp, groups: shows(M5, bp + 4) + more(json.dumps(M5), bp + 4, ()) + sum(2 ** x - 1 - x for x in groups) + 15
for bp in (18, 19):
    for top, Pt in (("ring", 0), ("binary", 40)):
        P, (n, nc) = products(bp, (3, 2)), (128, 24)
        ns, nj, na = 1536 * (nc * P + n * (1 + Pt)), 512 * (nc * P + n * (3 + Pt)), 512 * (nc * P + n * (21 + Pt))
        ring = top == "ring"
        print("   cores, b %d, %s top: new, seeds %d, dealt %d; carried (32 attempts), seeds %d, dealt %d, with entries not joined %d; products of the fold on bits over those on seeds %.1f, not joined %.1f" % (
            bp, top, 4 + core_rounds(bp, (3, 2), top, True, 1, 1) + least(ns), 3 + core_rounds(bp, (3, 2), top, True, 6, 5) + least(nj), 4 + core_rounds(bp, (3, 2), top, False, 1, 1) + least(1536 * 32 * (1 + Pt)),
            3 + max(4, core_rounds(bp, (3, 2), top, False, 2, 5 if ring else 2)) + least(512 * 32 * (3 + Pt)), 3 + max(4, core_rounds(bp, (3, 2), top, False, 2, 5 if ring else 2)) + least(512 * 32 * (21 + Pt)), 5 * nj / ns, 5 * na / ns))


def work(cores, nonces, tries, bp, groups, top):
    Pn = shows(M5, 23, (13, 13, 13)) + more(json.dumps(M5), 23, (13, 13, 13)) + 10
    bits = 512 * (cores * products(bp, groups) + tries * (min(2 ** x - 1 for x in groups) + 40 * (top == "binary"))) + 1280 / 3 * nonces * Pn
    return 115 * (1536 * cores + 1280 * nonces) * (se["LEAF"] + se["TREE"] / 25) * tk + (top == "ring") * 512 * (3 * cores + tries) * 5 * se["WIDE"] * se["TRING"] + bits * 5 * se["FOLD"] * tk


print("   core-seconds of the check: the batch of Table 1 %.1f; a signature of local tests %.2f (ring), %.2f (binary), of Nunatak %.2f; keys of streams on keys of 7: %.2f a batch" % (
    work(24, 0, 128, 18, (3, 2), "ring"), work(2.27, 0, 12.9, 19, (3, 2), "ring"), work(2.26, 0, 11.7, 19, (3, 2), "binary"), work(3.9, 1.65, 6.52, 19, (3, 3), "binary"), comb(24, 6) * se["LABEL"]))

print("\n7. What did not pay, among 25 with 12 corrupt, bytes for a batch with all three rings: sent; received")
for g in (7, 3, 2):
    M, f, d = 25, 12, 18
    tg, w, t = (M - f - g) / (g - 1), K + RH + F, M - f - g
    lo = (f + 1 - (g - 1)) / (g - 1)                                  # listed values at degree M - f - 2
    one = d * (d + 1) * K + 9 * 89 / 8
    print("   keys of %d | test of form by points %d; %d, by dual blinds %d; %d" % (g, w * (1 + tg / 13) + 64 * 24, 24 * w + 64, 24 * w + w * tg / 13 + M * w * lo / 13 + 32 * 24, w + M * w + 32),
          "| closing by lists %d; %d, by blinds with traces kept %d" % ((11 * (K + RH) + 3 * F) + (10 * (K + RH) + 2 * F) * tg / 13 + 64 * 24, 24 * (11 * (K + RH) + 3 * F) + 64,
                                                                     5 * (K + RH) * (13 / 25 + tg / 13) + 24 * w + M * ((10 * (K + RH) + 2 * F) * tg + 4 * (K + RH)) / 13),
          "| links at d = 18: apart %.0f; %.0f kB, joint sums %.0f; %.0f kB in %d steps" % (d * (d + 1) * K * (1 + tg) / 1e3, (24 + t) * one / 1e3, (d * (d - 1) * K * (1 + tg / 13) + 2 * d * K * (1 + tg)) / 1e3,
                                                                                     (2 * d * (d - 1) * K + (24 + t) * (2 * d * K + 89 * 9 / 8)) / 1e3, d * (d + 1) // 2),
          "| a shared ring dither %.0f bits a place, the binary top %.0f" % (13 / 25 * (4 * (5 * tg + 2) / 3), 18 * (1 + (5 * tg + 2) / 3 / 13) + 13 / 25 * 4 * (5 * tg + 2) / 3),
          "| bits a gate: sent %.2f, received %.2f; kings in turn %.2f" % (1 + (5 * tg + 2) / 39, 1 + reads(M, f, g)[2], 24 / 25 + 12 / 25 * (5 * tg + 2) / 39 + (5 * tg + 5) / 75))
print("   errors for each call, in bits: all three rings %.1f, masks modulo 2^20 - 3 in the extension of degree 13 %.1f" % (log2(14 * (2 * 2.0 ** -260 + Q ** -11.0)), 1 - 13 * log2(2 ** 20 - 3)))
fill = lambda places, parts: 100 * (max(ceil(places / 15), parts) * 15 / places - 1)
print("   fill by whole sets of three groups of five places, in %%: a core in 3 or 75 blocks %.1f, %.1f, a nonce %.1f, a core in 150 blocks %.0f" % (fill(1536, 3), fill(1536, 75), fill(1280, 1), fill(1536, 150)))
aes = lambda g, bits: log2(2 * comb(13, g) * (g * bits / comb(11, g - 2) / 128) ** 2) - 129      # two hidden families of groups, as on seeds
rounding = lambda n: n * 1536 * (23 * 5 / 3 + low(4) + (250 * 5 / 3 + 23) / 13) + 420 * 260      # bits from one of f dealers in a batch of n attempts of the rounding, with no code
dealt = rounding(32)
print("   the term for AES in counter mode, at most 2 to the: the rounding at 13 of 25, a batch and 2^64 signatures", [(g, ceil(aes(g, dealt)), ceil(aes(g, dealt) + 64 - log2(32 / 3.5))) for g in (2, 3, 5, 7)])
print("      the same at 42 attempts a batch", [(g, ceil(aes(g, rounding(42))), ceil(aes(g, rounding(42)) + 64 - log2(42 / 3.5))) for g in (2, 3, 5, 7)])
row = table_row(make(25, 12, 25, 2))      # on pair keys a dealt element costs 11 listed ones, and 13 dealers may carry the load of 25
for name, kb in (("Nunatak, 32 new", 32 * (row[0] + row[2] + row[3]) + row[4]), ("Nunatak, 128 new", 128 * (row[0] + row[2] + row[3]) + row[4]), ("local tests, 128 new", 128 * (row[0] + row[2]) + row[4])):
    print("     ", name, [(g, ceil(aes(g, kb * 8000 / 11 * 25 / 13))) for g in (2, 3, 5, 7)])
sys.exit(1 if bad else 0)
