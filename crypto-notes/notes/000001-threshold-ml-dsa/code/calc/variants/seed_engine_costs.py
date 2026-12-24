"""Costs of the engine on seeds (proofs/seed-engine.md): counts, errors, rounds, and the rows of the designs that use it priced again.

Run:  python3 seed_engine_costs.py              (under a minute)
      python3 seed_engine_costs.py --controls   counts one message too few in each layer of the tree; the first check must then fail

A batch is priced apart from its places: salt, Join, link, folds, Open and Verdict. Each preparer is a dealer, as in the scripts of
the two designs that use it, whose functions price all other parts. Bytes are for one party. Work is an estimate in their units.
"""
import heapq
import json
import sys
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations
from math import ceil, comb, gcd, log2, prod
from pathlib import Path

import _cores as CO
import _rounding_costs as RC

HERE, Q, SHORT, bad = Path(__file__).resolve().parent, 8380417, "--controls" in sys.argv, []
EF, T256, TRING = 32, 14e-9, 1e-6        # bytes of an element of F_(q^11); seconds for a product in GF(2^256) and in GR(16, 260) (estimates)
LEAF, TREE, FOLD, FLAT = 4, 9.5, 5, 0.2      # products in K: a leaf at each party, a leaf at its dealer, a product under the folds (by masked sums; 2.5 on tables), and with no fold
WIDE = 2.5                                   # the same in the ring and in F, in products of that ring
LABEL, LANES = 0.36e-6, 0.13e-6              # seconds for the key of one label on one seed: units of the count for a call of F and a key schedule, between one lane and four, and on eight lanes (measured in unit_rates.py)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def tree(d):
    """Whole elements that a dealer inputs, and coins, step by step."""
    steps = [2 for k in range(d) for _ in range(k)] + [2 - SHORT] * d
    return sum(steps), len(steps)


def blocks(n, levels=None, most=8):
    """Block counts of least total 2b - 2 whose product exceeds n, on the given number of levels or on the fewest."""
    least = next(l for l in range(1, 99) if most ** l > n)
    levels = max(least, min(levels or least, ceil(log2(n + 1))))
    b = [next(x for x in range(2, most + 1) if x ** levels > n)] * levels
    for i in range(levels):
        if b[i] > 2 and prod(b) // b[i] * (b[i] - 1) > n:
            b[i] -= 1
    return b


values = lambda b: sum(2 * x - 2 for x in b)


def batch(M, f, products, leaves=0, ring=0, residues=0, l=256, n=9, lr=260, targets=None, opened=True, join=True, flat=False):
    """Bytes sent and received, bits of stream, seconds of products and levels for one batch. leaves: bits that ties read, over all dealers.
    flat: no level and no Open, which needs 3f + 1 preparers."""
    assert M > 3 * f or not flat
    t, ek, er, keys, known = targets or M, l / 8, lr / 2, comb(M - 1, f), comb(M - 2, f)
    d = ceil(log2(leaves / M + 66 * n)) if leaves else 0
    link, coins = (tree(d)[0] * ek + 89 * n / 8, 2 * ek * opened) if leaves else (0, 0)
    main = blocks(products + M * d)
    rings = [(ek, main)] + [(er, blocks(ring, len(main)))] * bool(ring) + [(EF, blocks(residues, len(main)))] * bool(residues)
    fold, each = sum(e * values(b) for e, b in rings) * (not flat), sum(e for e, _ in rings)
    last, verdict, tested = each * (not flat), each + EF * bool(leaves and not residues), (2 - flat) * each + EF * bool(leaves)
    tk = T256 * (ceil(l / 64) / 4) ** 1.58
    parts = dict(name=64 + 32 * (t - 1) * join, link=link + coins * (f + 1) / M, folds=fold * (2 * f + 1) / M + last * (f + 1) / M, verdict=verdict * (t - 1))
    return dict(sent=sum(parts.values()), down=64 * (t - 1) + 32 * join + (M - 1) * link + coins + fold + last + verdict, parts=parts, d=d, levels=-1 if flat else len(main), blocks=[] if flat else [b for _, b in rings],
                stream=8 * (link * ((M - 1) * known + keys) + (coins + fold + last + t * tested) * keys), masks=8 * link * ((M - 1) * known + keys), blinds=8 * t * tested * keys,
                labels=3 * keys * LABEL,      # one stream each for sources, masks and blinds
                secs=tk * (leaves * (LEAF + TREE / M) + products * (FLAT if flat else FOLD)) + (ring * TRING + residues * 121e-9) * (FLAT if flat else WIDE) + 3 * keys * LABEL)


def products(cols):
    """Products in the Shows that add these columns. The carry into the top place takes one product less than its column has bits."""
    carry = total = 0
    for i in range(len(cols) - 1):
        h = cols[i] + carry
        carry = h // 2
        total += max(h - 1, 0) if i == len(cols) - 2 else carry
    return total


@lru_cache(None)
def more(text, places, extra):
    """Products less Shows, for one output of a matrix on cores."""
    m = json.loads(text)
    inner, rows = CO.adders(m)
    col = lambda ops, x=(): [sum(i >= s for s in ops) + ([0] * (places - len(x)) + list(x))[i] for i in range(places)]
    return sum(products(c) - CO.column_shows(c) for c in [col(x) for x in inner] + [col(x, extra) for x in rows]) / m["k"]


def net_products(*args):
    """Products for one output of a code of the secret rounding."""
    keep, RC.node = RC.node, products
    try:
        return RC.network(*args)[0]
    finally:
        RC.node = keep


class Cores(CO.Engine):
    """The engine of cores on all seeds, unpacked, with this batch."""
    opt, blinds = {}, False

    def _true(s, x, m, places, extra=()):      # rows count products, and the set of the leaders has no leaf
        return dict(x, rows=x["rows"] + more(json.dumps(m), places, extra), leaves=23 * x["dealers"] / m["k"])

    def core(s, b, m, top="binary", pre=0): return s._true(super().core(b, m, top, pre), m, b + 4)
    def nonce(s, b, m): return s._true(super().nonce(b, m), m, b + 3, (s.f + 1,) * 3)

    def attempt(s, r, r2, top, low, masks):
        x, cols = super().attempt(r, r2, top, low, masks), [s.f + 3] + [s.f + 2] * 3
        return dict(x, rows=low + products(cols) if top == "binary" else low)

    def batch(s, rows, leaves, ring=0, key_tags=0):
        x = batch(s.M, s.f, int(rows), leaves, int(ring), **{"l": 260, **s.opt})
        s.last = x
        return dict(sent=x["sent"], down=x["down"], stream=x["stream"] + (x["secs"] - rows * 15e-9 - leaves * 62e-9) * CO.AES)

    def check(s, top):
        return (s._pair(top) * (s.T - 1), 1) if s.blinds and not s.tags() else super().check(top)


class Rounding(RC.Eng):
    """The engine of the secret rounding on all seeds, unpacked, with this batch. The ledger and its tags stay."""
    opt = {}

    def ahead(s, form, b, r, K):
        out, w, ledger = [], form == "window", 1100 + 32 * (s.M - 1)
        nets = [(1, [1] * s.f)] + RC.CODES.get((s.M, s.f), [])
        for a, net in zip(super().ahead(form, b, r, K), nets):
            rows, leaves = K * 1536 * a[5], K * 1536 * 23 * a[8] * w
            x = batch(s.M, s.f, int(K * 1536 * net_products(*net, s.f, b + 4, range(b - r + 4, b) if w else range(b))), leaves, **s.opt)
            secs = a[6] + (x["stream"] / RC.AES + x["secs"] - T256 * leaves / s.M * (9.5 + 4 * (s.M - 1))) / K
            down = a[9] + (x["down"] + ledger - s.fixed(rows, 0) - s.M * 17000 * w) / K
            out.append(a[:3] + (a[3] + (x["sent"] + ledger - s.fixed(rows, leaves)) / K,) + a[4:6] + (secs,) + a[7:9] + (down,))
        return out


def variant(cls, *args, **opt):
    e = cls(*args)
    e.blinds, e.opt = opt.pop("blinds", False), opt
    return e


def part(name, mark):
    """The functions of a design's script, without its tables."""
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


# ---- rounds. A wire has the number of the round whose reply gives it. Inputs and the reply of a sum in round 1 have the number 1.
def add(ops):
    n = len(ops[0])
    cols, out = [[o[i] for o in ops if o[i] is not None] for i in range(n)], []
    for i, h in enumerate(cols):
        heapq.heapify(h)
        if i == n - 2 and len(h) > 1:
            cols[i + 1].append(max(h) + 1)
        while i < n - 2 and len(h) > 1:
            t = max(heapq.heappop(h) for _ in range(min(3, len(h))))
            cols[i + 1].append(t + 1)
            heapq.heappush(h, t)
        out.append(max(h))
    return out


def code_rounds(k, cols, f, n, public):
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
    last = lambda s: one if sum(c for v, c in cnt.items() if v >> s & 1) == f else [1 if i in public else None for i in range(n)]
    return max(max(add([ready[v] for v in r] + [one] * cnt.get(1 << s, 0) + [last(s)])) for s, r in enumerate(rows))


def word(m, n, dithers=0):
    """The rounds of the n digits of a line of the matrix. dithers: random bits that join the top three digits."""
    one, more = [1] * n, [[None] * (n - 3) + [0] * 3] * dithers
    if m["k"] == 1:
        return add([one] * (m["dealers"] - 1) + [[0] * n] + more)
    ready, shift = {i: add([one] * c) for i, (_, c) in enumerate(m["cols"])}, lambda t, v: [None] + t[:-1] if abs(v) == 2 else t
    steps, rows = CO.network(m)
    for new, a, x, b, y in steps:
        ready[new] = add([shift(ready[a], x), shift(ready[b], y)])
    return [max(c) for c in zip(*(add([shift(ready[i], v) for i, v in r.items()] + more) for r in rows))]


def sizes(r2, low):
    """The low + 1 groups of the r2 - 4 middle digits, lowest first."""
    return tuple((r2 - 4) // (low + 1) + (i < (r2 - 4) % (low + 1)) for i in range(low + 1))


def core_rounds(f, m, bp, groups, top, b=None, new=True, wait=1, alone=False):
    """Last round of the program. groups: sizes, lowest first. b: places of a new nonce. wait: rounds from g to J. alone: new blocks and no attempt."""
    w = word(m, bp + 4) if new else [0] * (bp + 4)
    if alone:      # digits, products within groups and squares, with no carry and no adder for the top
        return max(*w, *(max(w[at:at + s]) + (s - 1).bit_length() for at, s in zip(accumulate(groups, initial=bp - sum(groups)), groups)), (top == "ring") * (max(w[bp:bp + 3]) + 1))
    t, at = (max(word(m, b + 3, f + 1)) + 1 + wait if b else 1), bp - sum(groups)
    for i, s in enumerate(groups):
        t, at = max(t, max(w[at:at + s]) + new * (s - 1).bit_length()) + (i > 0), at + s
    return max(t, new * (max(w[bp:bp + 3]) + 1), w[-1]) if top == "ring" else max(add([w[bp:], [t, None, None, None]] + [[0] * 4] * (f + 1)))


print("1. Controls")
check("the steps of the tree give d(d + 1) elements and d(d + 1)/2 coins", all(tree(d) == (d * (d + 1), d * (d + 1) // 2) for d in range(1, 26)))
if SHORT:
    sys.exit(1 if bad else 0)
TABLE = (("12 of 25", 25, 12, 38), ("8 of 17", 17, 8, 34), ("8 of 25", 25, 8, 31))


def table_batch(e):
    pre, low, mk = e.digits(9)[-1]
    m = min(e.matrices(), key=lambda m: e.total([(e.core(18, m, "ring", pre), 1, 1536)])[0] * (1 + CO.cut(m["weight"], 18) * 1536 / Q))
    c = e.core(18, m, "ring", pre)
    fx = e.batch(1536 * (24 * c["rows"] + 128 * low), 1536 * 24 * c["leaves"], 1536 * (72 + 128))
    return fx["sent"] / 1e3, fx["down"] / 1e3, e.total([], 0, fx)[2], m


got = [table_batch(CO.Engine(M, f, M))[0] for _, M, f, _ in TABLE]
check("the batch of Table 1 on cores by its own formula: %.1f, %.1f and %.1f kB, printed 38, 34 and (in its output) 31" % tuple(got), [round(x) for x in got] == [38, 34, 31])
ROWS = [("3 of 5", 5, 2, 3, 52, 9.9), ("4 of 7", 7, 3, 4, 66, 11.8), ("5 of 9", 9, 4, 5, 79, 13.2), ("7 of 13", 13, 6, 7, 93, 15.2), ("9 of 17", 17, 8, 9, 113, 17.6), ("13 of 25", 25, 12, 13, 152, 22.4),
        ("5 of 7, f 2", 7, 2, 5, 43, 8.8), ("9 of 13, f 4", 13, 4, 9, 57, 11.1), ("17 of 17, f 8", 17, 8, 17, 110, 18.1), ("17 of 25, f 8", 25, 8, 17, None, 14.2)]
old = {r[0]: (RC.window(RC.Eng(*r[1:4]), 196), RC.window(RC.Eng(*r[1:4]), 119), RC.coarse_eng(RC.Eng(*r[1:4]), 7)) for r in ROWS}
check("the kB per signature by their own formulas", all(r[4] in (None, round(old[r[0]][0]["kB"])) and round(old[r[0]][2]["kB"], 1) == r[5] for r in ROWS))
coin = batch(5, 2, 252000, join=False)
eights = 32 * (6 * 14 + 1 + 4)
check("the check of the engine for coins, 1,000 attempts among five: %.2f kB on levels of eight (printed 2.8), %.2f on our block counts" % (eights / 1e3, (coin["parts"]["folds"] + coin["parts"]["verdict"]) / 1e3),
      round(eights / 1e3, 1) == 2.8 and coin["parts"]["folds"] + coin["parts"]["verdict"] <= eights)
check("the rounds of the adders are those on cores (21 at 22 places)", max(word(table_batch(CO.Engine(25, 12, 25))[3], 22)) - 1 == CO.depth(table_batch(CO.Engine(25, 12, 25))[3], 22) == 21)
check("an adder of three words on 20 places takes 36 Shows and 39 products", (RC.node([3] * 20), products([3] * 20)) == (36, 39))

print("\n2. Errors, in bits")


def prime(n):
    if n < 4 or n % 2 == 0:
        return n in (2, 3)
    s = (n - 1 & 1 - n).bit_length() - 1
    return all(pow(a, n - 1 >> s, n) == 1 or any(pow(a, n - 1 >> s - r, n) == n - 1 for r in range(s)) for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37) if a % n)


def factor(n):
    if n == 1 or prime(n):
        return [n] * (n > 1)
    d = next((p for p in [59649589127497217] + list(range(2, 2000)) if n % p == 0 and p < n), None)
    c = 1
    while d in (None, n):
        x = y = 2
        d, c = 1, c + 1
        while d == 1:
            x, y = (x * x + c) % n, ((y * y + c) ** 2 + c) % n
            d = gcd(x - y, n)
    return factor(d) + factor(n // d)


def largest(l, bound):
    pieces, done = [], {}
    for d in range(1, l + 1):
        if l % d == 0:
            done[d] = (2 ** d - 1) // prod(v for e, v in done.items() if d % e == 0)
            pieces += factor(done[d])
    assert prod(pieces) == 2 ** l - 1
    found = {1}
    for p in pieces:
        found |= {x * p for x in found if x * p < bound}
    return max(found)


top = max(2 ** 20 * (Q - 1) * (2 ** 23 - 1) + Q, 2 * (Q - 1) + Q * (2 ** 43 - 2))
check("a gap of the link lies under 2^66 (2^%.3f), and a quotient fits 43 bits" % log2(top), top < 2 ** 66 and 2 ** 20 * (Q - 1) * (2 ** 23 - 1) // Q + 1 < 2 ** 43)
lg = lambda x: round(log2(x), 1)
for n, l in ((9, 256), (9, 260), (11, 260), (11, 320)):
    g66, g67 = largest(l, 2 ** 66), largest(l, 2 ** 67)
    link = Q ** -n + g66 / (2 ** l - 1)
    print(f"   n {n}, l {l}: largest divisor under 2^66 and 2^67: 2^{log2(g66):.2f}, 2^{log2(g67):.2f}; sums {lg(Q ** -n)}, exponent {lg(g66 / (2 ** l - 1))}, both {lg(link)}, over 2^64 batches {lg(link * 2 ** 64)},",
          f"over 2^128 calls if hashed {lg(link * 2 ** 128)}; a call: bits only {lg(14 * 2.0 ** -l)}, with the ring {lg(14 * (2.0 ** -l + 2.0 ** -260))}, with residues {lg(14 * (2.0 ** -l + 2.0 ** -260 + Q ** -11))}")
check("the divisor under 2^67 at 256 bits is the printed 2^66.6", round(log2(largest(256, 2 ** 67)), 1) == 66.6)
print("   a test: Join -256, Verdict", lg(Q ** -11))

print("\n3. One batch: kB sent (name, link, folds, verdict), received, core-seconds (masks of links, blinds, keys of labels, products), d, block counts | the design's own count")
line = lambda x: "%.1f (%s), %.0f, %.3g s (%.2g, %.2g, %.2g, %.2g), d %d, %s" % (x["sent"] / 1e3, ", ".join("%.1f" % (v / 1e3) for v in x["parts"].values()), x["down"] / 1e3,
                                                                           x["stream"] / CO.AES + x["secs"], x["masks"] / CO.AES, x["blinds"] / CO.AES, x["labels"], x["secs"] - x["labels"], x["d"], x["blocks"])
SHAPE = {}
for name, M, f, T, *_ in ROWS:
    w, e = old[name][0], RC.Eng(M, f, T)
    net = next(x for x in [(1, [1] * f)] + RC.CODES.get((M, f), []) if abs(RC.network(*x, f, w["b"] + 4, range(w["b"] - w["r"] + 4, w["b"]))[0] - w["shows"]) < 1e-9)
    rows, leaves = 32 * 1536 * w["shows"], 32 * 1536 * 23 * len(net[1]) / net[0]
    n = int(32 * 1536 * net_products(*net, f, w["b"] + 4, range(w["b"] - w["r"] + 4, w["b"])))
    SHAPE[name] = (M, f, n, leaves, net, w)
    ledger = 1100 + 32 * (M - 1)
    print("   rounding, 32 attempts,", name, "|", line(batch(M, f, n, leaves)), "| %.1f, %.0f" % ((e.fixed(rows, leaves) - ledger) / 1e3, (e.fixed(rows, 0) - ledger + M * 17000) / 1e3))
    if M > 3 * f:
        print("      with no fold |", line(batch(M, f, n, leaves, flat=True)))
COARSE = {}
for name, M, f, T, *_ in ROWS:
    rows = 32 * 1536 * old[name][2]["shows"]
    net = next(x for x in [(1, [1] * f)] + RC.CODES.get((M, f), []) if abs(RC.network(*x, f, 11, range(7))[0] - old[name][2]["shows"]) < 1e-9)
    COARSE[name] = (int(32 * 1536 * net_products(*net, f, 11, range(7))), net)
    print("   coarse, 32 attempts,", name, "|", line(batch(M, f, COARSE[name][0])), "| %.1f" % ((RC.Eng(M, f, T).fixed(rows, 0) - 1100 - 32 * (M - 1)) / 1e3))
for name, M, f, _ in TABLE:
    for opt in ({}, dict(flat=True) if M > 3 * f else dict(l=320, n=11, opened=False)):
        e = variant(Cores, M, f, M, **opt)
        table_batch(e)
        print("   cores, ring top, 128 attempts, 24 cores,", name, opt, "|", line(e.last), "| %.1f, %.0f, %.2g s" % table_batch(CO.Engine(M, f, M))[:3])

for M, f, r0, lv in ((17, 8, 22, 8), (25, 12, 22, 8)):
    more_keys = (r0 + lv + M - 1) * comb(M - 1, f)      # a key for each round of masks, for the last masks and for each target, less the two that are priced
    print(f"   {M}, {f}: one label %.2g s (%.2g on eight lanes); a key for each round and target would add %.2g s (%.2g)" % (comb(M - 1, f) * LABEL, comb(M - 1, f) * LANES, more_keys * LABEL, more_keys * LANES))
x = batch(*SHAPE["13 of 25"][:4])
print("   streams from KMAC at 0.45 GB/s, rounding 13 of 25: %.0f s for %.0f" % (x["stream"] / 8 / 0.45e9 + x["secs"], x["stream"] / CO.AES + x["secs"]))
K1, part_ = 32 * 1536, 13 / 25      # blocks of AES in the streams of C+, rounding 13 of 25: sources, masks of inputs, of gates and of links
src, inp, gates, lk = (K1 * 23 / 3 * 28 + 13 * 32 * 24 * 256) * part_ / 128, K1 * 23 / 3 * 23 * part_ / 128, K1 * 183 / 128, 25 * part_ * 380 * 2
over = lambda sq: round(log2(2 * sq) - 129 + 64 - log2(32 / 3.5))      # two hidden sets: C+ and the further set that serves tags
print("   the term for AES in counter mode over 2^64 signatures at 13 of 25: 2^%d with a key for each round, 2^%d with one stream for all masks" % (over(src ** 2 + inp ** 2 + gates ** 2 / 21 + lk ** 2), over(src ** 2 + (inp + gates + lk) ** 2)))
print("   the same for one batch that is joined: 2^%.0f and 2^%.0f" % tuple(log2(2 * x) - 129 for x in (src ** 2 + inp ** 2 + gates ** 2 / 21 + lk ** 2, src ** 2 + (inp + gates + lk) ** 2)))
print("   set-up, kB sent and kept; key generation for the window, kB sent (squares and cubes, pieces in two rings, a tag key for each holder, rho, t, check)")
for M, f in ((5, 2), (17, 8), (25, 12)):
    y = batch(M, f, 1, residues=4 * 1536 + 1536 * M)
    made = (4 * 1536 * 23 + M * 256 * 11 * 23) / 8 + 1280 * 43 / 8 + (256 + 1536 * 23) / 8 * (f + 1) / M + y["sent"]
    print("   %d, %d: %.1f, %.1f; %.0f" % (M, f, (comb(M, f) * (M - f - 2) * 32 / M + 64 + 32 * (M - 1)) / 1e3, comb(M - 1, f) * 32 / 1e3, made / 1e3))

print("\n4. Rounds before the message: salt and Join + program + levels + Open and Verdict; tags ride on the first level")
for name in ("3 of 5", "7 of 13", "9 of 17", "13 of 25", "5 of 7, f 2", "9 of 13, f 4", "17 of 25, f 8"):
    M, f, n, leaves, net, w = SHAPE[name]
    r0, lv = max(code_rounds(*net, f, w["b"] + 4, range(w["b"] - w["r"] + 4, w["b"])), 5), batch(M, f, n, leaves)["levels"]
    c0, cl = code_rounds(*COARSE[name][1], f, 11, range(7)), batch(M, f, COARSE[name][0])["levels"]
    print(f"   rounding {name}: b {w['b']}, 2 + {r0} + {lv} + 2 = {r0 + lv + 4}; coarse 2 + {c0} + {cl} + 2 = {c0 + cl + 4}" + f"; with no fold, where tags take a round of their own, {r0 + 4} and {c0 + 4}" * (M > 3 * f))
for name, M, f, bp, b, groups in (("3 of 5", 5, 2, 16, 18, (3, 2)), ("9 of 17", 17, 8, 18, 20, (3, 2)), ("13 of 25", 25, 12, 19, 20, (3, 3)), ("8 corrupt among 25", 25, 8, 18, 20, (3, 2))):
    e = Cores(M, f, f + 1)
    m = min(e.matrices(), key=lambda m: e.total([(e.core(bp, m), 1, 1536)])[0]) if f > 2 else e.matrices()[0]
    c, y, a = e.core(bp, m, "binary", 5), e.nonce(b, m), e.attempt(11, 9, "binary", 1, 1)
    lv, few = batch(M, f, int(32 * (1536 * (0.6 * c["rows"] + a["rows"]) + 320 * y["rows"])), 1)["levels"], batch(M, f, 32 * 1536 * a["rows"])["levels"]
    lb, lr = (batch(M, f, int(32 * 1536 * (0.6 * c["rows"] + e.attempt(11, 9, t, 1, 1)["rows"])), 1)["levels"] for t in ("binary", "ring"))      # with no new nonces
    r = [core_rounds(f, m, bp, groups, "binary", b), core_rounds(f, m, bp, groups, "binary", b, wait=0), core_rounds(f, m, bp, groups, "binary"), core_rounds(f, m, bp, groups, "ring")]
    z = [core_rounds(f, m, bp, groups, t, new=False) for t in ("binary", "ring")]
    print(f"   cores {name}: levels {lv}, {lb} and {lr}; new nonces and blocks {r[0] + lv + 4} (program {r[0]}; {r[1] + lv + 4} if the coordinator adds the term in g to J); new blocks only {r[2] + lb + 4}, ring top {r[3] + lr + 4};",
          f"carried items only {z[0] + few + 4}, ring top {z[1] + len(blocks(32 * 1536)) + 4}" + f"; with no fold, where tags take a round of their own, {r[0] + 4}, {r[2] + 4} and {z[0] + 4}, and with no tags {r[2] + 3} and {z[0] + 3}, ring top {r[3] + 3} and {z[1] + 3}" * (M > 3 * f))
for name, M, f, _ in TABLE[:2]:
    e = variant(Cores, M, f, M)
    m = table_batch(e)[3]
    print(f"   the batch of Table 1 on cores, {name}, at b = 18:", core_rounds(f, m, 18, (3, 2), "ring") + e.last["levels"] + 4)
print("   the steps of the two files by the same rule (a round for the tags of the rounding; folds of 16, and of 4 in the ring; three echoes, link and lists):",
      [2 + r0 + 1 + 2 + ceil(log2(32 * 1536 * old[k][0]["shows"]) / 4) + 3 for k, r0 in (("3 of 5", 20), ("9 of 17", 22), ("13 of 25", 22))], 2 + 22 + 2 + ceil(log2(307200) / 2) + 3)
print("   coins, 1,000 attempts: 1 + 25 + levels + 2 after the salt =", [28 + batch(t, f, 1000 * p)["levels"] for t, f, p in ((5, 2, 252), (17, 8, 409))], "with Join, one more than printed")

print("\n5. The secret rounding priced again: kB sent / received / core-seconds, printed formulas -> this engine (at 11 sums and 320 bits, hashed)")
three = lambda w: "%.1f/%.0f/%.2g" % (w["kB"], w["down"], w["secs"])
moves = []
for name, M, f, T, *_ in ROWS:
    e, wide = variant(Rounding, M, f, T), variant(Rounding, M, f, T, l=320, n=11, opened=False)
    new = RC.window(e, 196), RC.window(e, 119), RC.coarse_eng(e, 7)
    first = [round(RC.window(x, 196, K=8)["first"]) for x in (RC.Eng(M, f, T), e)]
    moves += [n["kB"] / o["kB"] - 1 for n, o in zip(new, old[name])]
    print("  ", name, "| m 196:", three(old[name][0]), "->", three(new[0]), "(" + three(RC.window(wide, 196)) + ") | m 119:", three(old[name][1]), "->", three(new[1]),
          "| coarse:", three(old[name][2]), "->", three(new[2]), "| batch of 8: %d -> %d" % tuple(first), flush=True)
    if M > 3 * f:
        e = variant(Rounding, M, f, T, flat=True)
        print("      with no fold |", three(RC.window(e, 196)), "|", three(RC.window(e, 119)), "|", three(RC.coarse_eng(e, 7)))
print("   change in kB sent: %.1f%% to %.1f%%" % (100 * min(moves), 100 * max(moves)))
print("   per-signature costs, margins 196, 166, 119, 90, 75 (no stages at 196 and 119); kB ahead; bits a place for tags, check, link and ledger")
for name, M, f, T, *_ in ROWS[:-1]:
    for e in (RC.Eng(M, f, T), variant(Rounding, M, f, T)):
        w = RC.window(e, 196)
        a = next(a for a in e.ahead("window", w["b"], w["r"], 32) if a[5] == w["shows"])
        print("    ", name, [round(RC.window(e, m)["kB"]) for m in (196, 166, 119, 90, 75)], [round(RC.window(e, m, lean=False)["kB"]) for m in (196, 119)], "%.1f; %.1f" % (w["ahead"], a[3] / 192 - w["r"]))
print("   with no stages at 13 of 25 on this engine, margins 196 and 119, sent/received and rounds:", "; ".join("%.0f/%.0f, %.1f" % (w["kB"], w["down"], w["rounds"]) for m in (196, 119) for w in [RC.window(variant(Rounding, 25, 12, 13), m, lean=False)]))
e = variant(Rounding, 3, 1, 2)
print("   2 of 3 on this engine:", [round(RC.window(e, m)["kB"]) for m in (196, 166, 119, 90, 75)], [round(RC.window(e, m, lean=False)["kB"]) for m in (196, 119)],
      "received %.0f in %.1f rounds; coarse %.1f, a signature %.1f | on the dealt adder with own pieces:" % (RC.window(e, 196)["down"], RC.window(e, 196)["rounds"], RC.coarse_eng(e, 7)["kB"], RC.coarse_eng(e, 7)["kB"] / 0.885),
      [round(RC.three_window(m, True)["kB"]) for m in (196, 166, 119, 90, 75)], "in %.1f round trips; coarse %.1f" % (RC.three_window(196, True)["rounds"], RC.three_coarse(7, True)["kB"]))
print("   pads from KMAC, the chain and the weights of ties, at 0.45 GB/s, as a share of the work at m = 196:", end=" ")
for name in ("3 of 5", "7 of 13", "9 of 17", "13 of 25"):
    M, f, n, leaves, net, w = SHAPE[name]
    x = RC.window(variant(Rounding, M, f, f + 1), 196)
    print("%.1f%%" % (100 * (x["A"] * (192 * (w["shows"] * 2 * f + 23 * (M - 1)) + 27 * leaves / 23 / 32) + x["down"] * 1e3) / 0.45e9 / x["secs"]), end=" ")
print()

print("\n6. Nunatak on cores priced again, binary top, three stages: batches of 32 | 128 | first signature")
G = part("nunatak_cores_costs.py", "show = lambda x")
four = lambda x: "%.0f/%.0f/%.2g" % tuple(x[:3])
got = []
for f in (2, 3, 4, 6, 8, 10, 12):
    a, b, c = CO.Engine(2 * f + 1, f, f + 1), variant(Cores, 2 * f + 1, f, f + 1), variant(Cores, 2 * f + 1, f, f + 1, l=320, n=11, opened=False)
    x = [[G["best"](e, "binary", 3, size=s) for e in (a, b)] for s in (32, 128)]
    got.append(round(x[0][0][0]))
    print(f"   {f + 1} of {2 * f + 1} |", four(x[0][0]), "->", four(x[0][1]), "(" + four(G["best"](c, "binary", 3)) + ") |", four(x[1][0]), "->", four(x[1][1]),
          "| %.0f -> %.0f" % tuple(min(G["best"](e, "binary", 3, first=K)[0] for K in (4, 6, 8)) for e in (a, b)), "| one stage", *[four(G["best"](e, "binary", 1)) for e in (a, b)], flush=True)
check("the printed rows return: 97, 121, 133, 159, 186, 209, 233", got == [97, 121, 133, 159, 186, 209, 233])

print("\n7. Local tests on cores priced again, batches of 128, within 16 rounds: printed -> this engine -> with step 8 by blinds; rounds")
L = part("local_cores_costs.py", 'print("1. Controls")')
got = []
for name, M, f, key, z in (("25 sign, 12 corrupt", 25, 12, L["ALL"], 20), ("17 prepare and sign, 8 corrupt", 17, 8, L["RAMP"], 23)):
    for top in ("ring", "binary"):
        x = [L["pick"](L["table"](e, key, top, 128, zbits=z, plans=[(4, 1, 3)]), 99) for e in (CO.Engine(M, f, M), variant(Cores, M, f, M), variant(Cores, M, f, M, blinds=True))]
        got.append(round(x[0][0][0]))
        pair = 165 if top == "ring" else 66      # step 8 receives pair * (M - 2) bytes more than it sends, which Engine.total leaves out
        true = [y[0][1] + y[1]["releases"] * d / 1e3 for y, d in zip(x, (pair * (M - 2), pair * (M - 2), -pair * (M - 2)))]
        pool = x[2][1]["releases"] * comb(M - 1, f) * (8 * pair * M / CO.AES + LABEL)
        print("  ", name, top, "|", " -> ".join(four(y[0]) + ", %.1f" % y[1]["rounds"] for y in x), "| received with step 8 counted in full: %.0f -> %.0f -> %.0f; blinds add %.2g s" % (*true, pool), flush=True)
check("the printed rows return: 125, 150, 103, 116", got == [125, 150, 103, 116])
for name, M, f, key, z in (("25 sign", 25, 12, L["ALL"], 20), ("17 sign", 17, 8, L["RAMP"], 23)):
    row = lambda e, plan, **k: four(L["pick"](L["table"](e, key, "ring", zbits=z, plans=[plan], **k), 99)[0])
    print("  ", name, "ring top; 9.7 rounds, no limit, batches of 32, first signature:", *[row(CO.Engine(M, f, M), p, **k) + " -> " + row(variant(Cores, M, f, M), p, **k) + ";"
          for p, k in (((8, 1, 1), {}), ((1, 1, 6), {}), ((4, 1, 3), dict(size=32)), ((4, 1, 3), dict(first=True)))],
          "first signature by blinds", row(variant(Cores, M, f, M, blinds=True), (4, 1, 3), first=True), flush=True)
print("   step 8, bytes sent, received and rounds: MACs and points | blinds; core-seconds for one set of blinds")
for M, f in ((25, 12), (17, 8)):
    for top, pair in (("binary", 66), ("ring", 165)):
        print(f"   {M} signers, {top}: {64 * (M - 1) + pair}, {(64 + pair) * (M - 1)}, 2 | {pair * (M - 1)}, {pair}, 1; {comb(M - 1, f) * (8 * pair * M / CO.AES + LABEL):.2g}")

def aes(e, items, size, mean, signs, ring=False):
    """Upper figures, with all bits at a seed read as one stream: a batch of new items only, the mean batch, and 2^64 signatures on mean batches."""
    def term(counts):
        part = lambda k: sum(l[k] * n * c for (l, n), c in zip(items, counts))
        e.batch(part("rows"), part("leaves"), ring * 1536 * (3 * counts[0] + size))
        return log2(2 * ((part("stream") + e.last["stream"] + 8 * size * e.tags_ahead("binary") * e.keys) / e.keys / 128) ** 2) - 129
    return tuple(ceil(10 * x) / 10 for x in (term([size] * len(items)), term(mean), term(mean) + 64 - log2(signs)))      # tenths, rounded up


e = variant(Cores, 25, 12, 13)
x = G["best"](e, "binary", 3)
(b, bp, r, r2, k), made = x[8], x[4] + 1
m, (pre, lo, mk) = next(m for m in e.matrices() if m["k"] == k), e.digits(r2)[-1]
items = [(e.core(bp, m, "binary", pre), 1536), (e.attempt(r, r2, "binary", lo, mk), 1536), (e.nonce(b, m), 1280)]
print("   the term for AES at f = 12, at most 2 to the: new items only, mean batch, 2^64 signatures | Nunatak, batches of 32 and 128:", *[aes(e, items, s, [s * x[5] / made, s, s * x[6] / made], s / made) for s in (32, 128)], end=" ")
for top in ("ring", "binary"):
    e = variant(Cores, 25, 12, 25)
    y = L["pick"](L["table"](e, L["ALL"], top, 128, zbits=20, plans=[(4, 1, 3)]), 99)
    (b, r, r2, pre, k), n = y[3][:5], y[1]
    m, (_, lo, mk) = next(m for m in e.matrices() if m["k"] == k), next(d for d in e.digits(r2) if d[0] == pre)
    print("| local tests,", top, aes(e, [(e.core(b, m, top, pre), 1536), (e.attempt(r, r2, top, lo, mk), 1536)], 128, [128 * n["made"] / n["attempts"], 128], 128 / n["attempts"], top == "ring"), end=" ")
print()

print("\n8. The largest block count: levels, elements, kB of 32 bytes, roots, for 2^21 and 2^23 products")
for most in (2, 3, 4, 6, 8, 16, 32):
    print("  ", most, *[(len(b), values(b), round(values(b) * 0.032, 1), 2 * max(b) - 2) for b in (blocks(2 ** 21, most=most), blocks(2 ** 23, most=most))])
print("   the ring fold for 307,200 rows: levels of eight", values([2] + [8] * 6) * 0.13, "kB; spread over eight levels", values(blocks(307200, 8)) * 0.13)

print("\n9. Other coins: rounds added, bytes sent, core-seconds of blinds and coins")
for name in ("3 of 5", "9 of 17", "13 of 25"):
    M, f, n, leaves = SHAPE[name][:4]
    x, keys = batch(M, f, n, leaves), comb(M - 1, f)
    one = lambda k: (k * 32 * (f + 1) / M, 8 * 32 * k * (M + 1) * keys / CO.AES)
    k, t = x["levels"] + 1, tree(x["d"])[1]
    h, wide = batch(M, f, n, leaves, opened=False), batch(M, f, n, leaves, l=320, n=11, opened=False)
    print(f"   {name}: opened for the folds {k}, %.0f, %.2g; opened in the tree {2 * t - 1}, %.0f, %.2g;" % (*one(k), t * 32 * (f + 1) / M, 8 * 32 * t * keys / CO.AES),
          "link with two opened coins %.1f/%.0f/%.2g, hashed %.1f/%.0f/%.2g, hashed at 11 and 320 %.1f/%.0f/%.2g" % tuple(v for y in (x, h, wide) for v in (y["sent"] / 1e3, y["down"] / 1e3, y["stream"] / CO.AES + y["secs"])))
print("   coins of a tree at depths 17 to 19:", [tree(d)[1] for d in (17, 18, 19)])
print("   the last layer as an own claim: kB less, of, more products in %, levels before and after")
for name in ("3 of 5", "9 of 17", "13 of 25"):
    M, f, n, leaves = SHAPE[name][:4]
    x = batch(M, f, n, leaves)
    print("  ", name, "%.1f, %.1f, %.0f, %d, %d" % (2 * x["d"] * 0.032, x["parts"]["link"] / 1e3, 50 * leaves / n, x["levels"], len(blocks(int(n + leaves / 2)))))
for name in ("3 of 5", "13 of 25"):
    M, f, n, leaves = SHAPE[name][:4]
    each, own = tree(ceil(log2(32 * 1536 * 23 + 594)))[0] * 32 + 89 * 9 / 8, tree(batch(M, f, n, leaves)["d"])[0] * 32 + 89 * 9 / 8
    print(f"   f fixed dealers at {name}: links received {(M - 1) * own / 1e3:.0f} -> {f * each / 1e3:.0f} kB")

print("\n10. Published checks for m products among n = 2f + 1, kB from a party, at elements of d bits")
for m in (2 ** 20, 2 ** 23):
    for n in (3, 5, 11, 25):
        f, ours = n // 2, batch(n, n // 2, m)
        print(f"   m 2^{log2(m):.0f}, n {n}: this engine %.1f in %d rounds | Boyle et al. 2020, Shamir form, d 256: %.1f; replicated form, d 46 and 256: %.1f, %.1f | Goyal and Song, k 8, our count: %.1f" % (
            (ours["parts"]["folds"] + ours["parts"]["verdict"]) / 1e3, ours["levels"] + 2, (10 * n + n * log2(m)) * 0.032,
            *[(2 * comb(n - 1, f) + 2.5 * n + n * log2(m)) * d / 8e3 for d in (46, 256)], ours["levels"] * (14 * 5.5 + n + 1) * 0.032))
lm = 23
for n in (5, 25):
    f = n // 2
    ours = lambda b: ((values(b) + (f + 1) / n + n - 1) * 0.032, len(b) + 2)
    print(f"   m 2^23, n {n}: this engine, blocks of 8 %.1f in %d rounds, blocks of 2 %.1f in %d" % (*ours(blocks(2 ** lm)), *ours(blocks(2 ** lm, most=2))),
          "| Boyle et al., lists once to a relay, 3 log m + 10 n: %.1f, lists received %.0f" % ((3 * lm + 10 * n) * 0.032, (n - 1) * 3 * lm * 0.032),
          "| Li et al., 4 log m + 6: %.1f; with coins and four openings to all %.1f in %d rounds" % ((4 * lm + 6) * 0.032, (4 * lm + 2 + (lm + 5) * (n - 1)) * 0.032, 2 * lm + 3),
          "| Goyal and Song on seeds, one element a product, coins and three values to all: %.1f" % ((8 * 14 + 12 * (n - 1)) * 0.032),
          "| if each party proved its own terms in one list on blocks of 2, lists received %.0f" % ((n - 1) * 2 * 24 * 0.032))
check("their formula returns Table 2 of Boyle et al. 2020 at m = 2^15 (0.13, 0.22, 0.41, 0.97) and Table 1 at n = 25 (0.02)",
      all(abs((2 * comb(n - 1, n // 2) + 2.5 * n + 15 * n) * 46 / 2 ** 15 - v) < 0.02 for n, v in ((5, .13), (7, .22), (9, .41), (11, .97))) and round(25 * 25 / 2 ** 15, 2) == 0.02)
print("   bits per AND over all parties: panel and replies", [(n, 2 * n, 2 * n - 2) for n in (5, 25)], "(coordinator outside, inside); a king with streams, 3f:", [(n, 3 * (n // 2)) for n in (5, 25)])
print("   this engine on levels of two, 2^20 products among three: %.1f kB in %d rounds" % ((values(blocks(2 ** 20, most=2)) + 3) * 0.032, len(blocks(2 ** 20, most=2)) + 2))
print("   three parties, Boyle et al. 2019: 1 + 4 log m elements =", [1 + 4 * k for k in (20, 23)], "or", [round((1 + 4 * k) * 0.032, 1) for k in (20, 23)], "kB at 256 bits")
print("   bits that a dealer lists for the tie of one value of 23 bits: link", [(k, round(8 * batch(*SHAPE[k][:4])["parts"]["link"] * SHAPE[k][0] * 23 / SHAPE[k][3], 1)) for k in ("3 of 5", "9 of 17", "13 of 25")],
      "; cut and choose, 46(B - 1) listed and 93(B - 1) opened:", [(B, 46 * (B - 1), 93 * (B - 1)) for B in (3, 5)])
sys.exit(1 if bad else 0)
