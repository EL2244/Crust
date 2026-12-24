#!/usr/bin/env python3
"""The order of bytes of the engine over modules (proofs/moulin-engine-modules-bytes.md).

Run: python3 modules_bytes.py
Part 1 lists the engine's fields of each round. Part 2 tests the orders inside values at the true sizes. Part 3 writes and reads the engine's fields of each reply on a small shape,
with the true moduli and widths. Part 4 counts bytes and compares them with engine_modules.py and with the counts for blocks and for carries, at the attempts of variants/block_attempts.out.
The tests on widths, orders and replies and the count of bytes have planted changes that they must catch. All values are public test values on integers. MB is 10^6 bytes.
"""
import random
import sys
from functools import lru_cache
from importlib import import_module
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent.parent / "variants"))
costs, EM, B, K, W = (import_module(m) for m in ("costs", "engine_modules", "block", "_carries_count", "_block_walk"))
P, PR = W.P, (2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103)
Q1, Q2, Q3, QC = PR, PR[:3], PR[1:3], PR[1:]
TRUE = dict(d=256, rank=64, esc=24, cut=64, wide=8, rows=256, lanes=24)       # degree, ranks, pieces, rows or columns in a block, rows of a projection
SMALL = dict(d=6, rank=2, esc=1, cut=3, wide=1, rows=3, lanes=2)
PB = [17 * 2**127, 13 * 2**36, 5 * 2**38] + [3 * 2**42] * 16 + [7 * 2**49, 3 * 2**42]
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


clog = lambda m: (m - 1).bit_length()
res = lambda count, primes: [("mod", count, p) for p in primes]


def fields(s, t, digit, cts, opened, carries=False):
    """The engine's fields by step: (name, route, vectors). opened gives the count of opened slots of each uncut pair.
    A vector is (mod, count, m), (int, count, bits), (sgn, count, bits) or (dig, count, T)."""
    d, k, n, h = s["d"], s["rank"], s["d"] * s["cut"], s["d"] // 2
    tri, uc, blocks = k * (k + 1) // 2 * d, (k * (k + 1) + k * k + 2) // 3 * d, k // s["wide"]
    bits = [68 if digit == 3 else 67, 21, 22] + [23] * (2 * blocks) + [27, 23]
    parts = 2 * len(bits) * (s["rows"] // 2 if s is TRUE else h) + (12 + s["lanes"]) * h
    mods = [Q1] * 4 + [Q2] * 4 + [Q3] * 4 + [Q1] * s["lanes"]
    claims = lambda w: [(w + str(c), "sum", res(h, q)) for c, q in enumerate(mods)]
    every, shown = len(opened) * n, sum(opened)
    if carries:
        up = [("dig", every, t), ("mod", shown, P)]
        hand = [[("dig", n * sum(1 for j, o in enumerate(opened) if j % t == r and o < n), t)] for r in range(t)]
    else:
        up = [("mod", every, 2 ** (40 + clog(15 * t + 1)))]
        hand = [[("mod", sum(n - o for j, o in enumerate(opened) if j % t == r), P)] for r in range(t)]
    return {
        "upload": [("Ua", "list", res(s["esc"] * d, Q3))] + [("ct%d" % j, "sum", res(d, QC)) for j in range(cts * s["cut"])]
        + [("Ka", "sum", res(k * k * d, Q2)), ("Kb", "sum", res(k * (k + 1) * d, Q2)), ("Ub", "sum", res(2 * k * d, Q3)), ("Uc", "wide", [("int", uc, 104)]),
           ("Ca", "sum", res(k * d, Q3)), ("Cb", "sum", res(parts, Q3)), ("Cm", "sum", res(parts, Q1))],
        "key": [("Ko", "wide", [("int", tri, 75)])],
        "multiply": [("products", "decode", up, [("mod", shown, P)], hand)] + [("pr%d" % (i + 1), "wide", [("sgn", s["rows"], b)]) for i, b in enumerate(bits)],
        "commit": claims("cl") + [("fm Ua", "list", res(s["esc"] * d, Q3)), ("fm Ub", "sum", res(2 * k * d, Q3)), ("fm Uc", "wide", [("int", uc, 99)]),
                                  ("fm Ca", "sum", res(k * d, Q3)), ("fm Cb", "sum", res(parts, Q3)), ("fm Ko", "wide", [("int", tri, 70)])] + claims("fm cl"),
        "respond": [("an rk", "list", [("sgn", s["esc"] * d, 14)]), ("an ck", "wide", [("sgn", k * d, 14)])]}


def shape(v, terms=1):
    """Words, bits of a word, the offset, and the bound on each word."""
    kind, count, x = v
    if kind == "mod":
        return count, clog(x), 0, [x] * count
    if kind == "dig":
        words = -(-count // 11)
        return words, clog(x**11), 0, [x**11] * (words - 1) + [x ** (count - 11 * (words - 1))] * (words > 0)
    w = x + clog(terms)
    return count, w, terms * 2 ** (x - 1) * (kind == "sgn"), [2**w] * count


size = lambda v, terms=1: (lambda c, w: (c * w + 7) // 8)(*((-(-v[1] // 11), clog(v[2] ** 11)) if v[0] == "dig" else (v[1], clog(v[2]) if v[0] == "mod" else v[2] + clog(terms))))


def form(step, t, rank):
    """The vectors of a reply in order, each with its number of terms: the common part, then the private part."""
    common, private = [], []
    for f in step:
        if f[1] == "decode":
            common, private = common + [(v, 1) for v in f[3]], private + [(v, 1) for v in f[4][rank]]
        else:
            common += [(v, t if f[1] == "wide" else 1) for v in f[2]] * (t if f[1] == "list" else 1)
    return common, private


def write(v, terms, vals, plant=None):
    words, w, off, _ = shape(v, terms)
    w -= plant == "narrow sums" and terms > 1
    if v[0] == "dig":
        vals = [sum(x * v[2] ** i for i, x in enumerate(vals[11 * j:11 * j + 11])) for j in range(words)]
    return (sum((x + off) % 2**w << w * i for i, x in enumerate(vals))).to_bytes((words * w + 7) // 8, "little")


def read(vectors, data, plant=None):
    """C3 on a string: the lists of values, or None."""
    out, at = [], 0
    for v, terms in vectors:
        words, w, off, top = shape(v, terms)
        w -= plant == "narrow sums" and terms > 1
        x, at = int.from_bytes(data[at:at + (words * w + 7) // 8], "little"), at + (words * w + 7) // 8
        vals = [x >> w * i & (2**w - 1) for i in range(words)]
        top = [2**w] * words if plant == "no range" else top[:-1] + [v[2] ** 11] if plant == "no last word" and v[0] == "dig" and words else top
        if x >> words * w and plant != "no padding" or any(a >= b for a, b in zip(vals, top)):
            return None
        if v[0] == "dig":
            vals = [a // v[2] ** i % v[2] for a in vals for i in range(11)][:v[1]]
        out.append([(a - off) % v[2] if v[0] == "mod" else a - off for a in vals])
    return out if at == len(data) or plant == "no length" and at < len(data) else None


def part1():
    print("Part 1, bytes that one party sends in each field, at the high digit 5 and 17 parties: the 64 samples of one ciphertext, 176 pairs, all projections, all claims")
    for name, step in fields(TRUE, 17, 5, 1, [0] * 176).items():
        total = {}
        for f in step:
            head = f[0].rstrip("0123456789")
            total[head] = total.get(head, 0) + sum(size(v) for v in f[2])
        print(" ", name + ":", "; ".join("%s %s" % (a, format(b, ",")) for a, b in total.items()))
    q2 = PR[0] * PR[1] * PR[2]
    fits = lambda cut, bits: (2 * (q2 - 1) + 2**cut) // 2 ** (cut + 1) < 2**bits
    check("each cut value fits its width, and not in one bit less", all(fits(c, b) and not fits(c, b - 1) for c, b in ((14, 104), (19, 99), (43, 75), (48, 70))))
    own = lambda pb, bits: all(x < 4 ** (b - 1) for x, b in zip(pb, bits))
    bits = [67, 21, 22] + [23] * 16 + [27, 23]
    check("a projection that passes the own E2 and a response that passes the own E5 fit their widths", own(PB, bits) and own([2**133], [68]) and 4600 < 2**13)
    check("plant: the bound of a block does not fit 67 bits", not own([2**133], [67]))
    check("squared lengths of false sums stay below 2^156 and 2^158", [256 * 4 ** (b + 7) for b in (67, 68)] == [2**156, 2**158])


def places(plant=None):
    k, once = 64, lambda xs, n: sorted(xs) == list(range(n))
    tri = lambda a, b: k * a - a * (a - 1) // 2 + b - a + (plant == "triangle" and a > 0)
    ok = {"triangle": once([tri(a, b) for a in range(k) for b in range(a, k)], 2080)}
    entries = [("sk", 0, b) for b in range(k)] + [("tk", a, b) for a in range(k) for b in range(k)] + [("uk", a, b) for a in range(k) for b in range(k)]
    cells = {(m // 6, m // 3 % 2, m % (2 if plant == "pack" else 3)) for m in range(len(entries))}      # row, column and digit in Uc
    ok["pack"] = cells == {(a, b, c) for a in range(1376) for b in range(2) for c in range(3)}
    step = 7 if plant == "lists" else 8
    lists = [[("sk", 0, b) for b in range(k)], [("wk", a, b) for a in range(k) for b in range(2)]]
    turn = (lambda a, b: (b, a)) if plant == "blocks" else (lambda a, b: (a, b))                # the plant takes rows of (tk, e0) in place of columns
    lists += [[(x, *turn(a, b)) for x in ("tk", "e0") for a in range(k) for b in range(step * m, step * m + 8)] for m in range(8)]
    lists += [[(x, a, b) for x, c in (("uk", k), ("e1", k + 1)) for a in range(step * m, step * m + 8) for b in range(c)] for m in range(8)]
    lists += [[("e6", a, b) for a in range(1376) for b in range(2)]]
    want = entries + [(x, a, b) for x, r, c in (("wk", k, 2), ("e0", k, k), ("e1", k, k + 1), ("e6", 1376, 2)) for a in range(r) for b in range(c)]
    ok["lists"] = sorted(e for l in lists for e in l) == sorted(want) and len(lists) == 19
    home = {e: i for i, l in enumerate(lists) for e in l}
    ok["blocks"] = all(len({home.get((x, a, b)) for x in ("tk", "e0") for a in range(k)}) == 1 for b in range(k)) and all(
        len({home.get((x, a, b)) for x, c in (("uk", k), ("e1", k + 1)) for b in range(c)}) == 1 for a in range(k))       # a column of (tk, e0), a row of (uk, e1)
    ok["samples"] = once([(63 if plant == "samples" else 64) * m + i for m in range(648) for i in range(64)], 41472)     # also the order of list 1, by 256 j + c
    ok["escrow rows"] = once([(1 if plant == "escrow rows" else 2) * a + b for a in range(k) for b in range(2)], 128)
    ok["list 21"] = all(once([(24 if plant == "list 21" else 48) * r + 24 * e + a for r in range(t) for e in range(2) for a in range(24)] + [48 * t + a for a in range(128)], 48 * t + 128) for t in (2, 17, 128))
    ok["masks"] = once([2 * i - 2 + e for i in range(1, 22) for e in range(2)] + [(41 if plant == "masks" else 42) + c for c in range(36)], 78)
    ok["parts"] = once([256 * (u // 2) + 2 * c + (0 if plant == "parts" else u % 2) for u in range(78) for c in range(128)], 39 * 256)
    ok["pieces"] = once([(128 if plant == "pieces" else 256) * i + c for i in range(64) for c in range(256)], 16384)
    ok["weights"] = once([(0 if plant == "weights" else 256) * i + r for i in range(19) for r in range(256)], 4864)
    return ok, [256 * len(l) for l in lists]


def part2():
    print("Part 2, places")
    ok, lengths = places()
    check("each order is one to one, and a column of (tk, e0) or a row of (uk, e1) lies in one list: " + ", ".join(ok), all(ok.values()))
    print("  coefficients of the lists 2 to 20:", ", ".join(format(x, ",") for x in lengths[:3] + lengths[10:11] + lengths[-1:]), "(sk, wk, columns, rows, e6)")
    for plant in ok:
        check("plant in " + plant, not places(plant)[0][plant])
    numbers = dict(samples=64 * 647 + 63, escrow=128 * 127 + 127, draws=4 * 727 + 3, signs=64 + 17, dithers=4 * (2 * 237 + 1) + 3, parties=256)
    check("the largest numbers lie below 2^16: " + ", ".join("%s %s" % (a, format(b, ",")) for a, b in numbers.items()), max(numbers.values()) < 2**16)
    check("plant: draws by the number of a cut pair pass 2^16", 4 * (64 * 727 + 63) + 3 >= 2**16)


def part3():
    print("Part 3, the engine's fields of each reply on a small shape")
    rng, n = random.Random(1), SMALL["d"] * SMALL["cut"]
    seen = {x: 0 for x in ("no padding", "no range", "no last word", "no length", "narrow sums")}
    trips = refused = 0
    ok = True
    for t in (2, 3, 17, 128):
        for digit in (5, 3):
            for carries in (False, True):
                opened = [0, n, 5, 0, n - 1]
                steps = fields(SMALL, t, digit, 2, opened, carries)
                for name, step in steps.items():
                    ok &= len({str(form(step, t, r)[0]) for r in range(t)}) == 1               # the common part reads no rank
                    for rank in {0, 1, t - 1}:
                        vec = sum(form(step, t, rank), [])
                        for how in ("low", "high", "random"):
                            span = lambda v, m: (0, v[2]) if v[0] in ("mod", "dig") else (-shape(v, m)[2], 2 ** shape(v, m)[1] - shape(v, m)[2])
                            pick = lambda a, b: a if how == "low" else b - 1 if how == "high" else rng.randrange(a, b)
                            vals = [[pick(*span(v, m)) for _ in range(v[1])] for v, m in vec]
                            data = b"".join(write(v, m, x) for (v, m), x in zip(vec, vals))
                            ok &= read(vec, data) == vals and len(data) == sum(size(v, m) for v, m in vec)
                            trips += 1
                            seen["no length"] += read(vec, data + b"\0") is None and read(vec, data[:-1]) is None and read(vec, data + b"\0", "no length") == vals
                        for _ in range(40):                                                  # a changed string is refused or has another reading
                            i = rng.randrange(8 * len(data))
                            bad = (int.from_bytes(data, "little") ^ 1 << i).to_bytes(len(data), "little")
                            got = read(vec, bad)
                            ok &= got != vals and (got is None or b"".join(write(v, m, x) for (v, m), x in zip(vec, got)) == bad)
                            refused += got is None
                        for v, m in vec:                                                     # second strings for one reading, which C3 must refuse
                            words, w, _, top = shape(v, m)
                            zero, length = int.from_bytes(write(v, m, [0] * v[1]), "little"), size(v, m)
                            tries = [("no padding", zero | 1 << max(0, 8 * length - 1))] * (8 * length > words * w)
                            tries += [("no range", top[0])] if v[0] == "mod" and words and top[0] < 2**w else []
                            tries += [("no last word", top[-1] << w * (words - 1))] if v[0] == "dig" and v[1] % 11 else []
                            for plant, x in tries:
                                x = x.to_bytes(length, "little")
                                ok &= read([(v, m)], x) is None
                                seen[plant] += read([(v, m)], x, plant) == [[0] * v[1]]
                            if m > 1:                                                        # the largest and least honest sums
                                for e in ((0, 2 ** v[2] - 1) if v[0] == "int" else (-2 ** (v[2] - 1), 2 ** (v[2] - 1) - 1)):
                                    ok &= read([(v, m)], write(v, m, [m * e] * v[1])) == [[m * e] * v[1]]
                                    seen["narrow sums"] += read([(v, m)], write(v, m, [m * e] * v[1], "narrow sums"), "narrow sums") != [[m * e] * v[1]]
    check("%d replies are read back, each admitted string is the writing of its reading, extreme honest sums fit, and %d changed strings are refused" % (trips, refused), ok)
    for plant, count in seen.items():
        check("plant, %s: caught %d times" % (plant, count), count > 0)
    length = lambda t, digit, c: sum(size(v, m) for v, m in form(fields(TRUE, t, digit, 0, [0, 16384, 5], c)["multiply"], t, 0)[0])
    check("at the true sizes the replies to round 3 of the two digits lie 32 bytes apart", all(length(t, 3, c) - length(t, 5, c) == 32 for t in range(2, 129) for c in (False, True)))


def engine(digit=5, carries=False, plant=0):
    @lru_cache(None)
    def f(t, layout, shown, cell=114):
        cts, pairs = costs.EXPECTED[layout][:2]
        opened = SHOWN.get((layout, shown)) or [min(16384, max(0, shown - 16384 * j)) for j in range(pairs)]
        steps = fields(TRUE, t, digit, cts, opened, carries).values()
        return tuple((sum(size(v) for x in step for v in x[2]) + plant, sum(size(v, m) for v, m in form(step, t, 0)[0])
                      + sum(size(v) for r in range(t) for v, _ in form([x for x in step if x[1] == "decode"], t, r)[1]) / t) for step in steps)
    return f


def by_pair(lay):
    at = {p[0]: j for j, p in enumerate(lay.pairs) if p[0] == p[1]}
    out = [0] * len(lay.pairs)
    for c, count in zip(*W.np.unique(lay.opened // 16384, return_counts=True)):
        out[at[int(c)]] = int(count)
    return out


SHOWN = {}


def part4():
    print("Part 4, bytes")
    near = lambda a, b: all(x[0] == y[0] and abs(x[1] - y[1]) <= 1 for x, y in zip(a, b))
    cells = [(t, l, costs.OPENED.get(l, costs.SIGNS * l if isinstance(l, int) else 0)) for t in (2, 3, 7, 17, 25, 67, 100, 128) for l in costs.EXPECTED]
    check("all %d pairs of a size and a layout send the bytes of engine_modules.py, and receive them within one byte" % len(cells), all(near(engine()(*c), EM.engine(*c)) for c in cells))
    check("plant: one more byte in a message", not near(engine(plant=1)(*cells[0]), EM.engine(*cells[0])))
    fixed = costs.add(*engine()(17, 32, 0))[0] - 167 * 233472 - 176 * 2048 * 48
    check("the fixed part has %s bytes at the digit 5, and 32 more at the digit 3" % format(fixed, ","), fixed == 60244352 and costs.add(*engine(3)(17, 32, 0))[0] - costs.add(*engine()(17, 32, 0))[0] == 32)
    ring, costs.engine = costs.engine, engine()
    for t, n, row in ((3, 5, (119, 6.45, 71.6, 65.8, 62.5)), (17, 25, (120, 6.65, 72.2, 66.9, 63.5)), (67, 100, (121, 7.61, 75.0, 70.9, 67.0)), (128, 128, (121, 11.0, 86.5, 72.5, 68.9))):
        r = costs.cell(t, n, "small" if t <= 40 else "large", costs.HASHED)
        got = [r["runs"][32][0], r["one"][0], r["first"][0], r["key"][0], r["old"][0]]
        check("Table 6 at %d of %d: " % (t, n) + ", ".join("%.3g" % (x / 1e6) for x in got), all(float("%.3g" % (x / 1e6)) == y for x, y in zip(got, row)))
    lay = W.Layout(21)
    opened, kept = by_pair(lay), 1 - B.VOID
    SHOWN["here", sum(opened)] = opened
    openings = 8835 + 3 * 2946 + len(lay.copies) + 2 * B.LINES + (2816 + 3315 + 128 + 426 + 320 + 2816 + 256 + 611 + 234 + 2 + 121 * kept) * B.BLOCK
    check("a block in row 3 has 643 ciphertexts, 725 pairs, %s opened slots and %d pairs with a hidden slot" % (format(sum(opened), ","), sum(o < 16384 for o in opened)),
          (lay.count, len(lay.pairs), sum(opened), len(lay.copies)) == (643, 725, 5805993, 33792))
    for carries, printed in ((False, 304.8), (True, 271.5)):
        costs.engine, got = engine(3, carries), []
        for t in (2, 17, 67):
            tries = B.tries("lines")[t]
            sent, came = B.session(t, 643, 725, sum(opened), openings, B.BLOCK, 67)           # the fields hold the 68 bits already
            got.append((sent * (1 - 1.97e-4) ** -t * tries / B.BLOCK + costs.online(1)[0] * tries * kept) / 1e6)
            if t == 17:
                block, steps = (sent, came), costs.engine(17, "here", sum(opened))
        check("blocks %s: later signature %.2f, %.2f, %.2f at 2, 17, 67 signers; at 17 a block sends %.1f and receives %.1f, round 1 sends %.1f and round 3 %.1f"
              % ("by carries" if carries else "with plain products", *got, block[0] / 1e6, block[1] / 1e6, steps[0][0] / 1e6, steps[2][0] / 1e6),
              round(block[0] / 1e6, 1) == printed)
        count = (K.new if carries else K.old)(17, 725, sum(opened))
        check("  round 3 sends the bytes of the count on carries, beside 16,928 for projections", steps[2][0] == count[0] + 16928)
    costs.engine = ring
    every = round(openings + 121 * B.VOID * B.BLOCK)                                       # all openings of a block with no void attempt
    streams = {"weights of a lane": sum(opened) + every, "pad of carries": sum(opened), "pads of openings, at most": every, "pad of Ko": 3 * 532480, "iv of a triangle": 532480,
               "nonce-pad": 2816 * B.BLOCK, "load": 5895 + 768 * B.BLOCK, "share": 1280, "online": 1280 * B.BLOCK, "dealt coefficients": 127 * 5901, "gm": 4 * 36 * 128, "hw": 16384,
               "encrypt": 5901 + 1301, "cv": 5895, "weights of a claim": 4864, "reveal": 1560, "an entry of a matrix": 256}
    print("  values of the streams that are read by rejection:", "; ".join("%s %s" % (a, format(b, ",")) for a, b in streams.items()))
    check("none gives 2^24 values, and the longest is that of a lane", max(streams.values()) == streams["weights of a lane"] < 2**24)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    sys.exit(0 if good else 1)
