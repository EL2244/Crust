#!/usr/bin/env python3
"""Why no printed class of constants serves a block on a lasting engine key (proofs/block-sessions-lifts.md, section 6).

Run: python3 block_on_lasting.py
The layout in parts is the one that the fit in floating point of _moulin_lasting_scale.py picks at Q = 2^132 - 10,239, with stacks of 256 places, and conditions read the classes of _moulin_lasting.py. Logarithms are base 2.
"""
import sys
from importlib import import_module
from math import e, erfc, log2, sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "moulin"))
import _moulin_lasting as M
import _moulin_lasting_fit as fit
import _moulin_lasting_scale as S

BL, C = import_module("block"), import_module("costs")
P, Q, VOID, add, good = M.P, M.Q, C.VOID, C.add, True
up = lambda x, m=256: -(-int(x) // m) * m
PLAIN = BL.tries("lines")[17]


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def stacks(att, nonce, twins, dim=2816, digits=768, cover=429, locks=0, parts=1):
    """Slots, slots of pairs, slots of read pairs, opened squares, later openings and slots of pairs with no hidden slot. nonce counts sources outside twins, and twins the plain twins. locks counts lock rows of three rounds."""
    key, wide, short = dim + 130, dim // 256 + 2, locks > 0
    cells, masks, product = (0, 959, -(-key // 9)) if short else (14, 1165, -(-key // 9))
    places = {9: product + -(-key // 3) + (cells + locks) * att, 3: digits // 3 * att, 1: cover * att}
    squares = up(nonce + (764 + masks) * att)
    empty = sum((up(v) - v) * (3 + w) for w, v in places.items()) + (256 * wide - dim - 385 + 6 * (cells > 0)) * att + squares - nonce - (764 + masks) * att
    slots = sum(up(v) * (3 + w) for w, v in places.items()) + 256 * (3 + wide) * att + dim * parts + 2 * up(twins) + 2 * up(dim * att) + squares + up(max(0, key + 3 * short * att - empty))
    read = squares + up(twins) + 2 * up(dim * att) + dim * att + 27 * up(product)
    pairs = read - 27 * up(product) + sum(up(v) * 3 * w for w, v in places.items()) + 256 * 3 * wide * att
    each = 765 + 128 + 320 + 2 * dim + 256 + 611 + 2 + (28 + 2 * locks + (1 + 7 * locks) * (1 - VOID) if short else 39 + cover - 3 + 234 + 121 * (1 - VOID))
    starts = [0] + [nonce + a * (764 + masks) for a in range(1, att)]                   # runs of sources; the first joins those of the nonces
    full = dim * att + sum(max(0, (nonce + a * (764 + masks) + 764) // 256 * 256 - up(x)) for a, x in enumerate(starts))
    return slots, pairs, read, nonce + (dim + 764) * att, 3 * key + 3 * (product - 1) + dim * parts + 2 * twins + each * att, full


def proved(k, t):
    """Bits and honest failures of the class of the theorem, on the layout of the standard key."""
    c = M.klass(k, t)
    return c and dict(bits=132 - c["cut"], zbits=c["zbits"], fail=fit.fails(c, t, k))


def batch(t, counts, load, parts=1, w=132, row=None):
    x = S.session(P, t, *counts, parts=parts, w=w, row=row)
    return x and (*add(x[:2], load, C.mac_check(t, C.HASHED)), x[2])


def lines(t, att, dim, digits, cover, w=132, sizes=(1, 16, 32, 64, 128, 256)):
    """One session on lines, at the best count of parts."""
    load = C.summed(2 * (dim + 130) + 3 + digits * att * (1 - VOID))
    counts = lambda k: stacks(att, BL.POINTS + 2 * BL.LINES, BL.LINES, dim, digits, cover, parts=max(k, -(-att // 32)))      # a set of copies serves 32 attempts at most, for the norm
    runs = {k: batch(t, counts(k), load, k, w) for k in sizes}
    k = min((k for k in runs if runs[k]), key=lambda k: runs[k][0], default=None)
    return k and (runs[k], k, counts(k))


def conditions(r, k, samples, read):
    """Two conditions of the proof on printed constants, for k parts. The lane leaves out beta_n and the last term, so it is a lower bound. The margin is read against the root of the mean of W."""
    F, s = sqrt((r["top"] - 1) * r["bz"]) / 5 + sqrt(r["br"]), fit.width(r["nz"])
    return (r["bL"] + r["t"] * sqrt(128 * k) * F * F) / (Q / 2), r["mu"] / (sqrt(512 * 256 * read) * s * s)


print("1. Controls")
fresh = lambda k: stacks(k, 21 * 2816 * k, 2816 * k)
opened = fresh(32)[3], stacks(238, BL.POINTS + 2 * BL.LINES, BL.LINES)[3]
check("the count of opened squares is the printed one: %d for a batch of 32 and %d for a block" % opened, opened == (2006912, 5805993))
same = [(fresh(k)[0] // 256, fresh(k)[1] // 256, fresh(k)[2] // 256, round(fresh(k)[4] + 121 * k * VOID), (fresh(k)[1] - fresh(k)[5]) // 256) == (M.counts(k)["samples"], M.counts(k)["pairs"], len(M.counts(k)["read"]), M.counts(k)["openings"], M.counts(k)["hidden"]) for k in (4, 8)]
check("the count of stacks returns samples, pairs, read pairs, openings and pairs with a hidden slot of the two batches of the theorem", all(same))
ratio = [batch(t, fresh(k), (0, 0))[0] / batch(t, fresh(k), (0, 0), row=proved(k, t))[0] for k in (4, 8) for t in (10, 17, 32)]
check("the fit meets the six classes for batches, in bytes sent at 10, 17 and 32 signers, within 1%%: %s" % ", ".join("%.3f" % x for x in ratio), all(abs(x - 1) < 0.01 for x in ratio))
check("control: at 130 bits it does not", abs(batch(17, fresh(8), (0, 0), w=130)[0] / batch(17, fresh(8), (0, 0), row=proved(8, 17))[0] - 1) > 0.05)
check("control: a block in one part fits no cut from 1 to 131 at this modulus, and fits one at 136 bits", lines(17, 238, 2816, 768, 429, sizes=(1,)) is None and lines(17, 238, 2816, 768, 429, 136, (1,)))
x, k, counts = lines(17, 238, 2816, 768, 429, 132, (16, 32, 64, 128, 256))
print("   one block at 17 of 25: the fit takes %d parts, and %.1f%% of honest sessions fail" % (k, 100 * x[2]["fail"]))
check("control: each class meets both conditions on its own layout", all(a < 1 and b > 14 for key, r in M.CLASSES.items() if key[0] for a, b in [conditions(r, 1, 0, len(M.counts(key[0])["read"]))]))

print("2. The printed classes at the length of a block")
samples, pairs, read = (v // 256 for v in counts[:3])
print("   samples %d, pairs %d, read pairs %d, opened squares %d, later openings %d" % (samples, pairs, read, counts[3], counts[4]))
squares = -(-(BL.POINTS + 2 * BL.LINES + (764 + 1165) * 238) // 256) + 11 * 238
true = sqrt(2 * read / (squares + (read - squares) / 2))      # half of the digits are 0, and a product of two samples has half the mean square of a square
worst = []
for key, r in M.CLASSES.items():
    least = -(-samples // r["samples"])
    lane, margin = conditions(r, least, samples, read)
    worst.append((lane, margin))
    print("   class %s: %d parts at least; a lane over Q/2 at least %.2f; the margin is %.1f roots of W, and for normal terms Margin has about 2^%.0f" % (key, least, lane, margin, min(0, log2(135 * erfc(margin * true / sqrt(2))))))
check("each class fails the lane (least %.2f) and the margin (at most %.1f roots of W, where 2^-138 asks 14.24)" % (min(a for a, _ in worst), max(b for _, b in worst)), all(a > 1 and b < 14.24 for a, b in worst))
check("one set of copies for 238 test rows gives the norm %.1f, above 5.2, and a set for 27 rows %.3f" % (sqrt(238), sqrt(27)), sqrt(238) > 5.2 > sqrt(27))
check("the numbers 1 to 64 for the projections meet the stream (64, 0) of the signs", {(j, 0) for j in range(1, 65)} & {(64 + a, 0) for a in range(18)} == {(64, 0)})

print("3. Counts that move, at 64 parts and chains of the printed lengths")
n, listed = 256 * samples, 256 * k + M.CLAIMS + M.ROWS
chains = [(n, 16), (256 * k, 20), (256 * pairs, 41), (M.CLAIMS, 44), (M.ROWS, 44)]
own = lambda c: 1.01 * sum(v * ((m + 1) * 2**-104.04 + m * 2**-104.62) for v, m in c)
small = [(256 * 2576, 16), (256, 20), (256 * 2849, 41), (M.CLAIMS, 44), (M.ROWS, 44)]
iota, draws = own(chains), sum(v for v, _ in chains)
mark = lambda values: log2(values * 20 * 17 * 16) - 64.719      # the chance for a value and column as lasting_samples_rows.py gives it
each = lambda att, fail: log2(PLAIN / att / (1 - fail))         # sessions for a signature, with those that fail
for text, v, bound in (("control, samplers of a batch of eight", log2(own(small)), -76), ("samplers of a block, and with 2^-76 for hints", log2(iota + 2**-76), -73.6),
                       ("normals in a centre (24 for a batch)", log2(draws), 26), ("finite draws of a run", log2(17 * (7 * n + 2 * (draws - n))) - 400, -350),
                       ("keys and seeds of a run against 2^180 queries", log2(4 * (samples + pairs + listed + 4) + 100) + 180 - 512, -313),
                       ("numbers of pairs in the streams of e3", log2(pairs), 16),
                       ("iota_X in all", log2(2**15 * 2**-24.3 + 2**64 * (listed * 621 + 4 * 31 * 21) * 2**-99.7 + 2**-57), log2(0.002)),
                       ("iota_X at 143 parts", log2(2**15 * 2**-24.3 + 2**64 * ((256 * 143 + 391) * 621 + 4 * 31 * 21) * 2**-99.7 + 2**-57), log2(0.002)),
                       ("a false mark in a session of 17", mark(listed + 4), -38.2), ("the same for each signature", mark(listed + 4) + each(238, x[2]["fail"]), -45.2),
                       ("control, in batches of eight", mark(651) + each(8, proved(8, 17)["fail"]), -45.1),
                       ("losses of a run if Gram and Tail take 2^-138 in each part", log2((2 * k + 2) * 2**-138 + 2 * 2**-136.66 + float(P) ** -3 + 2 / Q), -129.5)):
    check("%s: %.2f (bound %.2f)" % (text, v, bound), v < bound)
sigma2 = (2**60 + 2**65 + 2 + 3 * 2**22) / float(P) ** 3
check("the term for one key at the caps, with no query, stays under 2^-65.2", 2**-79.8 + 1.11 * (2 ** (64 - 130.2) + 1.0013 * (sigma2 + 2**-127.9 + 2**-229)) < 2**-65.2)
check("the samplers alone pass 2^-76: %.2f; eta at 2^64 runs %.4f; 24 bits of normals are passed" % (log2(iota), e ** (2 ** (64 - 73.6))), log2(iota) > -76 and log2(draws) > 24)
print("ok" if good else "FAIL")
sys.exit(0 if good else 1)
