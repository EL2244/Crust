"""Figures and a model of the coin for blocks under copies (proofs/block-sessions-lifts.md, the section on copies).

Run: python3 block_lift_copies.py
Part 1 sums the losses of the engine and the terms with all advantages zero. Its controls return the figures of proofs/resets-moulin-unaided.md.
Part 2 evaluates the map of the rejection theorem on lines when a session holds several live lists.
Part 3 plays toss 1 under copies on pieces of 64 bits, and compares three rules for the write of the public signs. 
Part 4 evaluates the terms of proofs/resets-lift-moulin-unaided.md at the calls that blocks make. Logarithms are to base 2.
"""
import hashlib
import importlib.util
import pathlib
import random
from math import comb, exp, log, log1p, log2

P = 240 * 8380417 * 2**13 + 1
RUN, QC, QS, QH = 2.0**64, 2.0**22 + 1, 2.0**60, 2.0**180
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print("pass" if ok else "FAIL", text)


def snd(lists): return 1 / (comb(128, 32) * 2.0**32) + lists * 2**-136.66 + 3 * 2**-135.99 + P**-3.0
def lose(lists, tails, fresh=129): return snd(lists) + 2.0**-1017 + 2**tails + fresh * QH * 2.0**-512 / RUN


def lines(row, blocks, uses=QS):
    """Factor and added term of the general bound, for a number of blocks."""
    a, k0, k1, k2 = row
    return exp((blocks * log1p(k0) + uses * log1p(k1)) / a), blocks * k2


SMALL, LARGE = (1680, 197 / 2**54, 395 / 2**65, 59 / 2**188), (1424, 305 / 2**54, 459 / 2**65, 119 / 2**187)


def one_key(per_run, seeds, iota, floor, coin):
    s2 = (QS + 2 * RUN + 128 * QC) * P**-3.0
    return log2(RUN * 2**per_run + 2**seeds + exp(RUN * 2**iota) * (s2 + coin + floor))


print("Part 1")
check("control, batches on the ring: a run loses under 2^-130.71 (%.3f)" % log2(lose(3, -161.8)), lose(3, -161.8) < 2**-130.71)
check("rows 0 and 1: the same sum, since lists and tails stay", lose(3, -161.8) < 2**-130.7)
check("row 3: under 2^-130.36 (%.3f)" % log2(lose(21, -151.9)), lose(21, -151.9) < 2**-130.36)
check("planted: row 3 misses the figure of the ring", not lose(21, -151.9) < 2**-130.7)
x = one_key(-130.7, -271, -75.78, 2**-138.9, 0)
check("control, one key at the caps: 2^-65.6 (%.3f)" % x, -65.7 < x < -65.6)
coin = 128 * QH * 2.0**-512
check("the abort at the coin: 2^%.1f" % log2(coin), coin <= 2**-325)
for name, a, bound in (("rows 0 and 1", (-130.7, -271, -73.8), -65.6), ("row 3", (-130.3, -269, -73.7), -65.4)):
    x = max(one_key(*a, f, coin) for f in (2**-129.9, 2**-127.9))
    check("%s, one key at the caps: under 2^%.1f (%.3f)" % (name, bound, x), x < bound)

print("Part 2")
for row, name, c, e in ((SMALL, "first two sets", 1.040, -130), (LARGE, "third set", 1.071, -128)):
    f, t = lines(row, 2.0**52)
    check("control, %s at 2^52 blocks: %.4f and 2^%.2f, printed %.3f and 2^%d" % (name, f, log2(t), c, e), f <= c and log2(t) <= e)
check("planted: the printed 1.040 does not hold at 17 lists in each of 2^52 sessions", lines(SMALL, 17 * 2.0**52)[0] > 1.040)
SECOND, FOURTH = (672, 45 / 2**55, 275 / 2**67, 29 / 2**192), (480, 217 / 2**57, 185 / 2**67, 57 / 2**192)
for row, m, c, e, at in ((SMALL, 1, 1.040, -130, -127.5), (SECOND, 17, 1.16, -131, -127.4), (LARGE, 1, 1.071, -128, -126.9), (FOURTH, 128, 6.13, -127.1, -124.8)):
    f, t = lines(row, m * 2.0**52)
    y = log2(f * 2.0 ** (-128 * (1 - 1 / row[0])) + t)
    check("order %d, %d lists in each of 2^52 sessions: %.3f and 2^%.2f; 2^-128 becomes 2^%.2f" % (row[0], m, f, log2(t), y), f < c and log2(t) < e and y < at)
check("2^52 instances send 2^79 bytes in round 1 (153.3 MB each)", 52 + log2(153.3e6) > 79)

print("Part 3")
M = 2**64


class Toss:
    """One session. Honest signers 0 to m - 1 hold pieces, and a list is named by the piece of the cheater."""

    def __init__(t, m, k, rule, rng):
        t.m, t.k, t.rule, t.rng = m, k, rule, rng
        t.piece, t.shown, t.live, t.table, t.coins, t.salt = [rng.randrange(M) for _ in range(m)], set(), {}, {}, set(), rng.randbytes(16)

    def G(t, total):
        if total not in t.table:
            t.table[total] = hashlib.sha256(t.salt + total.to_bytes(8, "little")).digest()[0] % 2**t.k
        return t.table[total]

    def write(t, lists):
        for total in {(sum(t.piece) + x) % M for x in lists}:
            assert total not in t.table
            t.table[total] = t.rng.randrange(2**t.k)
            t.coins.add(total)

    def take(t, h, x):
        """A process of h takes the list x and opens."""
        if h not in t.shown:
            t.shown.add(h)
            t.live[h] = x
            if t.rule == "least signer" and h == 0: t.write([x])
            if len(t.shown) == t.m and t.rule == "last opener": t.write([x])
            if len(t.shown) == t.m and t.rule == "live lists": t.write(t.live.values())
        return t.piece[h]


def many(t):
    """A list for each signer. The adversary keeps the signer whose list gives the signs 0, and resumes copies of the others on this list."""
    xs = [t.rng.randrange(M) for _ in range(t.m)]
    s = sum(t.take(h, xs[h]) for h in range(t.m))
    g = min(range(t.m), key=lambda h: t.G((s + xs[h]) % M))
    for h in range(t.m): t.take(h, xs[g])
    return (s + xs[g]) % M


def early(t):
    """The least signer opens on a side list, and a copy of it then takes the list of the others."""
    t.take(0, t.rng.randrange(M))
    x = t.rng.randrange(M)
    return (sum(t.take(h, x) for h in range(t.m)) + x) % M


N = 20000
for m, k in ((2, 2), (3, 3), (9, 4)):
    rng = random.Random(m)
    res = {}
    for rule in ("none", "live lists", "least signer", "last opener"):
        hit = miss = coins = 0
        for _ in range(N):
            t = Toss(m, k, rule, rng)
            total = many(t)
            hit += t.G(total) == 0
            miss += total not in t.coins
            coins += len(t.coins)
        res[rule] = hit / N, miss / N, coins / N
    want = 1 - (1 - 2.0**-k) ** m
    check("%d signers, %d signs named ahead: real %.3f, with writes %.3f, formula %.3f, one list %.3f" % (m, k, res["none"][0], res["live lists"][0], want, 2.0**-k),
          all(abs(res[r][0] - want) < 0.015 for r in ("none", "live lists")))
    check("   live lists: the total that passes has a coin in all plays, at %.0f coins a session" % res["live lists"][2], res["live lists"][1:] == (0, m))
    check("   controls: it has none in %.2f (least signer) and %.2f (last opener) of the plays" % (res["least signer"][1], res["last opener"][1]),
          min(res["least signer"][1], res["last opener"][1]) > 0.2)
rng = random.Random(0)
out = {r: sum(early(t) not in t.coins for t in (Toss(3, 3, r, rng) for _ in range(1000))) for r in ("live lists", "least signer")}
check("an early opening by the least signer: no coin in %d (live lists) and %d (least signer) of 1000 plays" % (out["live lists"], out["least signer"]), out == {"live lists": 0, "least signer": 1000})

print("Part 4")
spec = importlib.util.spec_from_file_location("lift", pathlib.Path(__file__).parent.parent / "security" / "resets-lift-moulin-unaided.py")
lift = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lift)
calls = log2(46592 * 128 * 4 + 2**21)
check("row 3: a step that expands each vector at each use makes under 2^25 calls (2^%.1f)" % calls, calls < 25)
printed = {(17, 30): -77.0, (17, 54): -53.0, (32, 30): -62.0, (32, 54): -38.0, (48, 30): -46.0, (72, 30): -22.0}
at = lambda n: {k: round(lift.terms(128, k[1], n=n, run=64, steps=72, ct=25.9, nk=k[0])["query"], 1) for k in printed}
check("control: all terms in queries at n = 2^90, as printed", at(90) == printed)
check("the same at n = 2^97", at(97) == printed)
check("planted: n = 2^165 moves them", at(165) != printed)
t0, t1 = (lift.terms(128, 54, n=n, run=64, steps=72, ct=25.9, nk=17) for n in (90, 97))
big = max(t1["e64"], 2 * t1["x64"], 2 * t1["xpad"], 2 * t1["xtoss"])
check("epsilon_32 rises by 7 bits (%.1f to %.1f), and the terms on 64 bytes stay under 2^-180 (%.1f)" % (t0["e32"], t1["e32"], big), abs(t1["e32"] - t0["e32"] - 7) < 0.1 and big < -180)
for name, per_run, iota, bound in (("control, batches", -130.6, -75.3, -65.3), ("rows 0 and 1", -130.6, -73.3, -65.3), ("row 3", -130.3, -73.2, -65.1)):
    x = log2(2**-271 + exp(RUN * 2**iota) * (RUN * 2**per_run + (QS + 3 * RUN) * P**-3.0 + 2**-127.9))
    check("falls, %s, one key at the caps: under 2^%.1f (%.3f)" % (name, bound, x), x < bound)
print("all pass" if not bad else "%d FAIL" % bad)
raise SystemExit(bad > 0)
