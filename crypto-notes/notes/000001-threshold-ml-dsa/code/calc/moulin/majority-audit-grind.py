"""Seeds ground against salts that are known ahead: the audit of the rounding in majority Moulin fails on true messages (specs/moulin-majority.md, sections 7.2, 9 and 15; specs/moulin-packed.md).

Run, from code/calc/moulin: python3 majority-audit-grind.py   (about five minutes on four cores; needs numpy)

Real: P, q, the lifts, Round on 2,816 values, the dithers (Gauss on 16 bytes, the chains of section 7.2), batches of 32 attempts at 17 of 25 and, packed, at 86 of 128,
the draw of audited pairs and 40 rows from rid and the second salt, the exact test on a row, the hashes of seeds, and the replay of the rounding messages.
Ideal: the deal and the pads give each rounder uniform additive shares of both masks, and the sums on the rows open truly. SHAKE256 stands for each hash, one stream for each part.
The coordinator's source repeats. The cheaters read the salts of an earlier batch, and each tries seeds until its residues lean to one side on the first row. No deadline bounds their time.
A cheater can do this only on values whose share it holds when it binds its seeds. Under the sealed layer the hashes of seeds go in round 2, beside the deal, which a cheater that sends last has read.
Without the layer they go in round 1, and only shares that follow from its own run keys serve: all shares of one cheater in an unpacked batch, and in a packed one those that get no correction.
Two cheaters may also pick the run key between them, whose hash goes in round 2, since the replay only compares its two ends. Part 1 counts this road for unpacked batches, and part 2 does not play it.
"""
import hashlib
import itertools
import math
import multiprocessing
from decimal import Decimal, getcontext

import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
PARTS = ((1280, 196608, 20, 715 * 2**44), (1536, 49152, 19, 925 * 2**41))  # values, lift and the dither of the parameter set small
K, ROWS = 32, 40
failed = []


def want(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}", flush=True)
    if not good:
        failed.append(name)


def xof(n, *parts): return hashlib.shake_256(b"".join(len(p).to_bytes(4, "little") + p for p in parts)).digest(n)
def num(i): return int(i).to_bytes(2, "little")


getcontext().prec = 90
RHO = [(-Decimal(k * k) / (2 * Decimal("174.24"))).exp() for k in range(1, 156)]
MASS = [int(2**128 * r / (1 + 2 * sum(RHO))) for r in RHO]
TAIL = [sum(MASS[k:]) for k in range(155)]
HIGH = np.array([t >> 64 for t in reversed(TAIL)], np.uint64)  # rising
CHAIN = [1, 6]
while len(CHAIN) < 20:
    CHAIN.append(7 * CHAIN[-1] - CHAIN[-2])


def chain(part, f):
    """n_0 and the last weight of a rounder's dither."""
    _, _, n, last = PARTS[part]
    squares = -(-(sum(a * a for a in CHAIN[:n]) + last * last) // (f + 1))
    n0 = max(n for n in range(21) if sum(a * a for a in CHAIN[:n]) <= squares)
    rest = squares - sum(a * a for a in CHAIN[:n0])
    step = 2 ** (-(-rest.bit_length() // 2) - 10)
    return n0, -(-(math.isqrt(rest - 1) + 1) // step) * step


def gauss(data):
    """Gauss on each string of 16 bytes. The high words decide, and a tie is read in full."""
    low, high = np.frombuffer(data, "<u8").reshape(-1, 2).T
    half = high >> np.uint64(1)
    count = 155 - np.searchsorted(HIGH, half, "right")
    for n in np.flatnonzero(np.searchsorted(HIGH, half, "left") != 155 - count):
        count[n] = sum(t > int.from_bytes(data[16 * n : 16 * n + 16], "little") // 2 for t in TAIL)
    return np.where(low & np.uint64(1), -count, count).astype(np.int64)


LIFT = np.concatenate([np.full(n, lift, np.int64) for n, lift, _, _ in PARTS])
ALL = np.ones(2816, bool)
def times_q(a): return ((((a << 13) % P << 10) - (a << 13) % P + a) % P)  # q = 2^23 - 2^13 + 1
def residue(x, e, pick=ALL): return (-times_q(LIFT[pick] * x % P) - e % P + P // 2) % P - P // 2
def rounded(x, e): return (e % q + residue(x, e)) % q


class Batch:
    """Shares of both masks and seeds for all rounding pairs at each rounder. packed holds m and kappa."""

    def __init__(b, rng, T, tries, packed=None):
        b.T, b.f, b.tries, b.packed, b.audited = T, (T - 1) // 2, tries, packed, max(4, K // 4) if packed else K
        b.D, b.pairs, b.rid = range(1, 2 * b.f + 2), K + b.audited, rng.bytes(64)
        b.weights = [np.array(CHAIN[:n0] + [last], np.int64) for n0, last in (chain(p, b.f) for p in (0, 1))]
        b.x, b.y = ({i: rng.integers(0, m, (b.pairs, 2816)) for i in b.D} for m in (P, q))
        b.seeds, b.coins = {i: [rng.bytes(64) for _ in range(b.pairs)] for i in b.D}, {i: rng.bytes(64) for i in b.D}

    def dither(b, seed, salt, i, c, pick=ALL):
        out = []
        for p, (w, part) in enumerate(zip(b.weights, (pick[:1280], pick[1280:]))):
            data = np.frombuffer(xof(16 * len(part) * len(w), b"dither", seed, b.rid, salt, num(i), num(c), num(p)), np.uint8).reshape(len(part), -1)
            out.append(gauss(data[part].tobytes()).reshape(-1, len(w)) @ w)
        return np.concatenate(out)

    def draw(b, salt):
        """The audited pairs and the rows."""
        data, left, struck = iter(xof(4096, b"audit", b.rid, salt)), list(range(b.pairs)), []
        while len(struck) < b.audited:
            v = next(data) & (1 << len(left).bit_length()) - 1
            if v < len(left):
                struck.append(left.pop(v))
        bits = np.unpackbits(np.frombuffer(xof(ROWS * 352 * b.audited, b"rows", b.rid, salt), np.uint8), bitorder="little")
        return sorted(struck), bits.reshape(ROWS, b.audited, 2816).astype(np.int64)

    def held(b, i, c):
        """The values of pair c whose share party i holds. In a packed batch it reads those that get no correction (appendix on bytes, sections 7.1 and 7.2, with T signers)."""
        if not b.packed:
            return ALL
        (m, kappa), g = b.packed, np.arange(2816)
        width = -(-256 // kappa)
        dealing = kappa * ((width * (11 * c + g // 256) + g % 256 % width) // (m - b.f)) + g % 256 // width
        return (i - 1 - dealing) % b.T >= b.T - b.f - 1

    def message(b, i, c, seed, salt): return (rounded(b.x[i][c], b.dither(seed, salt, i, c)) - b.y[i][c]) % q

    def grind(b, i, guess):
        """Cheater i reads rid, the guessed salts and the shares that it holds, and gives its seeds."""
        pairs, rows = b.draw(guess[1])
        seeds = list(b.seeds[i])
        for row, c in zip(rows[0], pairs):
            pick = (row == 1) & b.held(i, c)
            x = b.x[i][c][pick]
            score = lambda s: int(residue(x, b.dither(s, guess[0], i, c, pick), pick).sum())
            seeds[c] = max((xof(64, b.coins[i], num(c), num(n)) for n in range(b.tries)), key=score)
        return seeds

    def bound(b): return math.isqrt(8027 * 2816 * b.audited * len(b.D) // 500)

    def run(b, seeds, salts, lie=None):
        """Rounds 3 and 4 on the audited pairs, the audit, and the replay if it fails. It gives the largest row in units of P, the verdict and the parties that are named."""
        seeds = {**b.seeds, **seeds}
        hashes = {i: [xof(192, b"seed", s) for s in seeds[i]] for i in b.D}
        pairs, rows = b.draw(salts[1])
        sent = {i: np.array([b.message(i, c, seeds[i][c], salts[0]) for c in pairs]) for i in b.D}
        if lie:
            sent[lie][0] = (sent[lie][0] + 100) % q
        assert all(xof(192, b"seed", seeds[i][c]) == hashes[i][c] for i in b.D for c in pairs)
        e = [np.array([b.dither(seeds[i][c], salts[0], i, c) for c in pairs]) for i in b.D]
        high, low = sum(x >> 32 for x in e), sum(x & 0xFFFFFFFF for x in e)
        total, xhat, yhat = sum(sent.values()) % q, LIFT * (sum(b.x[i][pairs] for i in b.D) % P) % P, sum(b.y[i][pairs] for i in b.D) % q
        dot = lambda v, a: int((v * a).sum())
        values = [(P * (dot(v, total) + dot(v, yhat) % q) - q * (dot(v, xhat) % P) - (dot(v, high) << 32) - dot(v, low) + P * q // 2) % (P * q) - P * q // 2 for v in rows]
        passes = all(500 * x * x <= 8027 * 2816 * b.audited * len(b.D) * P * P for x in values)
        named = [] if passes else [i for i in b.D if any((b.message(i, c, seeds[i][c], salts[0]) != m).any() for c, m in zip(pairs, sent[i]))]
        return max(abs(x) for x in values) // P, passes, named


def knowing(f):
    """The most cheaters, over all places, that each honest dealer counts among the f + 1 parties that follow it (Algorithm 1, step 1)."""
    n = 2 * f + 1
    return max(sum(all(1 <= (i - k) % n <= f + 1 for k in range(n) if k not in bad) for i in bad) for bad in itertools.combinations(range(n), f))


def reach(a, b, f):
    """The rounders whose additive share reads the run key of a and b: both ends, by pad and point, and those that do not follow a dealer whose polynomial this key fixes."""
    n = 2 * f + 1
    follows = lambda i, k: 1 <= (i - k) % n <= f + 1
    return {a, b} | {i for k, j in ((a, b), (b, a)) if follows(j, k) for i in range(n) if not follows(i, k)}


def tries(z):
    """The count of normal draws whose largest has mean z, rounded up to a power of two."""
    return f"2^{math.ceil(math.log2(0.56 / (math.erfc(z / math.sqrt(2)) / 2)))}" if z < 18.6 else "over 2^250"


def one(i): return GRIND[0].grind(i, GRIND[1])


def play(keep_rid, rng, *form):
    """An earlier batch shows its salts. The first f rounders grind on them."""
    global GRIND
    hedge, source = rng.bytes(64), rng.bytes(64)
    salts = lambda rid: [xof(64, b"salt", hedge, source, rid if keep_rid else b"", num(n)) for n in (1, 2)]
    seen, b = salts(rng.bytes(64)), Batch(rng, *form)
    GRIND = b, seen
    with multiprocessing.get_context("fork").Pool(4) as pool:
        return b, dict(enumerate(pool.map(one, range(1, b.f + 1), 1), 1)), salts(b.rid)


if __name__ == "__main__":
    print("0. Parts")
    rng = np.random.default_rng(1)
    want("the table of Gauss has the ends of the appendix on bytes", (TAIL[0], TAIL[-1]) == (164999023481687556270983098898619259518, 11774187))
    printed = {1: (20, 854 << 43, 19, 573 << 41), 2: (20, 539 << 43, 19, 780 << 40), 3: (20, 533 << 42, 19, 1012 << 39), 8: (19, 530 << 43, 18, 673 << 40), 33: (19, 1020 << 41, 18, 655 << 39), 63: (19, 677 << 41, 18, 885 << 38)}
    want("the chains are those that it prints for six values of f", all(chain(0, f) + chain(1, f) == v for f, v in printed.items()))
    b = Batch(rng, 3, 0)
    x, e = b.x[1][0], b.dither(b.seeds[1][0], b"salt", 1, 0)
    want("Round equals step 2 of Lift on integers", all((2 * (q * (int(l) * int(a) % P) + int(d)) + P) // (2 * P) % q == int(r) for l, a, d, r in zip(LIFT, x, e, rounded(x, e))))
    print("1. Tries for each seed or key, at K = 32 and at K = 4, by the normal tail (within a bit up to 2^90, and a few bits low above)")
    want("in round 1 of an unpacked batch one cheater holds its share at most, for each f from 1 to 8", all(knowing(f) == 1 for f in range(1, 9)))
    want("among cheaters in a row, the key of two neighbours reaches no later cheater, for each f from 2 to 63", all(max(reach(b - 1, b, f) & set(range(f))) == b for f in range(2, 64) for b in range(1, f)))
    for t, n in ((3, 5), (5, 8), (7, 10), (17, 25), (67, 100), (86, 128)):
        f = (t - 1) // 2
        need = math.sqrt(16.054 * 24 * (2 * f + 1))  # the bound over the deviation of one rounder's residues on a row
        seeds = lambda g, most: f"{tries(need / g / math.sqrt(most))} and {tries(need / g / 2)}"
        print(f"  {t} of {n}, unpacked: seeds under the layer {seeds(f, 32)}; seeds without it {seeds(1, 32)}; run keys {tries(need / (f - 2 + math.sqrt(2))) if f > 1 else 'none'}")
        if f >= 3:
            print(f"  {t} of {n}, packed: seeds under the layer {seeds(f, 8)}; seeds without it {seeds(f * math.sqrt((f + 1) / t), 8)}")
    b, ground, salts = play(False, rng, 17, 32)
    print(f"2. Unpacked at 17 of 25, with {b.tries} tries for each seed; the bound on a row is {b.bound()}")
    row, passes, named = b.run(ground, salts)
    want(f"without rid in a salt, under the layer, eight cheaters grind: largest row {row}, the audit stops the batch, and the replay names nobody", not passes and not named)
    row, passes, named = b.run({1: ground[1]}, salts)
    want(f"the same without the layer, where one cheater grinds: largest row {row}, the audit passes", passes)
    row, passes, named = b.run({}, salts)
    want(f"control, nobody grinds: largest row {row}, the audit passes", passes)
    row, passes, named = b.run({}, salts, lie=3)
    want(f"control, party 3 shifts one audited pair: largest row {row}, the audit stops the batch, and the replay names {named}", not passes and named == [3])
    b, ground, salts = play(True, rng, 17, 32)
    row, passes, named = b.run(ground, salts)
    want(f"control, rid in each salt, eight cheaters grind on the salts that they saw: largest row {row}, the audit passes", passes)
    b, ground, salts = play(False, rng, 86, 128, (127, 22))
    print(f"3. Packed at 86 of 128 without the layer, with {b.tries} tries for each seed; the bound on a row is {b.bound()}")
    print(f"  a cheater holds {np.mean([b.held(i, c).mean() for i in ground for c in range(b.pairs)]):.2f} of its shares in round 1")
    row, passes, named = b.run(ground, salts)
    want(f"without rid in a salt, 42 cheaters grind: largest row {row}, the audit stops the batch, and the replay names nobody", not passes and not named)
    b, ground, salts = play(True, rng, 86, 128, (127, 22))
    row, passes, named = b.run(ground, salts)
    want(f"control, rid in each salt: largest row {row}, the audit passes", passes)
    if failed:
        raise SystemExit("a check failed")
