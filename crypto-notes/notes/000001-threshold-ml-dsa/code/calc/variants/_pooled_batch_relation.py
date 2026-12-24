"""The oracle, the relation, the witness, trees and the extractor for the toy of the batch proof (specs/glaze-pooled-proof.md, sections 2 to 4, at small sizes)."""
import hashlib
from math import cos, isqrt, pi

import numpy as np
from scipy.stats import norm

from _pooled_batch_field import E, arr, encode, fdot, matmul, p, points, powers, solve, sudan, vandermonde

N, LEN, M, TB, RATE, RANDOM, AGREE = 8, 7, 8, 9, 4, 16, 724
POSITIONS, WORK, LEVELS = 11, 8, ((2, 5, 9, 3), (1, 6, 8, 3))
LIMB, INDEX, GRID, LATENT, STEP, SC, COS, LAST, CUT = 5, 12, 3, 6, 10, 10, 4, 36, 2.0**-18
OFF, DOFF, DSTEP, ENDS, LINKS, COUNTS = (2**9, 2**11, 2**7), 2**15, 40000, (480, 7680), 4, (4, 4, 3, 1, 4, 4)
B, A, LO, D1, D2, D3, D4, U, R1, R2, DATA = range(11)
ROWS, USED, PARTS, WIDE = 1 << M, (1 << LEN) - RANDOM, 1 << (M - LEN), 10 + (1 << (TB - M))
LOOKS = ("shell", "d1", "d2", "d3", "d4", "u", "r1", "r2", "s")
TAGS = (0, 1, 1, 1, 1, 2, 1, 3, 1)
PLACE = np.array([(i // USED << LEN) + i % USED for i in range(4 * USED)])
LIVE = (np.arange(1 << TB) % (1 << LEN) < USED).astype(np.int64)
COSINES = [round(2 ** (COS + 1) * cos(pi * j / N)) for j in range(2 * N)]


class Oracle:
    """One random oracle for all hashes. It logs each call, and a leaf that nobody has asked for can be set."""

    def __init__(s, seed): s.seed, s.out, s.pre, s.ground = repr(seed).encode(), {}, {}, 0
    def raw(s, key): return hashlib.shake_256(s.seed + key[0].encode() + b"".join(len(x).to_bytes(4, "little") + x for x in key[1:]))

    def __call__(s, *key, size=64):
        if key not in s.out:
            s.out[key] = s.raw(key).digest(size)
            s.pre[s.out[key]] = key
        return s.out[key]

    def peek(s, *key, size=64):
        """A call in a search. It is counted and not stored."""
        s.ground += 1
        return s.out.get(key) or s.raw(key).digest(size)

    def program(s, out, *key):
        assert s.out.setdefault(key, out) == out, "asked before"
        s.pre[out] = key

    def stream(s, *key): s(*key); return Draw(s.raw(key))


class Draw:
    def __init__(d, h): d.h, d.buf, d.at = h, b"", 0

    def bytes(d, n):
        if d.at + n > len(d.buf):
            d.buf = d.h.digest(2 * (d.at + n) + 256)
        d.at += n
        return d.buf[d.at - n:d.at]

    def bits(d, n): return int.from_bytes(d.bytes(8), "little") & ((1 << n) - 1)
    def f(d): return next(x for x in iter(lambda: int.from_bytes(d.bytes(4), "little") >> 1, None) if x < p)
    def fs(d, *shape): return np.array([d.f() for _ in range(int(np.prod(shape)))], np.int64).reshape(shape)
    def e(d): return E(d.fs(4))
    def es(d, n): return [d.e() for _ in range(n)]


def limbs(end, up=True):
    count = max(2, -(-(end - 1).bit_length() // LIMB))
    left, top = end - (1 << LIMB * (count - 1)), (1 << LIMB) - 1
    return [1 << LIMB * k for k in range(count - 1)] + [-(-left // top) if up else left // top]


def split(w, x):
    x %= p
    last = min(x // w[-1], (1 << LIMB) - 1)
    left = x - last * w[-1]
    out = [left >> LIMB * k & (1 << LIMB) - 1 for k in range(len(w) - 1)] + [last]
    out[0] += left >> LIMB * (len(w) - 1) << LIMB * (len(w) - 1)
    return out


def whole(half): return np.array(list(half) + [0] + [-x for x in half[:0:-1]], np.int64)
def ring(a, b): t = np.convolve(a, b); return t[:N] - np.append(t[N:], 0)


class Setup:
    """The public part of a pool."""

    def __init__(s, nonces=3, kinds=(0, 1, 0, 1), mean=256, positions=POSITIONS):
        s.nonces, s.kinds, s.mean, s.positions = nonces, tuple(kinds), mean, positions
        s.spread, s.floor, s.top = 4 * mean**2 // 25, -(-3 * (mean << COS) // 100), 54 * (mean << COS) // 10
        s.least, s.sizes = isqrt(81 * (mean << SC) // 100) + 1, isqrt(25 * (mean << SC) // 16)
        s.high = -(-(2 ** (STEP - 1) + s.sizes // 2 + 64) // 2 ** (LIMB - 1))
        s.ranges = [limbs(2 * o) for o in OFF] + [limbs(2**15), limbs(s.top - s.floor + 1, False), limbs(p)] + [limbs(x) for x in ENDS]
        s.starts = [0]
        for part in range(6):
            s.starts.append(s.starts[-1] + COUNTS[part] * len(s.ranges[part]))
        s.lows = [s.starts[6] + nonces]
        for k in kinds:
            s.lows.append(s.lows[-1] + len(s.ranges[6 + k]))
        lo = [int(2**INDEX * norm.sf((a + 0.5) / 2**GRID)) for a in range(LAST + 1)]
        s.lo, s.hi = lo, [2 ** (INDEX - 1) - 1] + lo[:-1]
        s.rows = [(a, lo[a], s.hi[a], 0) for a in range(LAST + 1)] + [(v, 0, 0, t) for t, end in ((1, 2**LIMB), (2, 2**LATENT), (3, s.high)) for v in range(end)]
        s.table = np.tile(s.rows[0], (1 << TB, 1))
        s.table[PLACE[:len(s.rows)]] = s.rows
        s.messages, s.products = (TB + 1) * TB + 4 * (TB + 1) + 15 + 10 * M + 2 + WIDE + 1, 2 * (TB + 1) + 19
        s.pads, s.inputs = s.messages + 4 * s.products + 1 + POSITIONS, nonces * (N + 1) + 3 + len(kinds) + LINKS
        assert s.lows[-1] <= PARTS * USED and len(s.rows) <= len(PLACE)

    def at(s, part, i): return s.starts[part] + i * len(s.ranges[part])
    def value(s, side, w, at): return sum(int(x) * int(side[PLACE[at + k]]) for k, x in enumerate(w)) % p
    def part(s, side, part): return [s.value(side, s.ranges[part], s.at(part, i)) for i in range(COUNTS[part])]
    def block(s, n): return PLACE[n * N] + np.arange(N)
    def dither(s, n): return PLACE[s.nonces * N + n]

    def clauses(s, gamma, kappa):
        """The values that the side column holds for a key, and whether the dealer's test passes."""
        sq = ring(whole(kappa), whole(kappa))
        out = [[kappa[0] - s.least] + [x + OFF[0] for x in kappa[1:]], [sq[i] - (gamma[i] << SC) + OFF[1] for i in range(4)], [x + OFF[2] for x in gamma[1:]],
               [s.spread - 2 * sum(x * x for x in gamma[1:])], [(s.mean << COS) - s.floor + sum(COSINES[(2 * k + 1) * i % (2 * N)] * gamma[i] for i in (1, 2, 3)) for k in range(4)]]
        ends = [2 * o - 1 for o in OFF] + [2**15 - 1, sum(s.ranges[4]) * (2**LIMB - 1)]
        return out, gamma[0] == s.mean and np.abs(whole(kappa)).sum() <= s.sizes and all(0 <= x <= ends[i] for i in range(5) for x in out[i])

    def key(s, rng, wide=25):
        """Gamma, its real root and the rounded root, as the dealer passes them."""
        while True:
            gamma, z = [s.mean] + [int(x) for x in rng.integers(-wide, wide + 1, 3)], np.exp(1j * pi * np.outer(2 * np.arange(N) + 1, np.arange(N)) / N)
            real = (z.conj().T @ np.sqrt((z @ whole(gamma)).real * 2**SC + 0j)).real / N
            if s.clauses(gamma, [round(x) for x in real[:4]])[1]:
                return gamma, real, [round(x) for x in real[:4]]

    def tuples(s, one, two):
        """The nine tuples that each row looks up."""
        zero, most = 0 * two[A], (two[LO] + two[D1] + two[D3] + (two[D2] + two[D4] << LIMB)) % p
        return [np.stack([two[A], two[LO], most, zero], 1)] + [np.stack([c, zero, zero, zero + t], 1) for c, t in zip(list(two[D1:DATA]) + [one[1]], TAGS[1:])]

    def held_inputs(s, one, two):
        """The values that (R8) reads: latents, dithers, Gamma, low inputs and the masks."""
        g = (1 - 2 * two[B]) * two[A] % p
        out = [two[U][s.block(n)] - 2 ** (LATENT - 1) for n in range(s.nonces)]
        out.append([DSTEP * g[x] + one[1][PLACE[s.starts[6] + n]] + (two[R1][x] << LIMB) + (two[U][x] << STEP) - DOFF for n in range(s.nonces) for x in [s.dither(n)]])
        out += [[x - OFF[2] for x in s.part(one[1], 2)], [s.value(one[1], s.ranges[6 + k], s.lows[i]) for i, k in enumerate(s.kinds)], s.part(one[1], 5)]
        return np.concatenate(out).astype(np.int64) % p

    def sums(s, weights, x):
        (al, be, la), k = weights, s.nonces * N
        return [int((sum(int(al[j][n]) * int((be[j] * x[n * N:n * N + N] % p).sum()) for n in range(s.nonces)) + int((la[j] * x[k:-LINKS] % p).sum()) + int(x[j - LINKS])) % p) for j in range(LINKS)]

    def broken(s, one, two, shifts, weights, sums):
        """The clauses that these columns break."""
        out, u, rows = set(), PLACE[:PARTS * USED], set(s.rows)
        w = ((two[B] << INDEX - 1) + two[LO] + two[D1] + (two[D2] << LIMB) - one[0] - shifts) % p
        out |= {"R1"} if (two[B] * (two[B] - 1) % p)[u].any() else set()
        out |= {"R2"} if (w * (w + 2**INDEX) % p)[u].any() else set()
        out |= {name for name, t in zip(LOOKS, s.tuples(one, two)) if any(tuple(r) not in rows for r in t[u].tolist())}
        sign = lambda v: [(int(x) + p // 2) % p - p // 2 for x in v]
        kappa, eps, gamma = (sign(np.array(s.part(one[1], i)) - o) for i, o in enumerate(OFF))
        kappa[0] += OFF[0] + s.least
        big = lambda v: whole(v).astype(object)
        g, v = (1 - 2 * two[B]) * two[A] % p, (two[U] - 2 ** (LATENT - 1) << STEP) + (two[R2] << LIMB) + two[R1] - (s.high << LIMB - 1)
        out |= {"R4"} if any(((ring(big(kappa), g[s.block(n)].astype(object)) - v[s.block(n)]) % p).any() for n in range(s.nonces)) else set()
        out |= {"R5"} if ((ring(big(kappa), big(kappa)) - big([s.mean] + gamma) * 2**SC - big(eps)) % p).any() else set()
        out |= {"R6"} if (2 * sum(x * x for x in gamma) + s.part(one[1], 3)[0] - s.spread) % p else set()
        out |= {"R7"} if any(((s.mean << COS) - s.floor + sum(COSINES[(2 * k + 1) * i % (2 * N)] * gamma[i - 1] for i in (1, 2, 3)) - x) % p for k, x in enumerate(s.part(one[1], 4))) else set()
        return out | ({"R8"} if s.sums(weights, s.held_inputs(one, two)) != list(sums) else set())


def first(s, key, d):
    """The columns of the first tree."""
    one, flat = np.zeros((2, ROWS), np.int64), []
    one[0] = [d.bits(INDEX) for _ in range(ROWS)]
    for part, values in enumerate(s.clauses(key[0], key[2])[0] + [[d.f() for _ in range(LINKS)]]):
        flat += [x for v in values for x in split(s.ranges[part], int(v))]
    flat += [d.bits(LIMB) for _ in range(s.nonces)]
    for k in s.kinds:
        flat += split(s.ranges[6 + k], d.bits(40) % ENDS[k])
    one[1][PLACE[:len(flat)]] = flat
    return one


def second(s, key, one, shifts, d, index=None):
    """The ten columns of data in the second tree, for the shifted indices."""
    two, real, top = np.zeros((WIDE, ROWS), np.int64), np.zeros(ROWS), 2 ** (INDEX - 1)
    index = (one[0] + shifts) % 2**INDEX if index is None else index
    for x in PLACE[:PARTS * USED]:
        tail = max((index[x] % top + (d.bits(40) + 0.5) / 2**40) / 2**INDEX, CUT)
        real[x] = (1 - 2 * (index[x] // top)) * norm.isf(tail)
        a = min(round(abs(real[x]) * 2**GRID), LAST)
        gaps = index[x] % top - s.lo[a], s.hi[a] - index[x] % top
        two[:U, x] = index[x] // top, a, s.lo[a], gaps[0] % 2**LIMB, gaps[0] >> LIMB, gaps[1] % 2**LIMB, gaps[1] >> LIMB
    g = (1 - 2 * two[B]) * two[A]
    for n in range(s.nonces):
        x, y, low = s.block(n), s.dither(n), one[1][PLACE[s.starts[6] + n]]
        u = np.rint(ring(key[1], real[x]) / 2 ** (STEP - GRID)).astype(np.int64)
        rest = ring(whole(key[2]), g[x]) - (u << STEP) + (s.high << LIMB - 1)
        two[U, x], two[R1, x], two[R2, x] = u + 2 ** (LATENT - 1), rest % 2**LIMB, rest >> LIMB
        rest = round((real[y] * DSTEP * 2**GRID - low) / 2**LIMB) - (DSTEP * g[y] - DOFF >> LIMB)
        two[R1, y], two[U, y] = rest % 2**LIMB, rest >> LIMB
    return two % p


def count(s, one, two, looks=LOOKS, tags=True):
    """Fills the counts, and says whether the table holds each tuple."""
    cut = lambda r: r if tags else r[:3]
    where, out, good = {}, np.zeros(1 << TB, np.int64), True
    for i, r in enumerate(s.rows):
        where.setdefault(cut(r), PLACE[i])
    for name, t in zip(LOOKS, s.tuples(one, two)):
        for r in t[PLACE[:PARTS * USED]].tolist() if name in looks else []:
            if cut(tuple(r)) in where:
                out[where[cut(tuple(r))]] += 1
            else:
                good = False
    two[DATA:] = out.reshape(-1, ROWS)
    return good


def short(long): return list(long.reshape(-1, 1 << LEN))
def joined(long, z): return fdot(powers(z, long.size), long.reshape(-1))
def pack(v): return np.asarray(v).astype("<u4").tobytes()


class Tree:
    def __init__(t, o, ctx, leaves, digests=None):
        t.leaves, t.levels = leaves, [digests or [o("leaf", ctx, x, size=48) for x in leaves]]
        while len(t.levels[-1]) > 1:
            d = t.levels[-1]
            t.levels.append([o("node", ctx, d[i] + d[i + 1], size=48) for i in range(0, len(d), 2)])
        t.root = t.levels[-1][0]

    def path(t, places):
        out = []
        for level in t.levels[:-1]:
            out += [level[x ^ 1] for x in places if x ^ 1 not in places]
            places = sorted({x >> 1 for x in places})
        return out


def climb(o, ctx, depth, places, digests, node):
    """The root from leaves at rising places, with node() for each missing sibling."""
    level = dict(zip(places, digests))
    for _ in range(depth if places else 0):
        for x in sorted(level):
            if x ^ 1 not in level:
                level[x ^ 1] = node()
        level = {x >> 1: o("node", ctx, level[x] + level[x + 1], size=48) for x in sorted(level) if x % 2 == 0}
    return level.get(0)


def extract(o, ctx, listed, columns, width, outside):
    """The extractor of one stage. It reads the log only, and gives the long columns or None, and the size of the list."""
    key = o.pre.get(listed)
    if not key or key[:2] != ("listed", ctx) or len(key[3]) != 16:
        return None, 0
    level, n, d = [key[2]], 1 << LEN + RATE, 1 << LEN
    for _ in range(LEN + RATE):
        below = [o.pre.get(x) for x in level]
        level = [y for k in below for y in ((k[2][:48], k[2][48:]) if k and k[:2] == ("node", ctx) and len(k[2]) == 96 else (None, None))]
    word = np.zeros((n, width), np.int64)
    for i, x in enumerate(level):
        k = o.pre.get(x)
        if k and k[:2] == ("leaf", ctx) and len(k[2]) == 4 * width and np.frombuffer(k[2], "<u4").max() < p:
            word[i] = np.frombuffer(k[2], "<u4")
    word, xs, z, found = word[:, :columns], points(LEN, RATE), outside(ctx, key[2]), []
    fit = lambda at: solve(vandermonde(xs[at[:d]], d), word[at[:d]])[0].T
    agree = lambda f: (encode(LEN, RATE, list(f)) == word).all(1)
    f = fit(np.arange(n))
    if agree(f).all():
        found = [f]
    else:
        mix = Draw(o.raw(("the game's coins", listed))).fs(columns, 1)
        for g in sudan(xs, matmul(word, mix)[:, 0], d - 1, AGREE):
            f = fit(np.nonzero(encode(LEN, RATE, [g])[:, 0] == matmul(word, mix)[:, 0])[0])
            found += [f] if agree(f).sum() >= AGREE else []
    meet = [f.reshape(-1, ROWS) for f in found if joined(f, z) == E(np.frombuffer(key[3], "<u4"))]
    return (meet[0] if len(meet) == 1 else None), len(found)
