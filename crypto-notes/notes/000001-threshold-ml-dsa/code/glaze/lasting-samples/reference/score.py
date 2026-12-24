#!/usr/bin/env python3
"""Section 7 of specs/glaze-lasting-samples.md: leaves, witness, trials, and both ends of the proof of a score.

Run: python3 score.py FILE   for relation.txt of ../vectors. It takes the inputs of both blocks as given, forms the other lines and exits 0 if all agree.
"""
import importlib.util
import os
import re
import sys
from functools import lru_cache, reduce

TOP = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..")
sys.path += [os.path.join(TOP, x) for x in ("code/glaze/lasting/reference", "code/glaze/joined/reference", "specs/reference")]
import draws
import glaze_joined as J
from arrays import *
from coins import hat

spec = importlib.util.spec_from_file_location("one_sample", os.path.join(TOP, "code/glaze/lasting-samples/reference/check.py"))
X = importlib.util.module_from_spec(spec)
spec.loader.exec_module(X)
S, SIGMA, BOUND, ROWS = hashed("glaze-samples"), 3427648, 838744748261826, 59
plain = lambda n: [4**i for i in range(n)]
limbs = lambda x, bits, count: [(x >> bits * i & (1 << bits) - 1).astype(np.float64) for i in range(count)]


@lru_cache(4)
def turned(fields, number, rank):
    va, j = X.vector(fields[128], fields[129], num(fields[130:]), number, rank, fields[:128]), np.arange(N)
    return [(x[:, (j[:, None] - j) % N] * np.where(j <= j[:, None], 1, -1)).transpose(0, 2, 1).reshape(-1, N) for x in limbs(va, 16, 11)]


def bracket(fields, places, x):
    """[x] at the places, for each row of x, whose entries lie under 2^36 in size."""
    x, places = np.atleast_2d(x).astype(np.int64), np.array(places)
    parts, out = ((x & 2**18 - 1).astype(np.float64), (x >> 18).astype(np.float64)), np.zeros((len(x), len(places)), object)
    for k in set(places // N):
        at = places // N == k
        out[:, at] = sum(y.dot(m[:, places[at] % N]).astype(np.int64).astype(object) << 16 * i + 18 * e for i, m in enumerate(turned(fields, k, x.shape[1] // N)) for e, y in enumerate(parts))
    return out % X.Q2


def free(top):
    n = next(n for n in range(1, 20) if 2 * 4**n > top)
    w = min(4 ** (n - 1), (top - 4 ** (n - 1) + 1) // 3)
    return plain(n - 1) + [w], top - 4 ** (n - 1) + 1 - 3 * w


def ranges(row):
    """The least value, the weights of the limbs and the weight of the free bit, by name."""
    return dict(gap=(0, plain(3), 0), kgap=(0, *free(31)), low=(0, plain(7), 0), high=(0, plain(4), 0), x1=(0, plain(8), 0), x2=(0, plain(8), 0),
                na=(-1200000, plain(10) + [450475], 0), ea=(-2**15, plain(8), 0), nb=(-2**15, plain(8), 0), n0=(-2**19, plain(10), 0), slack=(-row.slack, *free(2 * row.slack)))


def cut_up(v, least, w, bit):
    v, out = v - least, []
    v -= bit * (v > 3 * sum(w))
    for i in reversed(range(len(w))):
        out.insert(0, max(0, -((3 * sum(w[:i]) - v) // w[i])))
        v -= out[0] * w[i]
    assert v == 0 and max(out) < 4
    return out


def roots(v, count):
    out = []
    for _ in range(count):
        out.append(isqrt(v))
        v -= out[-1] ** 2
    return out, v


class Statement:
    """What both ends form: row, name of the block, number of the attempt, challenge, toss seed, rotation, shifts, lambda', score, link and the digest."""

    def __init__(s, row, ctx, a, c, toss, O, shifts, lam, o, l, digest):
        assert 0 < row.m0 < 2**7 and 0 <= row.m1 < 2**11 and 0 < row.b <= 45200 and row.tau in (49, 60) and abs(row.C) < 2**40 and 2**28 <= row.slack < 2**32
        s.row, s.ctx, s.a, s.lam, s.o, s.l, s.digest, s.ranges = row, ctx, a, lam, o, l, digest, ranges(row)
        coins, j = np.frombuffer(S("split", toss, ctx[-6:]).read(33025), np.uint8), np.arange(N)
        s.O1 = (O + np.stack([coins & 15, coins >> 4], 1).reshape(-1)[:257**2].reshape(257, 257)) >> 4
        s.O2, by_c = O - 16 * s.O1, np.array(c)[(j[:, None] - j) % N] * np.where(j <= j[:, None], 1, -1)
        s.kc = np.hstack([by_c[:, :1], by_c[:, 1:128] - by_c[:, :128:-1]])
        one, two = ([(x + shift) % 32 for x in range(32)] for shift in shifts)
        s.top, s.ends = [int(x == 31) for x in one], [([t[x] * (x < 31) for x in one], [t[31 + x] for x in two]) for t in (J.LOW, J.HIGH)]
        s.listed = 472 + sum(len(w) for _, w, _ in s.ranges.values())

    def matrix(s, leaf, first):
        d, out = S("matrix", s.digest, leaf, first), []
        for _ in range(ROWS):
            w = np.frombuffer(d.read(4 * 391), "<u4").astype(np.int64)
            for i in np.flatnonzero(w >> 1 >= 2147483548):
                while w[i] >> 1 >= 2147483548:
                    w[i] = num(d.read(4))
            out.append(np.searchsorted(J.SIZES.astype(np.int64), w >> 1, "right") * (1 - 2 * (w & 1)))
        return np.array(out)

    def weigh(s, leaf, first, z, second):
        d = S("weights", s.digest, leaf, first, z, second)
        return d.read(64), draw(d, 5 * (s.listed - 472 + 87), P).reshape(-1, 5)

    def witness(s, leaf, r):
        """The roots g and the values of the second stage."""
        a, ka, bits, E = cen(leaf[:257], P), cen(leaf[257:385], P), leaf[385:395], leaf[395]
        j, j2 = (sum(int(b) << e for e, b in enumerate(x)) for x in (bits[:5], bits[5:]))
        assert all(-2**13 <= x < 2**13 for x in np.append(a, ka)) and 0 <= r < 2**15 and not any((leaf[396:] + obj(s.lam) * E - obj(s.l)) % P)
        lo, hi = (x[j] + s.top[j] * y[j2] for x, y in s.ends)
        (g12, gap), (g345, kgap), (g6, high) = roots(4101**2 - a.dot(a), 2), roots(s.row.b**2 // s.row.tau - 2 * ka.dot(ka) + ka[0] ** 2, 3), roots(hi - r, 1)
        kc = s.kc.astype(object).dot(ka)
        (pad,), x = roots(s.row.b**2 - kc.dot(kc), 1)
        f1, f2 = (np.append(kc, pad).dot(O.astype(object).dot(a)) for O in (s.O1, s.O2))
        na, n1 = (f1 + 2**15) >> 16, (16 * f1 + f2 + 2**19) >> 20
        slack = cen(s.o - E - s.row.C + s.row.m0 * r * n1 + s.row.m1 * r * r, P)
        v = (gap, kgap, r - lo, high, x // 2, pad - x // 2 - x % 2, na, f1 - 2**16 * na, n1 - na, 16 * f1 + f2 - 2**20 * n1, slack)
        later = [s.top[j], bits[0] * bits[1], bits[5] * bits[6], bits[7] * bits[8], r, x % 2]
        return obj(g12 + g345 + g6), obj(later + sum((cut_up(x, *w) for x, w in zip(v, s.ranges.values())), []))

    def form(s, V, D, G, z, chi):
        """F on the elements V of the listed places and the element D."""
        D2 = mul(D, D)
        up = {1: mul(D2, D), 2: D2, 3: D}
        a, ka, bits, E, mu, y, e, g, (top, p0, p1, p2, r, beta), d = V[:257], V[257:385], V[385:395], V[395], V[396:400], V[400:459], V[459], V[460:466], V[466:472], V[472:]
        R, at, row = {}, 0, s.row
        for name, (least, w, _) in s.ranges.items():
            R[name], at = least * D + obj(w).dot(d[at:at + len(w)]), at + len(w)

        def table(f, x, pairs, degree):
            out = 0
            for set, c in enumerate(hat(f)):
                both = [m for m in pairs if set & m == m]
                factors = [pairs[m] for m in both] + [x[i] for i in range(5) if set - sum(both) >> i & 1]
                out = out + c * reduce(mul, factors + [D] * (degree - len(factors)))
            return out % P

        (lo1, lo2), (hi1, hi2) = ((table(f, bits[:5], {3: p0}, 4), mul(top, table(f2, bits[5:], {3: p1, 12: p2}, 3))) for f, f2 in s.ends)
        square, dot, fit = lambda x: mul(x, x), lambda x, y: mul(x, y).sum(0), lambda t, name: mul(t, t - s.ranges[name][2] * D2)
        k, t = np.vstack([linear(s.kc, ka), R["x1"] + R["x2"] + beta]), np.vstack([bits, beta])
        all = [mul(mul(d, d - D), mul(d - 2 * D, d - 3 * D)), mul(mul(t, t - D), D2), mul(square(e) - D2, D2)]
        all += [mul(mul(p, D) - mul(bits[i], bits[i + 1]), D2) for p, i in ((p0, 0), (p1, 5), (p2, 7))]
        all += [mul(top, up[1]) - table(s.top, bits[:5], {3: p0}, 4), mul(r - R["low"], up[1]) - lo1 - lo2, hi1 + hi2 - mul(r + R["high"], up[1]) - mul(square(g[5]), D2)]
        all += [mul(dot(a, a) + dot(g[:2], g[:2]) + mul(R["gap"] - 4101**2 * D, D), D2)]
        all += [fit(mul(row.b**2 // row.tau * D - R["kgap"], D) - 2 * dot(ka, ka) + square(ka[0]) - dot(g[2:5], g[2:5]), "kgap")]
        all += [mul(dot(k, k) + mul(2 * R["x1"] + beta - row.b**2 * D, D), D2)]
        all += [mul(dot(k, linear(s.O1, a)) - mul(2**16 * R["na"] + R["ea"], D), D2), mul(dot(k, linear(s.O2, a)) - mul(2**20 * R["nb"] + R["n0"] - 16 * R["ea"], D), D2)]
        all += [fit(row.m0 * mul(r, R["na"] + R["nb"]) + row.m1 * square(r) + mul((s.o - row.C) * D - E - R["slack"], D), "slack")]
        all += [mul(mu + np.outer(obj(s.lam), E) - np.outer(obj(s.l), D), up[1]), mul(mul(y - np.outer(z, D), D) + mul(e, linear(G, np.vstack([a, ka, g]))), D2)]
        return dot(chi, np.vstack(all)) % P


def mul(a, b):
    """The product in K, on the last axis."""
    return np.moveaxis(np.array([sum(a[..., i] * b[..., (e - i) % 5] * (1 if i <= e else 2) for i in range(5)) % P for e in range(5)], object), 0, -1)


def linear(m, v): return sum(m.dot(x.astype(np.int64)).astype(object) << 22 * i for i, x in enumerate(limbs(v % P, 22, 2))) % P


UNIT = np.eye(5, dtype=int).astype(object)
over = lambda x: mul(UNIT, x.reshape(3, 5, 5)).sum(1) % P  # the three masks, from the elements of their coefficients
others = lambda n: [m for m in range(5) if m != n]
BACK = np.array([obj(np.poly(others(n))[::-1]) * pow(int(np.prod([n - m for m in others(n)])), -1, P) for n in range(5)]).T  # from values at 0 to 4 to coefficients
slice_of = lambda i: list(range(557 + 20 * i, 577 + 20 * i))
packed = lambda top: pack(top, 59)


def lanes(pd, j, h, masks, counters, count): return np.hstack([draw(S("columns", pd, bytes([j, h]), masks, counters), 5 * (count - 5), P).reshape(5, -1), UNIT])
def summed(context, j, h, before, sums): return S("sums", context, bytes([j, h]), before, pack(sums % P, 44)).read(64)


power = lambda x: mp.power(2, -mp.mpf(x) / 2**100)  # 2^-x for x at 100 bits


@mp.workprec(300)
def kept(d, v, z):
    """Both coins and both bounds of a trial."""
    ex = lambda x: (1 if x >= 0 else -1) * ((abs(x) * 2**14 * 87629727456289083434027389325180 + 2**63) >> 64)
    A, B = v.dot(v), abs(z.dot(v))
    lg1, lg2, (low, first, second) = ex(2 * B - A) - 16, 2 * (ex(2 * B) + 16), (num(d.read(16)) for _ in range(3))
    one = low % 2 ** (max(lg1, 0) >> 100) == 0 and first >> 8 < 2**120 * power(max(lg1, 0) % 2**100)
    two = (second >> 8) * (1 + power(lg2)) * power(min(max(-lg1, 0), 2**100)) < 2**120
    return one and two and z.dot(z) <= BOUND and max(abs(z)) <= 4 * SIGMA


class Block:
    """A block at its prover. setup is the sid of the set-up, and leaves gives the 400 values of each attempt by its number."""

    def __init__(b, setup, ctx, seed, os, leaves):
        b.ctx, b.j, b.sid, b.os, b.leaves = ctx, num(ctx[64:66]), ctx[:64], os, leaves
        b.fields, d = setup + b.sid + bytes([b.j, 2]) + ctx[66:], Draws(S("block-draws", ctx, seed).read(64), b.sid)
        b.made = {a: (d.bytes("salt", a, 32), *b.commit(range(400), w, d, "leaf", a)) for a, w in leaves.items()}
        b.level = [leaf(ctx, a, salt, packed(top)) for a, (salt, top, _) in b.made.items()]
        b.node = node(ctx, J.root_of(b.level, J.leaf_node(ctx), bytes(48)))

    @lru_cache(8)
    def own(b, places): return bracket(b.fields, places, b.os)[0]
    def commit(b, places, w, d, name, k): return X.commit(P, b.own(places), w % P, d.chain(name, k, X.ERROR, len(places)))

    def path(b, k):
        level, out = b.level + [bytes(48)] * (-len(b.level) % 2 ** (len(b.level) - 1).bit_length()), b""
        while len(level) > 1:
            out, level, k = out + level[k ^ 1], [J.leaf_node(b.ctx)(*level[i:i + 2]) for i in range(0, len(level), 2)], k // 2
        return out

    def prove(b, s, path, r, call, toward):
        """The listed part, the context and the handed parts. toward lists verifier and long tags by slice."""
        (salt, top, rs), w, d, D = b.made[s.a], b.leaves[s.a] % P, Draws(S("call-draws", b.ctx, call).read(64), b.sid), S("trial", b.ctx, call)
        g, later = s.witness(w, r)
        x = np.append(cen(w[:385], P), g)
        for t in range(4096):
            y, e = obj(draws.short(D, SIGMA, ROWS)), 1 - 2 * (D.read(8)[0] & 1)
            first = np.concatenate([y, [e], g]) % P
            top1, rs1 = b.commit(range(400, 466), first, d, "first", t)
            G = s.matrix(packed(top), packed(top1))
            v = G.astype(object).dot(x)
            z = y + e * v
            if kept(D, v, z):
                break
        top2, rs2 = b.commit(range(466, s.listed), later, d, "second", 0)
        sent, opening = pack(z + 2**24, 25), path + salt
        pd, chi = s.weigh(packed(top), packed(top1), sent, packed(top2))
        context, out, b.trial, b.hidden = S("proof-string", pd, opening).read(64), [], t, []
        for i, (h, long) in enumerate(toward):
            masks, places = d.mod("mask", i, 20, P), list(range(s.listed)) + slice_of(i)
            top3, rs3 = b.commit(tuple(slice_of(i)), masks, d, "masks", i)
            dithers = np.array([d.chain("dither", 20 * h + c, X.DITHER, len(places)) for c in range(20)])
            b.hidden.append((np.concatenate([rs, rs1, rs2, rs3]), (bracket(b.fields, places, long) + dithers) % X.Q2))
            counters, tags = X.tagged(P, *b.hidden[-1][::-1])
            all, M, lane = np.concatenate([w, first, later, masks]), X.join_k(tags), lanes(pd, b.j, h, packed(top3), X.unary(counters), len(places))
            F = BACK.dot(np.array([s.form((M[:-20] + np.outer(n * all[:-20], UNIT[0])) % P, n * UNIT[0], G, z, chi) for n in range(5)])) % P
            assert not any(F[4])
            U = (F[:4] + np.vstack([over(M[-20:-5]), 0 * F[0]]) + np.vstack([0 * F[0], masks[:15].reshape(3, 5)])) % P
            before = packed(top3) + pack(np.append(lane.dot(all) % P, U[1:]), 44) + X.unary(counters)
            out.append(before + summed(context, b.j, h, before, np.append(tags.dot(lane.T), U[0])))
        return opening + packed(np.concatenate([top, top1, top2])) + sent, context, out


def leaf(ctx, a, salt, samples): return S("leaf", ctx, le(a, 8), salt, samples).read(48)
def node(ctx, root): return S("node", ctx, root).read(48)


def read(s, depth, listed):
    """The tests on a listed part. It gives path and leaf, and then samples, z, G, pd, the weights and the context."""
    opening, rest = listed[:48 * depth + 32], listed[48 * depth + 32:]
    top, z = unpack(rest[:-185], 59, s.listed), unpack(rest[-185:], 25, ROWS) - 2**24
    stages = [packed(x) for x in (top[:400], top[400:466], top[466:])]
    assert z.dot(z) <= BOUND
    pd, chi = s.weigh(*stages[:2], rest[-185:], stages[2])
    return (J.cut(opening[:-32], 48), leaf(s.ctx, s.a, opening[-32:], stages[0])), (top, z, s.matrix(*stages[:2]), pd, chi, S("proof-string", pd, opening).read(64))


def test(s, setup, seen, h, i, handed, digits, long):
    """The digit test of verifier h on slice i, on what read gave and a handed part whose tag holds."""
    (top, z, G, pd, chi, context), j, places = seen, num(s.ctx[64:66]), list(range(s.listed)) + slice_of(i)
    before, sent = handed[:-64], unpack(handed[148:258], 44, 20)
    counters = [len(x) for x in format(num(before[258:]), "b").zfill(8 * len(before[258:]))[::-1].split("0")[:20 * -(-len(places) // 28)]]
    assert X.unary(counters) == before[258:] and max(counters) < 256 and max(sent) < P
    keys = X.keyed(P, digits, bracket(setup + s.ctx[:64] + bytes([j, 2]) + s.ctx[66:], places, long), np.append(top, unpack(handed[:148], 59, 20)), counters)
    K, D, lane = X.join_k(keys), obj(X.join_k(digits)), lanes(pd, j, h, handed[:148], before[258:], len(places))
    powers = [UNIT[0], D, mul(D, D), mul(D, mul(D, D))]
    U0 = s.form(K[:-20], D, G, z, chi) + sum(mul(a, powers[e]) - mul(u, powers[e + 1]) for e, (a, u) in enumerate(zip(over(K[-20:-5]), sent[5:].reshape(3, 5))))
    return handed[-64:] == summed(context, j, h, before, np.append(keys.dot(lane.T) - np.outer(digits, sent[:5]), U0))


names = "toss seed", "context", "binding", "block seed", "c", "kappa", "a", "j, j', shifts, radius", "E, mu, lambda, link, score"


def lines(given):
    import glaze_groups  # it adds row 142
    hidden, wide = [], lambda x: digest(b"".join(int(v).to_bytes(24, "little", signed=True) for v in x.flat))
    for front, r in (("", J.Row(142)), ("row 211, ", J.Row(211))):
        yield front + "numbers", f"{r.m0} {r.m1} {r.b} {r.C} {r.slack} {r.tau}"
        yield from ((front + x, None) for x in names)
        (toss, ctx, binding, seed, five), (c, kappa, a, small) = ([f(given[front + names[i]]) for i in at] for f, at in (
            (bytes.fromhex, (0, 1, 2, 3, 8)), (lambda x: [int(v) for v in re.findall(r"-?\d+", x)], (4, 5, 6, 7))))
        five, own = unpack(five, 44, 14), obj(x % 41 - 20 for x in range(N))
        assert small[2:4] == J.shifts(toss, 3, 5)
        s = Statement(r, ctx, 5, c, toss, draws.rotation(toss, 3, 0), small[2:4], five[5:9], five[13], five[9:13], binding)
        w = obj(a + kappa + [j >> e & 1 for j in small[:2] for e in range(5)] + list(five[:5])) % P
        yield front + "O1 and O2 digest, two bytes each", digest(np.append(s.O1, s.O2).astype("<i2").tobytes())
        yield front + "values from g_1 on", pack(np.append(*s.witness(w, small[4])), 44).hex()
        b, long = Block(b"\1" * 64, ctx, seed, own, {5: w}), {h: obj((x + h) ** 2 % 4000037 - 2000000 for x in range(20 * N)).reshape(20, -1) for h in (4, 0)}
        listed, context, handed = b.prove(s, b"\x09" * 48, small[4], b"\7" * 32, long.items())
        yield front + "leaf", b.level[0].hex()
        yield front + "salt", listed[48:80].hex()
        yield front + "samples digest", digest(listed[80:-185])
        yield front + "z", listed[-185:].hex()
        yield front + "context of the tags", context.hex()
        (_, found), seen = read(s, 1, listed)
        for i, h in enumerate(long):
            digits = obj(107 * x - 1024 for x in range(20))
            assert found == b.level[0] and test(s, b"\1" * 64, seen, h, i, handed[i], digits, np.outer(digits, own) - long[h])
            yield front + f"handed to {h}", handed[i].hex()
        hidden.append((front + "number of the kept trial", str(b.trial)))
        for h, (rests, numbers) in zip(long, b.hidden):
            hidden += [(front + f"rests digest toward {h}", wide(rests)), (front + f"dithered numbers digest toward {h}", wide(numbers))]
        b.prove(s, b"\x09" * 48, small[4], b"\x12" * 32, [(4, long[4])])
        hidden += [(front + "number of the kept trial on the call bytes 12", str(b.trial)), (front + "rests digest toward 4 on the call bytes 12", wide(b.hidden[0][0]))]
    yield from hidden
    s.digest, again = b"\1" * 64, 39319
    yield f"G digest with a second draw, binding 01 (64 times), leaf 02, first stage {again} in 4 bytes", digest(s.matrix(b"\2", le(again, 4)).astype("<i2").tobytes())


if __name__ == "__main__":
    judge(dict(relation="score"), lambda name: name.removeprefix("row 211, ") in names)
