#!/usr/bin/env python3
"""Commitments by one sample: a second program, written from specs/glaze-lasting-samples.md.

Run: python3 check.py FILE   for arithmetic.txt or samples.txt of ../vectors. It forms each line and exits 0 if all agree.
"""
import os
import sys
from math import isqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "lasting", "reference"))
from Cryptodome.Hash import TurboSHAKE256, cSHAKE256

from base import *

Q2, SETUP, SID, CUT = P * Q, b"\1" * 64, b"\2" * 64, {P: 117, Q: 28}
OWN, LEAF, ERROR, DITHER = (1, 0), (1, 10), (6, 70400), (11, 305 * 10**6)
wide = lambda x: pack([v % Q2 for v in x], 176)
packed = lambda x, p: pack(np.ravel(x) % p, p.bit_length())


def vector(prover, use, block, number, rank, sids=SETUP + SID):
    head, out = b"glaze-samples/vector".ljust(32, b"\0") + sids + bytes([prover, use]) + le(block, 4), []
    for u in range(rank):
        s, entry = TurboSHAKE256.new(data=head + bytes(-len(head) % 136) + le(number + (u << 32), 8) + bytes(32), domain=0x1F), []
        while len(entry) < N:
            b = s.read(136)
            entry += [x for x in (num(b[22 * j:22 * j + 22]) for j in range(6)) if x < Q2]
        out.append(entry[:N])
    return np.array(out, object)


def inner(label, rank, places, x, sids=SETUP + SID):
    """[x] at the places, for each row of x."""
    va, j = {k: vector(*label, k, rank, sids) for k in {v // N for v in places}}, np.arange(N)
    turned = lambda v: (va[v // N][:, (v - j) % N] * np.where(j <= v % N, 1, -1)).reshape(-1)
    return x.dot(np.array([turned(v) for v in places], object).T) % Q2


def arithmetic():
    for name, use, block in (("set-up", 0, 0), ("upload", 1, 0), ("block 258", 2, 258)):
        va = vector(3, use, block, 1, 5)
        yield f"first two coefficients of entry 4, number 1, {name}", wide(va[4, :2]).hex()
        yield f"five entries, number 1, {name}", digest(wide(va.flat))
    x = obj(j * j % 33554393 - 2**24 for j in range(2 * 39 * N)).reshape(2, -1)
    yield "[x] at the places 250 to 261 of block 258, rank 39", wide(inner((3, 2, 258), 39, range(250, 262), x).flat).hex()
    for k, chain in enumerate((OWN, LEAF, ERROR, DITHER)):
        yield f"five values of chain {k} (chain, {k})", wide(Draws(b"\3" * 64, SID).chain("chain", k, chain, 5)).hex()


def commit(p, own, w, er):
    cm = (own + Q2 // p * w + er) % Q2
    return cm >> CUT[p], cm - centre(p, cm >> CUT[p])


centre = lambda p, sample: (sample << CUT[p]) + (1 << CUT[p] - 1)
shift = lambda p, t: Q2 // p // 256 * (97 * t % 256)


def tagged(p, numbers, rs):
    ce, mg, counters, tags = Q2 // p, 47 * 10**9 + 1024 * abs(rs), [], []
    for row in numbers:
        for at in range(0, len(rs), 28):
            nb, m = lambda t: (row[at:at + 28] + shift(p, t)) % Q2, mg[at:at + 28]
            counters.append(next(t for t in range(256) if all((m <= nb(t) % ce) & (nb(t) % ce < ce - m))))
            tags += list(nb(counters[-1]) // ce)
    return counters, obj(tags).reshape(20, -1)


def keyed(p, digits, numbers, samples, counters):
    by = obj(shift(p, t) for t in counters).reshape(20, -1).repeat(28, 1)[:, :len(samples)]
    return (np.outer(digits, centre(p, samples)) - numbers + by) % Q2 // (Q2 // p)


def unary(counters):
    bits = "".join("1" * t + "0" for t in counters)
    return le(int(bits[::-1], 2), -(-len(bits) // 8))


join_q = lambda t: obj(1 << 11 * c for c in range(20)).dot(t) % Q
join_k = lambda t: np.array([obj(1 << 11 * i for i in range(4)).dot(t[4 * e:4 * e + 4]) for e in range(5)]).T % P
times = lambda a, b: obj(sum(a[i] * b[(e - i) % 5] * (1 if i <= e else 2) for i in range(5)) % P for e in range(5))


def tag(x, key, m):
    head = left(136) + string(key)
    return cSHAKE256._new(head + bytes(-len(head) % 136) + m + b"\0\1", ("glaze-samples/" + x).encode(), b"KMAC").read(32)


class Quick:
    """The generator of src/deal.rs."""

    def __init__(q, s): q.x = num(s.read(8))

    def next(q):
        q.x = (q.x + 0x9E3779B97F4A7C15) % 2**64
        x = (q.x ^ q.x >> 30) * 0xBF58476D1CE4E5B9 % 2**64
        x = (x ^ x >> 27) * 0x94D049BB133111EB % 2**64
        return x ^ x >> 31

    def spread(q, tenths, count): return obj((sum(x >> 16 * i & 0xFFFF for i in range(4)) - 131070) * (tenths * 11351 >> 12) + 2**19 >> 20 for x in (q.next() for _ in range(count)))
    def residues(q, count): return obj((q.next() | q.next() << 64 | (q.next() & 15) << 128) % Q for _ in range(count))


def store(i, t, n, members, seed):
    stream = lambda seed, what, a, b: TurboSHAKE256.new(data=seed + bytes([a, b]) + what.encode(), domain=1)
    sk = obj((b & 1) - (b >> 1 & 1) for b in stream(seed, "key", 0, 0).read(N))
    s = stream(seed, "shares", 0, 0)
    poly = obj((num(s.read(17)) & 2**132 - 1) % Q for _ in range(2 * N * t)).reshape(-1, t)
    poly[:, 0] = np.append(sk, coefficients(values(sk) ** 2 % Q))
    share = [poly.dot(obj((j + 1) ** e for e in range(t))) % Q for j in range(n)]
    own = [Quick(stream(seed, "own", j, 0)).spread(132, N) for j in range(n)]
    tenths = isqrt(1327**2 * (1024 * sum(x * x for x in range(-32, 32)) + sum(x * x for x in range(32))))

    def pair(j, h):
        s = Quick(stream(seed, "pair", j, h))
        digits = obj((s.next() >> 53) - 1024 for _ in range(20))
        long, joined = s.spread(tenths, 20 * N), s.residues(N)
        return digits, (long, joined), (np.outer(digits, own[j]).reshape(-1) - long, (joined + join_q(digits) * share[j][:N]) % Q)
    part = lambda x: b"".join(le(v % 2**24, 3) for v in x[0]) + packed(x[1], Q)
    name, key = stream(seed, "name", 0, 0).read(64), stream(members, "pair key", i, i).read(32)
    out = bytes([254, 1, 1, 6, 5]) + b"\7" * 64 + bytes([i, t, n]) + name + stream(seed, "sid", 0, 0).read(64) + packed(share[i], Q) + pack(own[i] + 256, 16)
    for j in (j for j in range(n) if j != i):
        out += part(pair(i, j)[1]) + pack(pair(j, i)[0] + 1024, 16) + part(pair(j, i)[2])
    return out + tag("store", key, out), bytes(4) + tag("marks", key, name + bytes([i]) + bytes(4))


def samples():
    digits, label, places, d = obj(107 * c - 1024 for c in range(20)), (3, 1, 0), range(240, 300), Draws(b"\3" * 64, SID)
    own, long = obj(x % 41 - 20 for x in range(512)), obj(x * x % 4000037 - 2000000 for x in range(20 * 512)).reshape(20, -1)
    for p, name in ((P, "P"), (Q, "Q")):
        w = obj(pow(7, 100 + i, p) for i in range(120))
        lanes = w.reshape(2, 60)
        top, rs = commit(p, inner(label, 2, places, own), lanes[0], d.chain("er", 0, ERROR, 60))
        dithers = np.array([d.chain("dt", 100 + c, DITHER, 60) for c in range(20)])
        counters, tags = tagged(p, inner(label, 2, places, long) + dithers, rs)
        keys = keyed(p, digits, inner(label, 2, places, np.outer(digits, own) - long), top, counters)
        yield f"samples, {name}", pack(top, 176 - CUT[p]).hex()
        yield f"counters, {name}", unary(counters).hex()
        yield f"tags, {name}", digest(packed(tags, p))
        yield f"keys, {name}", digest(packed(keys, p))
        yield f"sums, {name}", digest(packed(keys.dot(lanes.T) - np.outer(digits, lanes.dot(lanes[0])), p))
        yield f"hash, {name}", cshake("glaze-samples/sums", strings((b"\4" * 64, bytes([3, 5]), unary(counters), packed(tags.dot(lanes.T), p)))).read(64).hex()
        join, field = (join_k, "K") if p == P else (join_q, "Q")
        yield f"joined digit, {field}", packed(join(digits), p).hex()
        yield f"joined tags, {field}", digest(packed(join(tags), p))
        yield f"joined keys, {field}", digest(packed(join(keys), p))
        if p == P:
            yield "product of joined tag 0 and joined key 1", packed(times(join(tags)[0], join(keys)[1]), P).hex()
    made, marks = store(1, 3, 4, b"\1" * 32, b"\2" * 32)
    yield "head of the store of party 1", made[:200].hex()
    yield "the store", digest(made)
    yield "its empty list of marks", marks.hex()


if __name__ == "__main__":
    path = sys.argv[1]
    given = [tuple(x.strip() for x in line.split(" =", 1)) for line in open(path).read().splitlines() if line and not line.startswith("#")]
    part = os.path.basename(path).split(".")[0]
    made = list(dict(arithmetic=arithmetic, samples=samples)[part]())
    off = [a[0] for a, b in zip(given, made) if a != b]
    print(f"{part}: {min(len(given), len(made)) - len(off)} of {max(len(given), len(made))} lines agree", *off, sep="\n")
    sys.exit(1 if off or len(given) != len(made) else 0)
