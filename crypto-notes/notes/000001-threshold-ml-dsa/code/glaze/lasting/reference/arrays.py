"""Hashes, draws, packing and the ring of sections 1 and 2 on whole arrays, and the judge of a file of vectors."""
import importlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "lasting", "reference"))
from Cryptodome.Hash import TurboSHAKE256

from base import *

hashed = lambda prefix: lambda name, *parts: cshake(prefix + "/" + name, strings(parts))
fixed = lambda label, index, size: hashlib.shake_256(b"harness/seed" + le(index, 8) + label.encode()).digest(size)


def turbo(label, fields):
    """The stream T of L3 under a whole label: turbo(label, fields)(w, s)."""
    head = label.encode().ljust(32, b"\0") + fields
    head += bytes(-len(head) % 136)
    return lambda w, s: TurboSHAKE256.new(data=head + le(w, 8) + s, domain=0x1F)


def pack(values, bits):
    v = [int(x) for x in np.ravel(values)]
    assert all(0 <= x < 1 << bits for x in v)
    eights = (sum(x << bits * i for i, x in enumerate(v[at:at + 8])) for at in range(0, len(v), 8))
    return b"".join(x.to_bytes(bits, "little") for x in eights)[:(bits * len(v) + 7) // 8]


def unpack(data, bits, count):
    assert len(data) == (bits * count + 7) // 8
    eights, mask = (num(data[at:at + bits]) for at in range(0, len(data), bits)), (1 << bits) - 1
    all = [x >> bits * i & mask for x in eights for i in range(8)]
    assert not any(all[count:])
    return obj(all[:count])


def draw(s, count, m):
    bits, out = m.bit_length(), []
    size, mask = (bits + 7) // 8, (1 << bits) - 1
    while len(out) < count:
        raw = s.read(size * (count - len(out)))
        out += [x for x in (num(raw[at:at + size]) & mask for at in range(0, len(raw), size)) if x < m]
    return obj(out)


class Gauss:
    """The table of this width and top entry, read on 16 bytes a draw."""

    def __init__(g, width, top):
        mp.mp.prec = 400
        rho = [mp.exp(-mp.mpf(k * k) / (2 * mp.mpf(width) ** 2)) for k in range(top + 1)]
        mass = [int(mp.floor(2**128 * r / (1 + 2 * sum(rho[1:])))) for r in rho]
        g.top, g.tails = top, [sum(mass[k:]) for k in range(top, 0, -1)]
        g.high = np.array([t >> 64 for t in g.tails], np.uint64)

    def __call__(g, raw):
        words = np.frombuffer(raw, "<u8").reshape(-1, 2)
        below, upto = (np.searchsorted(g.high, words[:, 1] >> np.uint64(1), side) for side in ("left", "right"))
        for i in np.flatnonzero(below != upto):
            below[i] = bisect.bisect_right(g.tails, num(raw[16 * i:16 * i + 16]) >> 1)
        return (g.top - below) * (1 - 2 * (words[:, 0] & np.uint64(1)).astype(np.int64))


GAUSS = Gauss("13.2", 155)


class Draws(Draws):
    def mod(d, name, k, count, m): return draw(d.stream(name, k), count, m)
    def bytes(d, name, k, count): return d.stream(name, k).read(count)

    def calls(d, name, k, each, count, table):
        seeds, rows = d.stream(name, k).read(256), count // 4 + 1
        raw = [table(hashlib.shake_256(seeds[64 * i:64 * i + 64]).digest(16 * each * rows)).reshape(rows, each) for i in range(4)]
        return np.stack(raw, 1).reshape(-1, each)[:count]

    def chain(d, name, k, chain, count): return d.calls(name, k, len(weights(chain)), count, GAUSS).astype(object).dot(obj(weights(chain)))


PSI = pow(5, (Q - 1) // 512, Q)
ZETA = obj(pow(PSI, int(format(i, "08b")[::-1], 2), Q) for i in range(N))
BACK = obj(pow(z, -1, Q) for z in ZETA)


def values(x):
    """The values of each element of 256 coefficients on the last axis."""
    a = np.asarray(x, object)
    for half in (128, 64, 32, 16, 8, 4, 2, 1):
        b = a.reshape(-1, 128 // half, 2, half)
        t = b[:, :, 1] * ZETA[128 // half:256 // half, None] % Q
        a = np.stack([b[:, :, 0] + t, b[:, :, 0] - t], 2)
    return a.reshape(np.shape(x)) % Q


def coefficients(x):
    a = np.asarray(x, object)
    for half in (1, 2, 4, 8, 16, 32, 64, 128):
        b = a.reshape(-1, 128 // half, 2, half)
        a = np.stack([b[:, :, 0] + b[:, :, 1], (b[:, :, 0] - b[:, :, 1]) * BACK[128 // half:256 // half, None] % Q], 2)
    return a.reshape(np.shape(x)) * pow(N, -1, Q) % Q


class Toss:
    """The digest after the echo of a toss and its total."""

    def __init__(t, digest, total): t.digest, t.total = digest, total


def judge(parts, inputs=lambda name: False):
    """Runs parts[name of the file], a module whose lines(given) forms each line. Only a line that inputs names may have the value None."""
    path = sys.argv[1]
    given = [tuple(x.strip() for x in line.split(" =", 1)) for line in open(path).read().splitlines() if line and not line.startswith("#")]
    part = os.path.basename(path).split(".")[0]
    made = list(importlib.import_module(parts[part]).lines(dict(given)))
    taken = [a for a, b in zip(given, made) if b == (a[0], None) and inputs(a[0])]
    off = [a[0] for a, b in zip(given, made) if a != b and a not in taken]
    print(f"{part}: {min(len(given), len(made)) - len(off) - len(taken)} of {max(len(given), len(made))} lines agree, {len(taken)} are given", *off, sep="\n")
    sys.exit(1 if off or len(given) != len(made) else 0)


def weight(points, a, x):
    """The weight of the point a at x, on these points."""
    above = below = 1
    for b in points:
        if b != a:
            above, below = above * (x - b), below * (a - b)
    return above * pow(below, -1, Q) % Q


class Pairs:
    """K, zero and tags of L1 at party i among these members, on the keys of its list. Labels come whole."""

    def __init__(p, keys, i, members):
        p.i, p.members, p.own, p.others = i, list(members), keys[i], [j for j in members if j != i]
        p.key = {j: H("pair", keys[j]).read(32) for j in p.others}

    def K(p, label, a, b, *parts): return K(p.key[a + b - p.i], label, a, b, *parts)
    def zero(p, label, count, *parts): return sum((1 if p.i < j else -1) * draw(p.K(label, min(p.i, j), max(p.i, j), *parts), count, Q) for j in p.others) % Q
    def tag(p, a, b, step, context, m): return p.K("glaze-lasting/tag", a, b, bytes([step]), context, m).read(32)
