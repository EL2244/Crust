"""Sections 3 and 4: trees, residues of leaves, rows, covers and the store, with the dealer of src/deal.rs."""
from functools import reduce

from Cryptodome.Hash import TurboSHAKE256, cSHAKE256

from base import *

xor = lambda *x: le(reduce(lambda a, b: a ^ b, map(num, x)), len(x[0]))
name = lambda c, l, i: le(c + (l << 8) + (i << 16), 8)


def T(x, fields, w, s, size):
    head = ("glaze-lasting/" + x).encode().ljust(32, b"\0") + fields
    return TurboSHAKE256.new(data=head + bytes(-len(head) % 136) + w + s, domain=0x1F).read(size)


def children(tf, c, l, level):
    """The next level. An unknown node has unknown children."""
    both = [T("node", tf, name(c, l, i), x, 64) if x else None for i, x in enumerate(level)]
    return [y[32 * e:32 * e + 32] if y else None for y in both for e in (0, 1)]


def levels(tf, c, root, depth): return reduce(lambda all, l: all + [children(tf, c, l, all[-1])], range(depth), [[root]])
def marks(tf, c, depth, leaves): return [T("mark", tf, name(c, depth, x), v, 64) if v else None for x, v in enumerate(leaves)]


def grow(tf, c, root, depth, strings):
    all = levels(tf, c, root, depth)
    sums = [xor(*all[l][e::2], T("level-pad", tf, name(c, l, e), strings[l - 1][e], 32)) for l in range(1, depth + 1) for e in (0, 1)]
    m = marks(tf, c, depth, all[-1])
    return b"".join(sums) + xor(*m) + T("tree-check", tf, name(c, depth, 0), b"".join(m), 64), all[-1]


def puncture(tf, c, message, depth, choices, strings):
    level, hole, path = [None], 0, []
    for l in range(1, depth + 1):
        e, level = choices[l - 1], children(tf, c, l - 1, level)
        path.append(xor(message[64 * l - 64 + 32 * e:][:32], T("level-pad", tf, name(c, l, e), strings[l - 1], 32), *filter(None, level[e::2])))
        level[2 * hole + e], hole = path[-1], 2 * hole + 1 - e
    m = marks(tf, c, depth, level)
    m[hole] = xor(message[64 * depth:][:64], *filter(None, m))
    assert T("tree-check", tf, name(c, depth, 0), b"".join(m), 64) == message[64 * depth + 64:]
    return hole, path, level


def residues(label, c, depth, x, leaf, count):
    raw = T(*label, name(c, depth, x), leaf, 136 * (count // 8 + 1))
    words = [num(raw[136 * (j // 8) + 16 * (j % 8):][:16]) + ((num(raw[136 * (j // 8) + 128:][:8]) >> 4 * (j % 8) & 15) << 128) for j in range(count + 1)]
    return [w if w < Q else words[0] % Q for w in words[1:]]


def sums(label, c, depth, leaves, count, digit=None):
    """u and the tags, or with a digit the keys before any difference."""
    r = np.array([residues(label, c, depth, x, v, count) if v else [0] * count for x, v in enumerate(leaves)], object)
    x = obj(range(len(leaves)))
    return (r.sum(0) % Q, x.dot(r) % Q) if digit is None else (digit - x).dot(r) % Q


def basis(points, x):
    out = []
    for a in points:
        above, below = (reduce(lambda p, b: p * (y - b), [b for b in points if b != a], 1) for y in (x, a))
        out.append(above * pow(below, -1, Q) % Q)
    return obj(out)


ENCODE = np.array([basis(range(1, 13), 13 + c) for c in range(31)])
EXTEND = np.array([basis(range(13, 36), 13 + c) for c in range(31)])
TOTAL = sum(basis(range(13, 36), x) for x in range(1, 13)) % Q
encode = lambda v: np.append(v, obj([0] * (-len(v) % 12))).reshape(-1, 12).dot(ENCODE.T) % Q  # one line for each row
complete = lambda first, total: EXTEND.dot(np.append(first, (total - TOTAL[:22].dot(first)) * pow(int(TOTAL[22]), -1, Q) % Q)) % Q
hash_sums = lambda context, j, h, lists: H("sums", context, bytes([j, h]), *[pack(x, 132) for x in lists]).read(64)


def tag(x, key, m):
    head = left(136) + string(key)
    return cSHAKE256._new(head + bytes(-len(head) % 136) + m + b"\0\1", ("glaze-lasting/" + x).encode(), b"KMAC").read(32)


class Deal:
    def __init__(d, rank, depth, t, n, members, seed):
        stream = lambda seed, what, a, b: TurboSHAKE256.new(data=seed + bytes([a, b]) + what.encode(), domain=1)
        loose = lambda s, count: obj((num(s.read(17)) & 2**132 - 1) % Q for _ in range(count))
        d.pair = lambda i, j: stream(members, "pair key", min(i, j), max(i, j)).read(32)
        sk = obj((b & 1) - (b >> 1 & 1) for b in stream(seed, "key", 0, 0).read(N * rank))
        hat = values(sk).reshape(rank, N)
        v = np.concatenate([sk] + [coefficients(hat[a] * hat[b] % Q) for a in range(rank) for b in range(a, rank)])
        d.name, d.sid, s = stream(seed, "name", 0, 0).read(64), stream(seed, "sid", 0, 0).read(64), stream(seed, "shares", 0, 0)
        poly = loose(s, t * len(v)).reshape(-1, t)
        poly[:, 0] = v
        d.share = [poly.dot(obj((j + 1) ** e for e in range(t))) % Q for j in range(n)]
        d.rows, d.rank, d.depth, d.t, d.n, d.of = [encode(x[:N * rank]) for x in d.share], rank, depth, t, n, {}
        for j, h in ((j, h) for j in range(n) for h in range(n) if h != j):
            s, tf = stream(seed, "pair", j, h), d.sid + bytes([j, h, 0])
            roots, tags = s.read(32 * 31), loose(s, d.rows[j].size).reshape(31, -1).T
            digits = [num(s.read(2)) % 2**depth for _ in range(31)]
            trees = [levels(tf, c, roots[32 * c:32 * c + 32], depth) for c in range(31)]
            paths = [all[l][(x >> depth - l) ^ 1] for all, x in zip(trees, digits) for l in range(1, depth + 1)]
            d.of[j, h] = dict(roots=roots, tags=tags, digits=obj(digits), paths=paths, keys=(obj(digits) * d.rows[j] - tags) % Q, leaves=[all[-1] for all in trees])

    def store(d, i):
        out = bytes([255, d.rank, d.depth]) + b"\7" * 64 + bytes([i, d.t, d.n]) + d.name + d.sid + pack(d.share[i], 132)
        for j in (j for j in range(d.n) if j != i):
            p, v = d.of[i, j], d.of[j, i]
            out += p["roots"] + pack(p["tags"].T.flat, 132) + b"".join(le(x, 2) for x in v["digits"]) + b"".join(v["paths"]) + pack(v["keys"].T.flat, 132)
        return out + tag("store", d.pair(i, i), out)

    def marks(d, i, list): return le(list, 4) + tag("marks", d.pair(i, i), d.name + bytes([i]) + le(list, 4))


def lines(given):
    sid, tf = b"\1" * 64, b"\1" * 64 + bytes([3, 5, 0])
    for depth, count in ((2, 2), (8, 27), (11, 31)):
        tail, at = f", {count} trees of depth {depth}", lambda c: range(depth * c, depth * c + depth)
        grown = [grow(tf, c, bytes([c]) * 32, depth, [[bytes([(2 * k + e) % 256]) * 32 for e in (0, 1)] for k in at(c)]) for c in range(count)]
        held = [puncture(tf, c, m, depth, [int(k % 3 == 0) for k in at(c)], [bytes([(2 * k + (k % 3 == 0)) % 256]) * 32 for k in at(c)]) for c, (m, _) in enumerate(grown)]
        message = b"".join(m for m, _ in grown)
        if depth == 2:
            yield "message in full" + tail, message.hex()
            yield "leaves of tree 1" + tail, b"".join(grown[1][1]).hex()
        yield "message" + tail, digest(message)
        yield "digits" + tail, str([x[0] for x in held])
        yield "paths" + tail, digest(b"".join(y for x in held for y in x[1]))
        for which, label in (("session", ("session-leaf", b"\2" * 64 + sid + bytes([3, 5]))), ("set-up", ("setup-leaf", sid + bytes([3, 5])))):
            u, tags = zip(*[sums(label, c, depth, leaves, 11) for c, (_, leaves) in enumerate(grown)])
            for x, list in (("u", u), ("tags", tags), ("keys", [sums(label, c, depth, x[2], 11, x[0]) for c, x in enumerate(held)])):
                yield f"{which}: {x} at places 0 and 10 of tree 1" + tail, pack([list[1][0], list[1][10]], 132).hex()
                yield f"{which}: {x} at 11 places" + tail, digest(pack(np.concatenate(list), 132))
    v = obj(pow(7, 100 + i, Q) for i in range(23))
    rows = encode(v)
    yield "row of residues 0 to 11 at the columns", pack(rows[0], 132).hex()
    yield "row of residues 12 to 22 and a zero", digest(pack(rows[1], 132))
    yield "residues 0 to 22 extended, columns 23 to 30", pack(EXTEND.dot(v)[23:] % Q, 132).hex()
    yield "their sum over the points", pack([TOTAL.dot(v) % Q], 132).hex()
    yield "residues 0 to 21 with the sum 5, columns 22 to 30", pack(complete(v[:22], 5)[22:], 132).hex()
    yield "hash of both rows, context abc", hash_sums(b"abc", 3, 5, rows).hex()
    d = Deal(1, 2, 3, 4, b"\1" * 32, b"\2" * 32)
    yield "a dealt store of a small form, party 1 of 4", digest(d.store(1))
    yield "its head", d.store(1)[:198].hex()
    yield "its empty list of marks", d.marks(1, 0).hex()
    yield "the list with party 3 marked", d.marks(1, 8).hex()
