"""Keys and samples of the set-up, and the store (section 5)."""
import importlib.util

from arrays import *
from columns import grow, name, puncture

spec = importlib.util.spec_from_file_location("one_sample", os.path.join(HERE, "..", "..", "lasting-samples", "reference", "check.py"))
X = importlib.util.module_from_spec(spec)
spec.loader.exec_module(X)
Q2, S = X.Q2, hashed("glaze-samples")
wide = lambda raw: obj(num(raw[at:at + 48]) % Q2 for at in range(0, 192, 48))
cut = lambda raw, size: [raw[at:at + size] for at in range(0, len(raw), size)]


class Form:
    """The bytes of a form, with the chain of a leaf and the bits of a difference and of a long key."""

    def __init__(f, head, leaf=X.LEAF, gap=14, long=24):
        f.bytes, f.n, f.rank, f.depths, f.leaf, f.gap, f.long = bytes(head), N * head[1], head[2], head[3:5], leaf, gap, long
        f.own, f.transfers = N * f.rank, 20 * sum(f.depths)
        f.trees, f.each, f.head = 20 * (64 * sum(f.depths) + 256), f.own * gap // 8 + 88, f.bytes

    def join(f, x): return 2 ** f.depths[1] * x[:20] + x[20:]
    def fits(f, x, bits): return all(-2 ** (bits - 1) <= v < 2 ** (bits - 1) for v in np.ravel(x))

    def each_tree(f, sid, j, h):
        """Fields, column, depth, transfers and the number of leaf 0."""
        for use, depth, first in ((0, f.depths[0], 0), (3, f.depths[1], 20 * f.depths[0])):
            for c in range(20):
                yield sid + bytes([j, h, use]), c, depth, range(first + depth * c, first + depth * c + depth), 0 if use else -2 ** (depth - 1)

    def leaves(f, tf, c, depth, leaves):
        """The vector and the four residues of each leaf, with zeros at a missing one."""
        w, stream = np.array(weights(f.leaf)), turbo("glaze-samples/tree-leaf", tf)
        raw = [stream(num(name(c, depth, x)), v).read(192 + 16 * len(w) * f.own) if v else None for x, v in enumerate(leaves)]
        r = np.array([GAUSS(b[192:]).reshape(-1, len(w)).dot(w) if b else np.zeros(f.own, np.int64) for b in raw])
        return r.astype(object), np.array([wide(b) if b else obj([0] * 4) for b in raw])


class Side:
    """Tags or keys: by tree on the own secret and on mask values, long ones, and the table by column and place."""

    def __init__(s, trees, masks, long, table): s.trees, s.masks, s.long, s.table = trees, masks, long, table


class Own:
    """The values of prover j, their samples and the mask values. sids are those of the set-up and of the run."""

    def __init__(o, form, sids, j, draws, secret, values):
        o.form, o.sids, o.j, o.draws, o.secret, o.values, o.mask = form, sids, j, draws, secret, values, wide(draws.bytes("mask", 0, 192))
        top, o.rs = X.commit(Q, inner(form, sids, j, len(values), secret), values, draws.chain("er", 0, X.ERROR, len(values)))
        o.samples = pack(top, 148)

    def commit(o, h, both):
        """Trees, differences, counters and tags toward h, on both strings of each transfer."""
        f, roots, trees, gaps, tags, masks = o.form, cut(o.draws.bytes("root", h, 1280), 32), b"", b"", [], []
        for root, (tf, c, depth, at, low) in zip(roots, f.each_tree(o.sids[1], o.j, h)):
            message, leaves = grow(tf, c, root, depth, [both[x] for x in at])
            (r, m), numbers = f.leaves(tf, c, depth, leaves), obj(range(low, low + len(leaves)))
            trees, gaps = trees + message, gaps + pack(o.secret - r.sum(0) + 2 ** (f.gap - 1), f.gap) + pack((o.mask - m.sum(0)) % Q2, 176)
            tags, masks = tags + [numbers.dot(r)], masks + [numbers.dot(m) % Q2]
        long = f.join(np.array(tags))
        assert f.fits(long, f.long)
        dithers = np.array([o.draws.chain("dt", 20 * h + c, X.DITHER, len(o.values)) for c in range(20)])
        counters, table = X.tagged(Q, inner(f, o.sids, o.j, len(o.values), long) + dithers, o.rs)
        return trees, gaps, X.unary(counters), Side(np.array(tags), np.array(masks), long, table)


def inner(form, sids, j, places, x): return X.inner((j, 0, 0), form.rank, range(places), x, sids[0] + sids[1])


def counted(raw, count):
    bits = format(num(raw), "b").zfill(8 * len(raw))[::-1].split("0")
    out = [len(x) for x in bits[:count]]
    assert X.unary(out) == raw and max(out) < 256
    return out


def hold(f, sids, j, h, choices, picked, trees, gaps, samples, counters, places):
    """The numbers of the missing leaves, the digits and the keys of verifier h on prover j."""
    numbers, keys, masks, at = [], [], [], 0
    for gap, (tf, c, depth, of, low) in zip(cut(gaps, f.each), f.each_tree(sids[1], j, h)):
        hole, _, leaves = puncture(tf, c, trees[at:at + 64 * depth + 128], depth, [choices[x] for x in of], [picked[x] for x in of])
        (r, m), by, at = f.leaves(tf, c, depth, leaves), hole - obj(range(len(leaves))), at + 64 * depth + 128
        on = unpack(gap[-88:], 176, 4)
        assert max(on) < Q2
        numbers.append(hole + low)
        keys.append(by.dot(r) + numbers[-1] * (unpack(gap[:-88], f.gap, f.own) - 2 ** (f.gap - 1)))
        masks.append((by.dot(m) + numbers[-1] * on) % Q2)
    long, digits = f.join(np.array(keys)), f.join(obj(numbers))
    assert f.fits(long, f.long)
    table = X.keyed(Q, digits, inner(f, sids, j, places, long), unpack(samples, 148, places), counted(counters, 20 * -(-places // 28)))
    return obj(numbers), digits, Side(np.array(keys), np.array(masks), long, table)


class Lanes:
    """Four lanes on the own secret and two on the places, whose last two hold the masks."""

    def __init__(l, form, s, places):
        l.own = draw(s, 4 * form.own, Q2).reshape(4, -1)
        l.on = np.hstack([draw(s, 2 * (places - 2), Q).reshape(2, -1), np.eye(2, dtype=int).astype(object)])

    def open(l, own): return (l.own.dot(own.secret) + own.mask) % Q2, l.on.dot(own.values) % Q
    def over(l, side): return (side.trees.dot(l.own.T) + side.masks) % Q2, side.table.dot(l.on.T) % Q
    def sums(l, tags): return pack(l.over(tags)[0], 176) + pack(l.over(tags)[1], 132)

    def due(l, held, first, second):
        (numbers, digits, keys), (a, b) = held, l.over(held[2])
        return pack((np.outer(numbers, first) - a) % Q2, 176) + pack((b - np.outer(digits, second)) % Q, 132)


summed = lambda context, j, h, message, sums: S("sums", context, bytes([j, h]), message, sums).read(64)


class Base:
    """The base of one party. digest is that after round 11, and tied the share of sk. Partners are places."""

    def keep(b, listed): b.samples = listed
    def more(b, h, both): return b""
    def less(b, j, choices, picked, rest): return rest

    def commit(b, h, both):
        """The two bytes before the link, and the message of step 6 toward place h."""
        trees, gaps, counters, b.tags[h] = b.own.commit(h, both)
        return le(len(counters), 2), trees + b.more(h, both) + gaps + counters

    def hold(b, j, choices, picked, message):
        f = b.form
        rest = b.less(j, choices, picked, message[f.trees:])
        b.held[j] = hold(f, (b.sid, b.sid), j, b.place, choices, picked, message[:f.trees], rest[:40 * f.each], b.samples[j], rest[40 * f.each:], b.places)

    def store(b, g, n, name, share):
        """Store and marks."""
        part = lambda side: pack(side.long % 2**24, 24) + pack(X.join_q(side.table)[:b.form.n], 132)
        out = b.form.bytes + g + bytes([b.pairs.i, b.plan.t, n]) + name + b.sid + pack(share, 132) + pack(b.own.secret + 256, 16)
        for j in b.others:
            out += part(b.tags[j]) + pack(b.held[j][1] + 2 ** (sum(b.form.depths) - 1), 16) + part(b.held[j][2])
        return out + X.tag("store", b.pairs.own, out), bytes(4) + X.tag("marks", b.pairs.own, name + bytes([b.pairs.i]) + bytes(4))
