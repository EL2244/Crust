"""The argument of a block: commitment, prover and verifier of J5, T2 and L8 on a layout given by its numbers.

J5 is section 5 of specs/glaze-joined.md, T2 section 2 of glaze-tossed.md and L8 section 8 of glaze-lasting.md. The order
of columns, overlaps and openings follows specs/reference/glaze_joined.py.
"""
from fractions import Fraction
from functools import cache
from math import isqrt

import mpmath as mp
import numpy as np

import draws
from rows import J
from glaze_joined import HIGH, LOW, PSI, SIZES, W17, Bits, P, Raw, el, get, le, need, num, put, split, string, weights

POINTS, SIGMA, BOUND, span = 5, 60 * 32 * 4101, 5251282789294080, lambda a, n: list(range(a, a + n))
array = lambda x: (np.array(x, dtype=object) % P).astype(np.int64)


# ---- arithmetic modulo P on arrays
def mul(a, b):
    a, b = np.asarray(a, np.int64), np.asarray(b, np.int64)
    return (a * b - (a * 1.0 * b / P).astype(np.int64) * P) % P


def dot(a, b):
    """A product of matrices, on halves of 22 bits whose sums are exact in floats."""
    out = 0
    for at in range(0, a.shape[1], 512):
        (x1, x0), (y1, y0) = (((v >> 22) * 1.0, (v & 2**22 - 1) * 1.0) for v in (a[:, at:at + 512], b[at:at + 512]))
        part = lambda x, y: (x @ y).astype(np.int64) % P
        out = (out + mul(part(x1, y1), 2**44 % P) + mul((part(x1, y0) + part(x0, y1)) % P, 2**22) + part(x0, y0)) % P
    return out


def powers(points, n):
    out = np.ones((n, len(points)), np.int64)
    for i in range(1, n):
        out[i] = mul(out[i - 1], points)
    return out


@cache
def through(n):
    """Takes values at 1, ..., n to coefficients."""
    whole, out = [1], []
    for j in range(1, n + 1):
        whole = [(a - j * b) % P for a, b in zip([0] + whole, whole + [0])]
    for i in range(1, n + 1):
        less = [1]
        for c in whole[-2:0:-1]:
            less.append((c + i * less[-1]) % P)
        out.append(mul(less[::-1], pow(J.ev(less[::-1], i), -1, P)))
    return np.array(out)


def fps(d, n):
    out = np.zeros(0, np.int64)
    while len(out) < n:
        b = np.frombuffer(d.read(6 * (n - len(out))), np.uint8).reshape(-1, 6).astype(np.int64)
        v = (b << 8 * np.arange(6)).sum(1) % 2**44
        out = np.append(out, v[v < P])
    return out


def wire(*fields):
    """One stream of bits from pairs of values and their width."""
    x = at = 0
    for v, bits in fields:
        v = [int(a) for a in (v if isinstance(v, bytes) else np.ravel(v))]
        x, at = x | num(put(v, bits)) << at, at + bits * len(v)
    return le(x, -(-at // 8))


# ---- entries and layouts
JOINED = dict(name="glaze-joined/", toss="glaze-tossed/", kappa=0, nu=128, pad=132, r=133, j2=134, phi=136, E=264, f=268, n1=269, top=270, j=271, a=272,
              mu=529, y=533, bits=603, shares=4, drawn=span(132, 471) + span(818, 15), count=434)
MERGE = dict(name="glaze-lasting/", toss="glaze-lasting/", kappa=0, pad=128, r=129, j2=130, phi=131, f=259, n1=260, top=261, j=262, E=263, mu=264, y=268,
             a=338, bits=595, key=810, shares=1, drawn=span(128, 467), count=1844)
for e in (JOINED, MERGE):
    e["leaf"] = span(e["a"], 257) + [e["j"], e["j2"]] + span(e["E"], e["shares"]) + span(e["mu"], 4)
    e["later"] = span(e["phi"], 128) + [e[x] for x in ("pad", "r", "f", "n1", "top")]


class Layout:
    def __init__(l, e, w, rows, layers, bits, positions, tests, held=None):
        """held lists the entry at each place."""
        l.e, l.w, l.rows, l.layers, l.bits, l.positions, l.tests, l.tossed = e, w, rows, layers, bits, positions, tests, bits == 13
        l.most = sum(2 * min(positions, 2**h) - min(positions, 2 ** (h + 1)) for h in range(bits))
        l.wide, l.deg, l.low, l.columns = w + POINTS, 3 * w + 2 * POINTS - 3, w - POINTS + 2, rows + 1 + 4 * POINTS
        l.nc, l.held = -(-l.columns // layers), np.array(held or range(w * rows))
        l.place = np.full(max(l.held) + 1, -1)
        l.place[l.held] = range(w * rows)
        l.tested, l.sent = l.nc + positions, POINTS * (l.deg + l.columns - POINTS + layers * positions)
        # the bits of the fields on the wire, less nodes
        first = (44 * (len(e["leaf"]) + 70 + 133) + 256 + 26 * 70 + 215 if e else 0) + 44 * l.sent + 32
        second = 44 * (tests * l.tested + positions * layers * w)
        l.first, l.second = (first, second) if l.tossed else (0, 384 + first + second + 32)

    @cache
    def points(l):
        p = np.arange(2**l.bits)
        root, at = pow(W17, 2 ** (17 - l.bits), P), p % 32 * 2 ** (l.bits - 5) + p // 32
        return mul(pow(7, 1000003, P), dot(powers([root], 128).T.reshape(1, -1).T, powers([pow(root, 128, P)], 2 ** (l.bits - 7)).T).T.ravel()[at])

    @cache
    def table(l): return powers(l.points(), l.tested)


def merged(w, rows):
    g = 6 * w - 131
    return span(0, 131) + span(262, g) + span(131, 131) + span(262 + g, w * rows - 262 - g)


PLAIN, KEY = Layout(JOINED, 17, 49, 2, 14, 21, 17), Layout(None, 17, 76, 3, 14, 21, 17)
TOSSED = Layout(JOINED, 15, 55, 4, 13, 10, 9, span(0, 135) + span(136, 690))
MERGED, MERGED_TOSSED = Layout(MERGE, 25, 84, 3, 14, 21, 17, merged(25, 84)), Layout(MERGE, 26, 81, 3, 13, 11, 12, merged(26, 81))


def gamma(l, early, ctx): return fps(Raw(l.e["toss"] + "coefficients", string(early) + string(ctx)), l.tests * l.layers * l.wide).reshape(l.tests, -1)
def own_gamma(l, ctx, root): return fps(J.R("degree-test", string(ctx), string(root)), l.tests * l.layers * l.wide).reshape(l.tests, -1)
def leaf_digest(l, ctx, a, salt, sent): return Raw(l.e["name"] + "leaf", string(ctx) + le(a, 8) + salt + el(sent)).read(48)
def first_string(l, ctx, block, binding, part): return Raw(l.e["toss"] + "first", string(ctx) + block + binding + part).read(48)


def positions(l, sid, b, view, secrets, j):
    words = get(Raw(l.e["toss"] + "positions", b"".join(map(string, (sid, le(b, 4), view, secrets, le(j, 2))))).read(104), 64, 13, None)
    first = list(dict.fromkeys(words))[:l.positions]
    need(len(first) == l.positions, "too few words")
    return sorted(first)


def hasher(name, head):
    """A 48-byte hash on a fixed head and further bytes."""
    start = Raw("glaze-joined/" + name, head).x
    if start is None:
        return lambda x: J.R(name, head, x).read(48)

    def one(x):
        h = start.copy()
        h.update(x)
        return h.digest(48)
    return one


def climb(l, places, known, sibling):
    """One pass to the root. sibling(height, place) gives each node that the known ones do not give."""
    for height in range(l.bits):
        at = dict(zip(places, known))
        places = sorted({p >> 1 for p in at})
        known = [J.tree_node(*[at[q] if q in at else sibling(height, q) for q in (2 * p, 2 * p + 1)]) for p in places]
    return known[0]


class Transcript(J.Transcript):
    def __init__(t, label, held=None):
        """A control passes a dictionary held, which keeps the challenges of the first run."""
        super().__init__(label)
        t.held = held

    def stream(t, tag):
        t.n += 1
        return Raw(t.label, (t.m if t.held is None else t.held.setdefault(t.n, t.m)) + string(b"challenge") + string(tag.encode()))

    def work(t, name, bits, counter=None):
        """Gives the counter, the least one for the prover, and the stream after its first four bytes."""
        seed = t.stream("work").read(64)
        if counter is None:
            one = hasher(name, seed)
            counter = next((c for c in range(2**24) if num(one(le(c, 8))[:4]) % 2**bits == 0), None)
            need(counter is not None, "no counter")
        d = J.R(name, seed, le(counter, 8))
        need(num(d.read(4)) % 2**bits == 0, "work")
        return counter, d


# ---- the constraints, as weights on entries and on products of two entries under each combination
class Sums:
    def __init__(s, g, size): s.g, s.one, s.two, s.right = g, np.zeros((POINTS, size), np.int64), [], np.zeros(POINTS, np.int64)
    def block(s, at, x): s.one[:, at:at + x.shape[1]] = (s.one[:, at:at + x.shape[1]] + x) % P
    def add(s, k, at, c=1): s.block(at, mul(s.g[:, k:k + 1], array(np.ravel([c]))))
    def const(s, k, c): s.right = (s.right - mul(s.g[:, k], c % P)) % P
    def times(s, k, p, o, c=1, count=1): s.two.append((span(p, count), span(o, count), mul(s.g[:, k:k + 1], array(np.ravel([c])) * np.ones(count, np.int64))))

    def bits(s, k, at, count):
        s.two.append((span(at, count), span(at, count), s.g[:, k:k + count]))
        s.block(at, -s.g[:, k:k + count] % P)


@cache
def roots():
    i = np.arange(256)
    there = np.array(PSI)[np.outer(i, 2 * i + 1) % 512]
    both = (there[:128, :128] + np.array(PSI)[-np.outer(i[:128], 2 * i[:128] + 1) % 512]) % P
    both[0] = 1
    return there, both  # psi^(t (2 j + 1)) by t and j; the weight of kappa_t in kappa^_j
W0, WT = weights(59048, 16), weights(728, 10)
hat = lambda kappa: dot(array([kappa]), roots()[1])[0]
key_bits = lambda kappa: split(kappa[0] + 29524, W0) + sum((split(v + 364, WT) for v in kappa[1:]), [])
ranges = lambda r: [weights(R or 2**n - 1, n) for n, R in ((17, 0), (63, 0), (13, 0), (13, 0), (17, 0), (17, 0), (22, 2 * r.N1), (20, 0), (33, 2 * r.slack))]


def on_key(s, at, x):
    """Adds x_t k_t for each t, with k_t on the bits from entry at on."""
    s.block(at, mul(x[:, :1], W0))
    s.block(at + 16, mul(x[:, 1:, None], WT).reshape(POINTS, -1))
    s.right = (s.right + mul(x[:, 0], 29524) + mul(x[:, 1:].sum(1) % P, 364)) % P


def turning(st):
    """c at the roots, and the map from f0 to phi^."""
    there = roots()[0]
    cz = dot(array([st["c"]]), there)[0]
    back = mul(cz[:128, None], there[:, 255:127:-1].T) + mul(cz[255:127:-1, None], there[:, :128].T)
    return cz, mul(back % P, pow(256, -1, P))


def system(l, st, G, z, d, g):
    e, r, s, (cz, T), late = l.e, st["row"], Sums(g, len(l.place)), turning(st), l.e is MERGE
    w, d, O = ranges(r), np.array(d), st["O"] % P
    at = np.cumsum([0] + [len(x) for x in w])

    def val(k, group, sign, by=None):
        by, flips = array(by or w[group]), d[at[group]:at[group + 1]]
        s.add(k, e["bits"] + at[group], sign * by * (1 - 2 * flips))
        s.const(k, sign * int(by @ flips))
    back = lambda count, i: [(u - st["shifts"][i]) % 32 for u in range(count)]
    s.bits(0, e["bits"], 215)
    s.times(215, e["a"], e["a"], count=257), val(215, 0, 1), s.const(215, -4101**2)
    val(216, 1, 1, [1] * 63), s.const(216, -1)
    s.add(217, e["top"]), val(217, 1, -1, [0] * 31 + [1] * 32)
    val(218, 1, 1, back(31, 0) + [0] * 32), s.add(218, e["top"], back(32, 0)[31]), s.add(218, e["j"], -1)
    val(219, 1, 1, [0] * 31 + back(32, 1)), s.times(219, e["j2"], e["top"], -1)
    s.add(220, e["r"]), val(220, 1, -1, LOW), val(220, 2, -1)
    val(221, 1, 1, HIGH), s.add(221, e["r"], -1), val(221, 3, -1)
    s.times(222, 0, 0, mul(mul(cz[:128], cz[255:127:-1]), pow(128, -1, P)), 128), s.times(222, e["pad"], e["pad"]), val(222, 4, 1), s.const(222, -r.b**2)
    s.add(223, e["pad"], 2), val(223, 4, -1), val(223, 5, -1)
    s.block(e["phi"], g[:, 224:352]), s.add(352, e["f"]), s.block(e["a"], -dot(np.hstack([dot(g[:, 224:352], T), g[:, 352:353]]), O) % P)
    s.times(353, 0, e["phi"], count=128), s.times(353, e["pad"], e["f"]), s.add(353, e["n1"], -2**20), val(353, 7, -1), s.const(353, 2**19)
    s.add(354, e["n1"]), val(354, 6, -1), s.const(354, r.N1)
    s.const(355, st["o"] - r.C + r.slack), s.add(355, e["E"] + st["a"] % e["shares"], -1), s.times(355, e["r"], e["n1"], r.m0), s.times(355, e["r"], e["r"], r.m1), val(355, 8, -1)
    for n, by in enumerate(np.array(st["lambda"], object).reshape(-1, 4).T):
        s.add(356 + n, e["mu"] + n), s.add(356 + n, e["E"], by), s.const(356 + n, -st["l"][n])
        if not late:
            s.add(360 + n, e["nu"] + n), s.add(360 + n, 0, st["upsilon"][n]), s.const(360 + n, -st["t"][n])
    k = 360 if late else 364
    s.block(e["y"], g[:, k:k + 70]), s.block(e["a"], dot(g[:, k:k + 70], G % P))
    s.right = (s.right + dot(g[:, k:k + 70], array([z]).T)[:, 0]) % P
    if late:
        s.block(0, g[:, 430:558]), on_key(s, e["key"], -dot(g[:, 430:558], roots()[1].T) % P), s.bits(558, e["key"], 1286)
    return s


def key_system(upsilon, tie, g):
    s = Sums(g, 1292)
    s.bits(0, 4, 1286), s.block(0, g[:, 1286:]), on_key(s, 4, dot(dot(g[:, 1286:], array(upsilon)), roots()[1].T))
    for n in range(4):
        s.const(1286 + n, -tie[n])
    return s


def weighed(l, s, rows, points):
    """The weighted sum of rows and products at these points, for each combination. rows holds the values of each row there."""
    L = dot(through(l.w), powers(points, l.w))
    one = s.one[:, l.held].reshape(POINTS, l.rows, l.w)
    p, o = (l.place[np.concatenate([x[i] for x in s.two])] for i in (0, 1))
    assert (p % l.w == o % l.w).all() and min(p.min(), o.min()) >= 0
    pairs, which = np.unique(np.array([p // l.w, o // l.w]), axis=1, return_inverse=True)
    two = np.zeros((POINTS, pairs.shape[1], l.w), np.int64)
    np.add.at(two, (slice(None), which, p % l.w), np.hstack([x[2] for x in s.two]))
    over = lambda x, values: mul(dot(x.reshape(-1, l.w) % P, L).reshape(POINTS, -1, len(points)), values).sum(1) % P
    return (over(one, rows) + over(two, mul(rows[pairs[0]], rows[pairs[1]]))) % P, pairs.T


def moved(l, sent):
    """The polynomials of the differences, by row."""
    x = np.zeros(len(l.place), np.int64)
    for entries, values in sent:
        x[entries] = values
    return dot(x[l.held].reshape(l.rows, l.w), through(l.wide)[:l.w])


def statement(l, st, block, leaf, salt, held=None):
    r, t = st["row"], Transcript(l.e["name"] + "proof", held)
    need(0 < r.m0 < 2**7 and 0 <= r.m1 < 2**11 and 0 < r.b <= 45200 and abs(r.C) < 2**40 and 0 < r.slack < 2**32 and 0 < r.N1 <= 1120700, "the row")
    need(max(st["shifts"]) < 32 and set(st["c"]) <= {-1, 0, 1}, "the statement")
    t.bytes("context", st["ctx"]), t.bytes("block", block), t.bytes("binding", st["binding"]), t.number("attempt", st["a"])
    t.fps("row", [r.m0, r.m1, r.b, r.C, r.slack, r.N1]), t.bytes("challenge", bytes(int(v) % 256 for v in st["c"]))
    t.bytes("rotation", st["O"].astype("<i2").tobytes()), t.bytes("shifts", bytes(st["shifts"]))
    if l.e is MERGE:
        t.fps("lambda", st["lambda"])
    else:
        for j in range(4):
            t.fps("lambda", st["lambda"][j]), t.fps("upsilon", st["upsilon"][j])
        t.fps("tie", st["t"])
    t.fps("score", [st["o"]]), t.fps("link", st["l"]), t.fps("leaf", leaf.tolist()), t.bytes("salt", salt)
    return t


def matrix(d):
    out = []
    for _ in range(70):
        w = np.frombuffer(d.read(4 * 257), "<u4").astype(np.int64)
        for i in np.flatnonzero(w >> 1 >= 2147483548):
            while w[i] >> 1 >= 2147483548:
                w[i] = num(d.read(4))
        out.append(np.searchsorted(SIZES, w >> 1, "right") * (1 - 2 * (w & 1)))
    return np.array(out)


def witness(st, kappa, held, radius):
    """The values after the test, and the bits."""
    r, (j, j2), whole = st["row"], ((held[x] + s) % 32 for x, s in zip(("j", "j2"), st["shifts"])), list(kappa) + [0] + [-v for v in kappa[:0:-1]]
    shell, kc, f = j if j < 31 else 31 + j2, J.mul(whole, st["c"]), st["O"] @ np.array(held["a"])
    room = r.b**2 - int(kc @ kc)
    need(room >= 0, "the pad")
    pad = isqrt(room)
    n1, n0 = divmod(int(kc @ f[:256]) + pad * int(f[256]) + 2**19, 2**20)
    slack = (st["o"] - held["E"][st["a"] % len(held["E"])] - r.C + r.m0 * radius * n1 + r.m1 * radius**2 + r.slack) % P
    values = 4101**2 - int(np.dot(held["a"], held["a"])), None, radius - LOW[shell], HIGH[shell] - radius, room - pad**2, 2 * pad - room + pad**2, n1 + r.N1, n0, slack
    bits = sum(([int(s == shell) for s in range(63)] if v is None else split(v, w) for v, w in zip(values, ranges(r))), [])
    return np.append(dot(turning(st)[1], array([f[:256]]).T), array([pad, radius, f[256], n1, int(j == 31)])), np.array(bits)


class Block:
    def __init__(b, l, ctx, seed, kappa, nu=None):
        b.l, b.ctx, b.seed, b.kappa, d = l, ctx, seed, [int(v) for v in kappa], J.R("block-coins", string(ctx), string(seed))
        if l is KEY:
            u = np.concatenate([nu, key_bits(b.kappa), fps(d, 2)])
        else:
            e, masks = l.e, get(d.read(27), 216, 1, None)[:215]
            u = np.zeros(max(len(l.place), e["drawn"][-1] + 1), np.int64)
            u[:128], u[e["bits"]:e["bits"] + 215], u[e["drawn"]] = hat(b.kappa), masks, fps(d, len(e["drawn"]))
            if e is MERGE:
                u[e["key"]:] = np.append(key_bits(b.kappa), fps(d, len(u) - 2096))
            else:
                u[e["nu"]:e["nu"] + 4] = nu
        blind, n, w = fps(d, l.wide), POINTS, l.w
        b.u, b.rows = u, dot(np.hstack([u[l.held].reshape(l.rows, w), fps(d, n * l.rows).reshape(-1, n)]), through(l.wide))
        b.masks = fps(d, n * (l.deg + 1)).reshape(n, -1)
        b.masks[:, 0] = (b.masks[:, 0] - mul(dot(b.masks, powers(span(1, w), l.deg + 1)).sum(1) % P, pow(w, -1, P))) % P
        four, over = np.zeros((n, 4, l.wide), np.int64), fps(d, 3 * n * n).reshape(n, 3, n)
        four[:, :3, :w], four[:, 3, l.low:] = b.masks[:, :3 * w].reshape(n, 3, w), b.masks[:, 3 * w:]
        four[:, :3, w:] += over
        four[:, 1:3, :n] -= over[:, :2]
        four[:, 3, l.low:l.low + n] -= over[:, 2]
        b.columns = np.vstack([blind, b.rows, four.reshape(-1, l.wide) % P, np.zeros((l.nc * l.layers - l.columns, l.wide), np.int64)])
        b.random = fps(d, l.layers * l.wide * l.positions).reshape(-1, l.positions)
        by_row = b.columns.reshape(l.layers, l.nc, l.wide).transpose(0, 2, 1).reshape(-1, l.nc)
        b.lines = np.vstack([dot(np.hstack([by_row, b.random]), through(l.tested)), fps(d, l.tests * l.tested).reshape(l.tests, -1)])
        levels = b.tree()[1]
        b.root, b.cap = levels[-1][0], b"".join(levels[5])

    def __getstate__(b): return {**b.__dict__, "l": next(k for k, v in globals().items() if v is b.l)}
    def __setstate__(b, state): b.__dict__.update(state, l=globals()[state["l"]])

    def tree(b):
        values, leaf, node = dot(b.lines, b.l.table()).T.copy(), hasher("tree-leaf", J.padded(b.ctx)), hasher("tree-node", b"")
        levels = [[leaf(le(p, 4) + v.tobytes()) for p, v in enumerate(values.astype("<u8"))]]
        while len(levels[-1]) > 1:
            levels.append([node(x + y) for x, y in zip(levels[-1][::2], levels[-1][1::2])])
        return values, levels

    def tested(b, coefficients=None):
        g = own_gamma(b.l, b.ctx, b.root) if coefficients is None else coefficients
        b.test = (dot(g, b.lines[:-b.l.tests]) + b.lines[-b.l.tests:]) % P
        b.digest = J.block_digest(b.ctx, b.root, b.test.ravel().tolist())
        return b.digest

    def masked(b, a, held):
        values = array([*held["a"], held["j"], held["j2"], *held["E"], *held["mu"]])
        return (values - b.u[b.l.e["leaf"]]) % P, Raw(b.l.e["name"] + "leaf-salt", string(b.ctx) + string(b.seed) + string(le(a, 8))).read(32)

    def leaf(b, a, held):
        sent, salt = b.masked(a, held)
        return leaf_digest(b.l, b.ctx, a, salt, sent.tolist())

    def combine(b, t, system, count, sent):
        """Steps 4 to 6 from the combinations. Gives the fields from Q to the masked values."""
        l, n = b.l, POINTS
        s = system(fps(t.stream("combinations"), n * count).reshape(n, count))
        at = span(1, l.deg + 1)
        total = weighed(l, s, dot((b.rows + moved(l, sent)) % P, powers(at, l.wide)), at)[0]
        need(all(total[:, :l.w].sum(1) % P == s.right), "a constraint")
        Q = ((dot(total, through(l.deg + 1)) + b.masks) % P)[:, 1:]
        for x in Q:
            t.fps("polynomial", x.tolist())
        counter, d = t.work("points", 8)
        at = powers(J.distinct(n, lambda: v if (v := d.fp()) >= 2**20 else None), l.wide)
        values = dot(b.columns[:l.columns], at).T
        masked = dot(at.T, b.random.reshape(l.layers, l.wide, -1).transpose(1, 0, 2).reshape(l.wide, -1))
        t.number("counter", counter), t.fps("values", values.ravel().tolist()), t.fps("masked values", masked.ravel().tolist())
        return (Q, 44), ([counter], 32), (np.delete(values, range(l.rows + 1, l.columns, 4), 1), 44), (masked, 44)

    def opened(b, places):
        (values, levels), nodes, l = b.tree(), [], b.l
        climb(l, places, [levels[0][p] for p in places], lambda h, p: nodes.append(levels[h][p]) or nodes[-1])
        return (values[places, :-l.tests].reshape(-1, l.layers, l.wide)[:, :, :l.w], 44), (b"".join(nodes), 8)

    def finish(b, t):
        counter, d = t.work("positions", 14)
        return ([counter], 32), *b.opened(sorted(J.distinct(b.l.positions, lambda: num(d.read(4)) % 2**14)))

    def second(b, places): return wire((b.test, 44), *b.opened(places))

    def prove(b, st, held, radius, fresh):
        l, e, a = b.l, b.l.e, np.array(held["a"])
        (later, bits), (leaf, salt) = witness(st, b.kappa, held, radius), b.masked(st["a"], held)
        t = statement(l, st, b.digest, leaf, salt)
        d, before = Raw(e["name"] + "trials", b"".join(map(string, (b.ctx, le(st["a"], 8), b.seed, fresh)))), t.m
        for _ in range(2**12):
            y, t.m = np.array(draws.short(d, SIGMA, 70)), before
            masked = (y - b.u[e["y"]:e["y"] + 70]) % P
            t.fps("masked y", masked.tolist())
            G = matrix(t.stream("matrix"))
            z = y + G @ a
            with mp.workprec(200):
                lg = int(mp.floor(2**100 * ((int(z @ z) - int(y @ y)) / (2 * SIGMA**2 * mp.ln(2)) + mp.log(6.5, 2))))
            if draws.coin(d, Fraction(max(0, lg), 2**100)) and z @ z <= BOUND and abs(z).max() <= 4 * SIGMA:
                break
        else:
            need(False, "no trial was kept")
        later, flips = (later - b.u[e["later"]]) % P, bits ^ b.u[e["bits"]:e["bits"] + 215]
        t.fps("z", z.tolist()), t.fps("later", later.tolist()), t.bytes("bits", bytes(flips.tolist()))
        sent = (e["leaf"], leaf), (span(e["y"], 70), masked), (e["later"], later)
        fields = (leaf, 44), (salt, 8), (masked, 44), (z + 2**25, 26), (later, 44), (flips, 1)
        fields += b.combine(t, lambda g: system(l, st, G, z, flips, g), e["count"], sent)
        if l.tossed:
            return wire(*fields), first_string(l, b.ctx, b.digest, st["binding"], wire(*fields))
        return wire((b.root, 8), (b.test, 44), *fields, *b.finish(t))

    def prove_key(b, binding, upsilon, tie):
        t = key_statement(b.ctx, b.digest, binding, upsilon, tie)
        fields = b.combine(t, lambda g: key_system(upsilon, tie, g), 1290, ())
        return wire((b.root, 8), (b.test, 44), *fields, *b.finish(t)).ljust(J.LV.key, b"\0")


def key_statement(ctx, block, binding, upsilon, tie, held=None):
    t = Transcript("glaze-joined/key-proof", held)
    t.bytes("context", ctx), t.bytes("block", block), t.bytes("binding", binding)
    for row in upsilon:
        t.fps("upsilon", row)
    t.fps("tie", tie)
    return t


def check(l, t, w, w2, ctx, root, test, g, places, system, count, sent):
    """The verifier from the combinations on. w reads up to the masked values, and w2 the rest."""
    n, take = POINTS, lambda w, *shape: np.array(w.fps(int(np.prod(shape))), np.int64).reshape(shape)
    s, Q = system(fps(t.stream("combinations"), n * count).reshape(n, count)), take(w, n, l.deg)
    for x in Q:
        t.fps("polynomial", x.tolist())
    counter, d = t.work("points", 8, w.take(1, 32)[0])
    points = J.distinct(n, lambda: v if (v := d.fp()) >= 2**20 else None)
    given, masked, at = take(w, n, l.columns - n), take(w, n, l.layers, l.positions), powers(points, l.deg + 1)
    constant = mul((s.right - dot(Q, powers(span(1, l.w), l.deg + 1)[1:]).sum(1)) % P, pow(l.w, -1, P))
    mask = dot(Q, at[1:]) + constant[:, None] - weighed(l, s, (given[:, 1:l.rows + 1].T + dot(moved(l, sent), at[:l.wide])) % P, points)[0]
    three = given[:, l.rows + 1:].reshape(n, n, 3)
    four = np.dstack([(mask.T - mul(three, at[[l.w, 2 * l.w, 3 * l.w - l.low]].T[:, None]).sum(2)) % P, three])
    values = np.hstack([given[:, :l.rows + 1], four.reshape(n, -1)])
    t.number("counter", counter), t.fps("values", values.ravel().tolist()), t.fps("masked values", masked.ravel().tolist())
    if places is None:
        d = t.work("positions", 14, w.take(1, 32)[0])[1]
        places = sorted(J.distinct(l.positions, lambda: num(d.read(4)) % 2**14))
    else:
        w.end()
    top, x = take(w2, l.positions, l.layers, l.w), powers(l.points()[places], l.tested)
    values = np.hstack([values, np.zeros((n, l.nc * l.layers - l.columns), np.int64)]).reshape(n, l.layers, l.nc)
    sides = dot(dot(np.dstack([values, masked]).reshape(-1, l.tested), through(l.tested)), x).reshape(n, l.layers, -1).transpose(2, 1, 0)
    sides = (sides.reshape(-1, n) - dot(top.reshape(-1, l.w), at[:l.w])) % P
    rows = np.hstack([top.reshape(-1, l.w), dot(sides, array(J.solve(at[l.w:l.wide].tolist())))]).reshape(l.positions, -1)
    masks = (dot(test, x).T - dot(rows, g.T)) % P
    leaves = [J.tree_leaf(ctx, p, v.astype("<u8").tobytes()) for p, v in zip(places, np.hstack([rows, masks]))]
    need(climb(l, places, leaves, lambda *_: w2.bytes(48)) == root, "the opening misses the root")


def verify(l, st, proof, root=None, g=None, places=None, held=None):
    """Gives the block digest and the leaf digest, and on a tossed layout the string m."""
    e, ctx, cut = l.e, st["ctx"], -(-l.first // 8)
    need(len(proof) <= cut + -(-(l.second + 384 * l.most) // 8), "length")
    w = w2 = Bits(proof[cut:])
    if l.tossed:
        w = Bits(proof[:cut])
    else:
        root = w.bytes(48)
        g = own_gamma(l, ctx, root)
    test, leaf, salt, masked = (np.array(x) for x in (w2.fps(l.tests * l.tested), w.fps(len(e["leaf"])), w.take(32, 8), w.fps(70)))
    z, later, flips, salt = np.array(w.take(70, 26)) - 2**25, np.array(w.fps(133)), w.take(215, 1), bytes(salt.tolist())
    need(z @ z <= BOUND, "z is too long")
    block = J.block_digest(ctx, root, test.tolist())
    t = statement(l, st, block, leaf, salt, held)
    t.fps("masked y", masked.tolist())
    G = matrix(t.stream("matrix"))
    t.fps("z", z.tolist()), t.fps("later", later.tolist()), t.bytes("bits", bytes(flips))
    sent = (e["leaf"], leaf), (span(e["y"], 70), masked), (e["later"], later)
    check(l, t, w, w2, ctx, root, test.reshape(l.tests, -1), g, places, lambda g: system(l, st, G, z, flips, g), e["count"], sent)
    w2.end()
    return (block, leaf_digest(l, ctx, st["a"], salt, leaf.tolist())) + (first_string(l, ctx, block, st["binding"], proof[:cut]),) * l.tossed


def verify_key(ctx, binding, upsilon, tie, proof, held=None):
    need(len(proof) == J.LV.key, "length")
    w = Bits(proof)
    root, test = w.bytes(48), w.fps(KEY.tests * KEY.tested)
    block = J.block_digest(ctx, root, test)
    t = key_statement(ctx, block, binding, upsilon, tie, held)
    check(KEY, t, w, w, ctx, root, np.array(test).reshape(KEY.tests, -1), own_gamma(KEY, ctx, root), None, lambda g: key_system(upsilon, tie, g), 1290, ())
    w.end(8 * len(proof))
    return block
