"""Parts for silent_squares_inputs.py: fields, tagged values, trees for tags and the hash form, at a small size modulo the real q."""
import functools
import hashlib

import numpy as np

from _inputs_kit import H, flow

q, G, q2 = 8380417, 10, 12289      # 10 generates the units modulo q, so X^2 - 10 and X^4 - 10 have no factor
A64 = lambda x: np.asarray(x, np.int64) % q
inv = lambda a: pow(int(a) % q, -1, q)
mm = lambda a, b: A64(a) @ A64(b) % q


def kmul(a, b):
    """Products in F_q[X]/(X^s - 10), on the last axis."""
    s = a.shape[-1]
    out = np.zeros(np.broadcast_shapes(a.shape, b.shape), np.int64)
    for i in range(s):
        for j in range(s):
            out[..., (i + j) % s] += a[..., i] * b[..., j] % q * (G if i + j >= s else 1)
    return out % q


def one(s): return np.eye(s, dtype=np.int64)[0]
def mulmat(a): return kmul(np.eye(len(a), dtype=np.int64), a).T      # the matrix of x -> a x


def kpow(a, e):
    out = one(len(a))
    for bit in bin(e)[2:]:
        out = kmul(out, out)
        out = kmul(out, a) if bit == "1" else out
    return out


def kinv(a): return kpow(a, q ** len(a) - 2)


def powers(r, count):
    out = [one(len(r))]
    for _ in range(count - 1):
        out.append(kmul(out[-1], r))
    return np.array(out)


def solve(M, y=None):
    """Row reduction modulo q. With y: one solution of M x = y, or None. With no y: a basis of the kernel."""
    M = np.concatenate([A64(M), A64(y).reshape(len(M), -1)], 1) if y is not None else A64(M).copy()
    cols, piv, r = M.shape[1] - (0 if y is None else A64(y).reshape(len(M), -1).shape[1]), [], 0
    for c in range(cols):
        at = [i for i in range(r, len(M)) if M[i, c]]
        if at:
            M[[r, at[0]]] = M[[at[0], r]]
            M[r] = M[r] * inv(M[r, c]) % q
            f = M[:, c].copy()
            f[r] = 0
            M = (M - f[:, None] * M[r] % q) % q
            piv.append(c)
            r += 1
    if y is None:
        free = [c for c in range(cols) if c not in piv]
        out = np.zeros((len(free), cols), np.int64)
        for i, c in enumerate(free):
            out[i, c] = 1
            out[i, piv] = -M[:r, c] % q
        return out
    if M[r:, cols:].any():
        return None
    x = np.zeros((cols, M.shape[1] - cols), np.int64)
    x[piv] = M[:r, cols:]
    return x.reshape((cols,) + np.shape(y)[1:])


@functools.cache
def vander(points, degree): return np.array([[pow(x, e, q) for e in range(degree)] for x in points], np.int64)
@functools.cache
def interpolate(points): return solve(vander(points, len(points)), np.eye(len(points), dtype=np.int64))
def square_root(g): return min(r := _root(int(g)), q - r)
def is_square(g): return pow(int(g), (q - 1) // 2, q) in (0, 1)


def _root(g):
    s, d = 13, (q - 1) >> 13
    c, t, r = pow(G, d, q), pow(g, d, q), pow(g, (d + 1) // 2, q)
    while t != 1:
        i = next(i for i in range(1, s) if pow(t, 1 << i, q) == 1)
        b = pow(c, 1 << (s - i - 1), q)
        s, c, t, r = i, b * b % q, t * b * b % q, r * b % q
    return r


def draw(seed, *shape):
    """Field elements from a string."""
    count = int(np.prod(shape))
    return (np.frombuffer(hashlib.shake_256(seed).digest(8 * count), np.uint64) % np.uint64(q)).astype(np.int64).reshape(shape)


class Auth:
    """A vector of shared values at one party: its share x, its tags M toward each partner, its keys K for each partner, and the public part c."""

    def __init__(a, x, M, K, c=None): a.x, a.M, a.K, a.c = A64(x), M, K, np.zeros(len(x), np.int64) if c is None else A64(c)
    def _map(a, f, g): return Auth(f(a.x), {h: g(v) for h, v in a.M.items()}, {h: g(v) for h, v in a.K.items()}, f(a.c))
    def __len__(a): return len(a.x)
    def __getitem__(a, i): i = np.atleast_1d(np.arange(len(a))[i]); return a._map(lambda v: v[i], lambda v: v[i])
    def lin(a, W): return a._map(lambda v: mm(W, v), lambda v: mm(W, v))
    def __mul__(a, k): k = A64(k); return a._map(lambda v: v * k % q, lambda v: v * np.reshape(k, (-1, 1)) % q)
    def __neg__(a): return a * -1
    def __sub__(a, b): return a + (-b if isinstance(b, Auth) else -A64(b))

    def __add__(a, b):
        if not isinstance(b, Auth):
            return Auth(a.x, a.M, a.K, a.c + A64(b))
        return Auth(a.x + b.x, {h: (v + b.M[h]) % q for h, v in a.M.items()}, {h: (v + b.K[h]) % q for h, v in a.K.items()}, a.c + b.c)

    @staticmethod
    def cat(parts): return Auth(np.concatenate([p.x for p in parts]), *({h: np.concatenate([getattr(p, f)[h] for p in parts]) for h in parts[0].M} for f in "MK"), np.concatenate([p.c for p in parts]))


def tagged(key, K, x): return (K + A64(x)[:, None] * key) % q      # the tags that the holder of key and K expects on x


DEPTH = 6
def node(tw, x): return int.from_bytes(hashlib.shake_256(tw + x.to_bytes(16, "big")).digest(16), "big")
def leaf(tw, x): return np.array(divmod(node(tw + b"leaf", x) % q ** 2, q), np.int64)
def xors(xs): return functools.reduce(int.__xor__, xs, 0)


def alive(level, used): return -(-used >> (DEPTH - level))      # the nodes of a level that lie above a leaf in use


def grow(tw, offset, K, used, whole, keytag):
    """The builder of a tree for tags. K holds its strings of the transfers. Gives its leaves, with the padding on whole levels, and its message."""
    nodes, words = [K[0], K[0] ^ offset], []
    for l in range(2, DEPTH):
        left = [node(tw(l), x) for x in nodes]
        nodes = [y for x, h in zip(nodes, left) for y in (h, x ^ h)][:None if whole else alive(l, used)]
        words.append(K[l - 1] ^ xors(nodes[0::2]) if whole else (K[l - 1] ^ xors(nodes[0::2]), K[l - 1] ^ offset ^ xors(nodes[1::2])))      # a cut level needs two words
    leaves = np.array([leaf(tw(DEPTH), x ^ b) for x in nodes for b in (0, 1)])
    last = [(leaf(tw("transfer"), K[-1] ^ b * offset) + leaves[b::2].sum(0)) % q for b in (0, 1)]
    return leaves, dict(words=words, last=np.array(last), fix=(keytag - leaves[:None if whole != "no fix" else used].sum(0)) % q)


def unfold(tw, place, M, msg, used, whole, tag):
    """The owner of a point learns all leaves but one, and forms its tags. Also gives the nodes that it holds, level by level."""
    bits = [place >> (DEPTH - l) & 1 for l in range(1, DEPTH + 1)]
    nodes, seen = {1 - bits[0]: M[0]}, []
    for l in range(2, DEPTH):
        seen.append(nodes)
        nodes = {2 * i + b: y for i, x in nodes.items() for h in [node(tw(l), x)] for b, y in ((0, h), (1, x ^ h)) if whole or 2 * i + b < alive(l, used)}
        at = (place >> (DEPTH - l)) ^ 1
        if whole or at < alive(l, used):
            nodes[at] = (msg["words"][l - 2] if whole else msg["words"][l - 2][at % 2]) ^ M[l - 1] ^ xors(x for i, x in nodes.items() if i % 2 == at % 2)
    seen.append(nodes)
    leaves = np.zeros((2 ** DEPTH, 2), np.int64)
    for i, x in nodes.items():
        leaves[2 * i], leaves[2 * i + 1] = leaf(tw(DEPTH), x), leaf(tw(DEPTH), x ^ 1)
    side = 1 - bits[-1]
    leaves[place ^ 1] = (msg["last"][side] - leaf(tw("transfer"), M[-1]) - leaves[side::2].sum(0)) % q
    leaves[place] = (tag - msg["fix"] - leaves[:None if whole != "no fix" else used].sum(0)) % q
    return leaves, seen


RUN, OPEN, RUNS = 56, 6, 3
ROW = RUN + OPEN
DATA, COLS = tuple(range(1, ROW + 1)), tuple(range(ROW + 1, 5 * ROW + 1))
def at_columns(row): return mm(vander(COLS, len(row)), row)      # rows travel as coefficients
def at_data(row): return mm(vander(DATA[:RUN], len(row)), row)


def merkle(leaves):
    levels = [list(leaves) + [b""] * (256 - len(leaves))]
    while len(levels[-1]) > 1:
        levels.append([H("node", a, b) for a, b in zip(levels[-1][0::2], levels[-1][1::2])])
    return levels


def path(levels, i): return [lv[(i >> d) ^ 1] for d, lv in enumerate(levels[:-1])]


def climb(x, i, way):
    for d, y in enumerate(way):
        x = H("node", y, x) if i >> d & 1 else H("node", x, y)
    return x
