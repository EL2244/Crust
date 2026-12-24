"""Hashes, rings, byte forms, points and linear maps (section 1 of specs/large-engine.md and of specs/seed-engine.md)."""
from functools import lru_cache
import numba
import numpy as np
from Cryptodome.Hash import cSHAKE256

Q, U = 8380417, np.uint64
class Refused(Exception): pass  # its argument is the reason
def need(ok, reason="Order"):
    if not ok: raise Refused(reason)
def le(x, n): return int(x).to_bytes(n, "little")
def xor(*parts): return le(np.bitwise_xor.reduce([int.from_bytes(p, "little") for p in parts] + [0], dtype=object), 32)
def fresh(x): need(any(x)); return x

def H(label, x, n=64): s = cSHAKE256.new(x, b"large-engine/" + label.encode()); return s.read(n) if n else s
def F(key, label, x, n=32):  # KMACXOF256 with a key of 32 bytes; n = 0 gives the stream
    head = b"\x01\x88\x02\x01\x00" + key
    s = cSHAKE256._new(head + bytes(136 - len(head)) + x + b"\x00\x01", b"large-engine/" + label.encode(), b"KMAC")
    return s.read(n) if n else s

@numba.njit
def _mm(a, b):
    out = np.zeros((a.shape[0], b.shape[1]), np.uint64)
    for i in range(a.shape[0]):
        for k in range(a.shape[1]):
            x = a[i, k]
            if x:
                for j in range(b.shape[1]): out[i, j] += x * b[k, j]
    return out
@numba.njit
def _cross(a, b):  # out[i, j] is the sum over k of the products of the polynomials a[k, i] and b[k, j]
    n = a.shape[2]
    out = np.zeros((a.shape[1], b.shape[1], n + b.shape[2] - 1), np.uint64)
    for j in range(b.shape[1]):
        for i in range(a.shape[1]):
            for k in range(a.shape[0]):
                for t in range(b.shape[2]):
                    x = b[k, j, t]
                    if x:
                        for s in range(n): out[i, j, t + s] += x * a[k, i, s]
    return out

class Ring:
    """Values of n bits. A point has w coordinates, and the points of a vector are an array of w planes."""
    def __init__(r, no, n):
        r.no, r.n, r.field = no, n, no == 3
        r.mod, r.w, r.lanes = (Q, 1, 1) if r.field else (1 << n, 8, 4)
        r.dtype, r.p = object if n > 64 else U, Q if r.field else 2
        z = [r.arr(np.eye(r.w, dtype=int)[c]) for c in range(r.w)]
        r.zz = r.arr([[r.reduce_z(a[:, None] * b) for b in z] for a in z]).transpose(2, 0, 1).reshape(r.w, -1)
        r.one, r.eye = z[0], r.arr(np.eye(r.w, dtype=int))
        r.trace = r.red(np.array([np.trace(r.times(x)) for x in z], r.dtype))       # Tr z^c
        r.traces = r.mm(r.trace[None], r.zz).reshape(r.w, r.w)                       # row i reads Tr(z^i y)
        r.dual = r.inverse(r.traces)                                                 # column i has trace i = 1, the others 0
    def arr(r, x): return r.red(np.array(x, object)).astype(r.dtype)
    def zeros(r, *shape): return np.zeros(shape, r.dtype)
    def red(r, x): return x % (r.dtype(Q) if x.dtype == U else Q) if r.field else x & ((r.mod - 1) if x.dtype == object else U(r.mod - 1))
    def neg(r, x): return r.red(U(Q) - x) if r.field else r.red(-x)
    def add(r, a, b): return r.red(a + b)
    def sub(r, a, b): return r.red(a + r.neg(b))
    def scale(r, k, x): return r.red(x * r.arr([k]))
    def take(r, x): return r.arr(x) if x.dtype == object or r.dtype == object else r.red(x)  # the image in this ring
    def mm(r, a, b):  # a matrix times the first axis of b
        b2 = b.reshape(len(b), int(np.prod(b.shape[1:])))
        out = a.dot(b2) if r.dtype == object else _mm(np.ascontiguousarray(a), np.ascontiguousarray(b2))
        return r.red(out).reshape(len(a), *b.shape[1:])
    def cross(r, a, b): return r.red(_cross(np.ascontiguousarray(a), np.ascontiguousarray(b)))
    def reduce_z(r, full):  # from the products of coordinates to a point, modulo z^8 + z^4 + z^3 + z + 1
        c = [sum(int(full[i, k - i]) for i in range(r.w) if 0 <= k - i < r.w) for k in range(2 * r.w - 1)]
        for k in range(len(c) - 1, r.w - 1, -1):
            for e in (4, 3, 1, 0): c[k - 8 + e] -= c[k]
        return c[:r.w]
    def mul(r, a, b): return r.mm(r.zz, r.red(a[:, None] * b[None]).reshape(r.w * r.w, *np.broadcast(a[0], b[0]).shape))
    def times(r, a):  # the matrix of the multiplication by a, in the first two axes
        return r.mm(r.zz.reshape(r.w, r.w, r.w).transpose(0, 2, 1).reshape(-1, r.w), a).reshape(r.w, r.w, *a.shape[1:])
    def invert(r, a):  # of points that are units
        if r.field: return r.arr([pow(int(x), -1, Q) for x in a.flat]).reshape(a.shape)
        y = a
        for _ in range(6): y = r.mul(r.mul(y, y), a)
        y = r.mul(y, y)  # a^254, the inverse modulo 2
        for _ in range((r.n - 1).bit_length()): y = r.sub(r.add(y, y), r.mul(a, r.mul(y, y)))
        return y
    def inverse(r, a):  # of a square matrix
        n = len(a); m = np.concatenate([a, r.arr(np.eye(n, dtype=int))], 1)
        for c in range(n):
            k = next(k for k in range(c, n) if int(m[k, c]) % r.p)
            m[[c, k]] = m[[k, c]]
            m[c] = r.scale(pow(int(m[c, c]), -1, r.mod), m[c])
            col = m[:, c].copy(); col[c] = 0
            m = r.sub(m, r.red(col[:, None] * m[c]))
        return m[:, n:]
    def independent(r, rows):  # the numbers of the rows that are independent of those taken before, modulo 2 or q
        taken, basis = [], []
        for i, row in enumerate(rows):
            v = [int(x) % r.p for x in row]
            for k, b in basis:
                if v[k]: x = v[k]; v = [(s - x * t) % r.p for s, t in zip(v, b)]
            if any(v):
                k = next(k for k, x in enumerate(v) if x); x = pow(v[k], -1, r.p)
                basis.append((k, [s * x % r.p for s in v])); taken.append(i)
        return taken
    def element(r, x): return r.arr([x]) if r.field else r.arr([x >> c & 1 for c in range(8)])
    @lru_cache(None)
    def lagrange(r, nodes, targets):  # the matrix from the points at the nodes to the points at the targets
        x, t = (np.stack([r.element(v) for v in vs], 1) for vs in (nodes, targets))
        num, den = np.repeat(np.repeat(r.one[:, None, None], len(targets), 1), len(nodes), 2), np.repeat(r.one[:, None], len(nodes), 1)
        for k in range(len(nodes)):
            a, b = np.repeat(r.sub(t, x[:, k:k + 1])[:, :, None], len(nodes), 2), r.sub(x, x[:, k:k + 1])
            a[:, :, k], b[:, k] = r.one[:, None], r.one
            num, den = r.mul(num, a), r.mul(den, b)
        m = r.times(r.mul(num, r.invert(den)[:, None]))
        return m.transpose(2, 0, 3, 1).reshape(len(targets) * r.w, len(nodes) * r.w)
    def draw(r, stream, count):  # one plane
        if r.n == 1: return np.unpackbits(np.frombuffer(stream.read(-(-count // 8)), np.uint8), bitorder="little")[:count].astype(U)
        size, out = -(-r.n // 8), r.zeros(0)
        while len(out) < count:
            raw = stream.read(size * (count - len(out)))
            v = numbers(np.unpackbits(np.frombuffer(raw, np.uint8), bitorder="little").reshape(-1, 8 * size)[:, :r.n])
            out = np.concatenate([out, v[v < Q] if r.field else v])
        return out
    def planes(r, stream, number, count): return np.array([r.draw(stream, count) for _ in range(number)], r.dtype).reshape(number, count)

def digits(v, n):  # n bits of each value, lowest first
    raw = b"".join(le(x, 16) for x in v.flat) if v.dtype == object else np.ascontiguousarray(v).tobytes()
    return np.unpackbits(np.frombuffer(raw, np.uint8), bitorder="little").reshape(v.size, -1)[:, :n].reshape(-1) if v.size else np.zeros(0, np.uint8)
def numbers(bits):
    size = 8 if bits.shape[1] <= 64 else 16
    raw = np.packbits(np.pad(bits, ((0, 0), (0, 8 * size - bits.shape[1]))), axis=1, bitorder="little")
    if size == 8: return raw.view(U).reshape(-1)
    return np.array([int.from_bytes(row.tobytes(), "little") for row in raw], object)
def text(items):  # pairs of values and their bits
    return np.packbits(np.concatenate([digits(v, n) for v, n in items] + [np.zeros(0, np.uint8)]), bitorder="little").tobytes()
def listed(r, points): return b"".join(text([(plane, r.n)]) for plane in points)  # each plane in whole bytes

class Reader:
    def __init__(s, data): s.bits, s.data, s.at = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little"), data, 0
    def values(s, r, shape, n=None):
        n, count = n or r.n, int(np.prod(shape))
        need(s.at + n * count <= len(s.bits), "Malformed")
        v = numbers(s.bits[s.at:s.at + n * count].reshape(count, n)); s.at += n * count
        need(not r.field or (v < Q).all(), "Malformed")
        return v.astype(r.dtype).reshape(shape)
    def fill(s): end = -(-s.at // 8) * 8; need(not s.bits[s.at:end].any(), "Malformed"); s.at = end
    def bytes(s, n): s.fill(); need(s.at + 8 * n <= len(s.bits), "Malformed"); s.at += 8 * n; return s.data[s.at // 8 - n:s.at // 8]
    def listed(s, r, count):
        out = []
        for _ in range(r.w): out.append(s.values(r, count)); s.fill()
        return np.array(out, r.dtype)
    def end(s): s.fill(); need(s.at == len(s.bits), "Malformed")

BITS, Z17, Z64, ZQ, Z104 = RINGS = [Ring(no, n) for no, n in enumerate((1, 17, 64, 23, 104))]
ZQ.IN = ZQ.OUT = ZQ.eye
def set_tables(ins, outs):
    """The tables in (columns) and out (rows), which must meet Lemma 1 of the proof."""
    for r in (BITS, Z17, Z64): r.IN, r.OUT = r.arr(ins).reshape(4, 8).T.copy(), r.arr(outs).reshape(4, 8)
    r = Z64; unit = r.arr(np.eye(4, dtype=int))
    products = r.mm(r.OUT, r.mul(r.IN[:, :, None], r.IN[:, None, :]))
    assert (products == unit[:, :, None] * unit[:, None, :]).all() and (r.IN.sum(1) == r.one).all(), "no embedding"
    v = np.stack([BITS.element(x) for x in (1, 2, 19, 228)], 1)
    assert (BITS.mul(BITS.IN, BITS.red(v.sum(1))[:, None]) == v).all(), "not lifted from 1, 2, 19 and 228"

class Terms:
    """M, f and kappa, of a whole list or of a part (sections 1 and 7). Holders are ranks."""
    def __init__(t, M, f, kappa, members=None, slots=None):
        t.N, t.f, t.k0 = M, f, kappa
        t.members, t.k = (tuple(range(M)), kappa) if members is None else (tuple(members), slots)
        t.M, t.f1 = len(t.members), f + t.k - 1
        t.whole = t.members == tuple(range(M)) and t.k == kappa
    def check(t):
        need(t.f >= 1 and t.k0 >= 2 and t.N >= 2 * (t.f + t.k0 - 1) + 1 and t.N + t.k0 <= 256)
        need(list(t.members) == sorted(set(t.members)) and 1 <= t.k <= t.k0 and t.M >= 2 * t.f1 + 1 and t.members[-1] < t.N)
        return t
    def bytes(t): return bytes([t.M, t.f, t.k]) + (b"" if t.whole else bytes([t.k0, *t.members]))
    def slots(t, r, k=None): return tuple(-s % Q if r.field else s for s in range(t.k if k is None else k))
    def points(t, r, ranks=None): return tuple(t.members[j] + (1 if r.field else t.k0) for j in (range(t.M) if ranks is None else ranks))
    def circle(t, start, count=None): return [(start + i) % t.M for i in range(t.M if count is None else count)]
    def weights(t, r): return r.lagrange(t.points(r), t.slots(r))  # block (s, j) is L_{j,s}
    def weight(t, r, j, s): return t.weights(r)[s * r.w:s * r.w + r.w, j * r.w:j * r.w + r.w]
