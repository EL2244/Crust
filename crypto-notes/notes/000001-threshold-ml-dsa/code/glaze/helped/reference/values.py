"""Section 5 of specs/pingo.md (values from seeds) and the fields of its section 6, for any list of places.
An element of K is a byte, and an element of F is an array of its 32 coefficients in K, on the last axis."""
from functools import cache, cached_property, reduce
from itertools import combinations
from math import prod

import numpy as np

from base import Stream, le, num

P, Q = 2**255 - 19, 8380417
obj = lambda x: np.array([int(v) for v in x], object)
wire = lambda values: b"".join(le(v, 32) for v in values)
fe = lambda s: num(s.read(32)) % 2**255 % P
xors = lambda x, axis=0: np.bitwise_xor.reduce(x, axis)


def kmul(a, b): return b and (a if b & 1 else 0) ^ kmul(a << 1 ^ (0x11B if a & 0x80 else 0), b >> 1)


MUL = np.array([[kmul(a, b) for b in range(256)] for a in range(256)], np.uint8)
INV = (MUL == 1).argmax(1)


def elements(data):
    """Strings of 32 bytes as elements of F, one in each row."""
    b = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").reshape(-1, 8, 32)
    return np.packbits(b.transpose(0, 2, 1), -1, "little")[..., 0]


def octets(x):
    """The bytes of elements of F."""
    b = np.unpackbits(x.reshape(-1, 32, 1), -1, bitorder="little")
    return np.packbits(b.transpose(0, 2, 1), bitorder="little").tobytes()


def lift(x):
    """Elements of K as elements of F."""
    return np.pad(np.asarray(x, np.uint8)[..., None], [(0, 0)] * np.ndim(x) + [(0, 31)])


def fmul(x, y, axis=None):
    """The products in F, or their sum along an axis."""
    for a in range(32):
        row = MUL[x[..., a, None], y]
        row = row if axis is None else xors(row, axis)
        if a == 0:
            t = np.zeros(row.shape[:-1] + (63,), np.uint8)
        t[..., a:a + 32] ^= row
    for a in range(62, 31, -1):
        t[..., a - 29] ^= t[..., a]
        t[..., a - 31] ^= MUL[2, t[..., a]]
        t[..., a - 32] ^= MUL[4, t[..., a]]
    return t[..., :32]


@cache
def weight(field, points, at, under):
    """The product over the points u of (u - at) / (u - under), modulo P for the field "p" and in K for "k"."""
    if field == "p":
        return prod((u - at) * pow(u - under, -1, P) for u in points) % P
    return reduce(kmul, (kmul(u ^ at, int(INV[u ^ under])) for u in points), 1)


def phi(field, U, j): return weight(field, tuple(u + 1 for u in U), j + 1, 0)
def L(field, j, n): return weight(field, tuple(l + 1 for l in range(n) if l != j), 0, j + 1)


def take(x, widths):
    for w in widths:
        yield x & (1 << w) - 1
        x >>= w


def mask_pieces(s, sizes, fields):
    widths = [w for m in sizes for w in (32, m + 43, m + 43)]
    x = list(take(num(s.read(-(-sum(widths) // 64) * 8)), widths))
    whole = [2**(m + 43) * (x[3 * t].bit_count() - 17) + x[3 * t + 1] + x[3 * t + 2] + 1 for t, m in enumerate(sizes)]
    return obj(whole + [fe(s) for _ in range(fields)])


def fits(v, sizes, extra): return all(-2**(m + extra - 1) <= x < 2**(m + extra - 1) for x, m in zip(v, sizes, strict=True))


def pack_masked(v, sizes, extra):
    x, at = 0, 0
    for y, m in zip(v, sizes, strict=True):
        x, at = x | int(y) + 2**(m + extra - 1) << at, at + m + extra
    return le(x, -(-at // 8))


def unpack_masked(data, sizes, extra):
    widths = [m + extra for m in sizes]
    assert len(data) == -(-sum(widths) // 8) and num(data) >> sum(widths) == 0
    return obj(v - 2**(w - 1) for v, w in zip(take(num(data), widths), widths))


def Vec(s):
    b = np.frombuffer(s.read(12800), np.uint8).reshape(1280, 10).astype(np.int64)
    return b @ np.array([256**i % Q for i in range(10)]) % Q


class Shared:
    """Values by their pieces, with one row for each set U of a list. An index picks some of the values."""

    def __init__(v, T, sets, pieces): v.T, v.sets, v.pieces = T, sets, pieces
    def __getitem__(v, at): return Shared(v.T, v.sets, v.pieces[(slice(None), *np.index_exp[at])])

    @cached_property
    def value(v):
        """The sums over the integers. A caller reduces field values modulo P."""
        return v.pieces.astype(object).sum(0)

    @cached_property
    def points(v):
        """The points modulo P, by place."""
        return np.tensordot(np.array([[phi("p", U, j) for U in v.sets] for j in range(v.T)], object), v.pieces.astype(object), 1) % P

    @cached_property
    def xor(v):
        """The sums in characteristic 2."""
        return xors(v.pieces)

    @cached_property
    def kpoints(v):
        """The points over K, by place, for pieces that are bits or elements of F."""
        return np.array([reduce(np.bitwise_xor, (MUL[phi("k", U, j)][x] for U, x in zip(v.sets, v.pieces))) for j in range(v.T)])


class Signers:
    """places lists the parties by place, and sigma gives the seed of a rising tuple of parties. Arguments j, l, known, over and active are places."""

    def __init__(s, places, f, sigma):
        s.places, s.f, s.T, s.sigma = list(places), f, len(places), sigma
        s.sets = list(combinations(range(s.T), f))

    def under(s, label, group, x):
        G = tuple(sorted(s.places[p] for p in group))
        return Stream(label, s.sigma(G), G, x)

    def St(s, label, U, x): return s.under(label, set(range(s.T)) - set(U), x)

    def shared(s, label, x, read, known=None):
        """The value with the pieces read(stream, U), known to a place or common."""
        sets = [U for U in s.sets if known not in U]
        return Shared(s.T, sets, np.array([read(s.St(label, U, x), U) for U in sets]))

    def masks(s, label, x, sizes, fields, known): return s.shared(label, x, lambda d, U: mask_pieces(d, sizes, fields), known)

    def fields(s, label, x, count, owners=None):
        """count values with field pieces. With a list of owners, value t is known to owners[t]."""
        return s.shared(label, x, lambda d, U: obj(fe(d) * (not owners or owners[t] not in U) for t in range(count)))

    def elements(s, label, x, count): return s.shared(label, x, lambda d, U: elements(d.read(32 * count)))

    def bits(s, label, x, count, active):
        """The pieces of the sums s_(i,l), indexed by attempt, slot and l."""
        def read(d, U):
            words = np.frombuffer(d.read(2 * count * len(active)), "<u2").reshape(count, -1) * [p not in U for p in active]
            return (words[..., None] >> np.arange(13) & 1).astype(np.uint8)
        return s.shared(label, x, read)

    def pads(s, label, over, x, read, modulus=None):
        """For each place of over, read(stream) with the higher places less that with the lower ones, or the xor if no modulus is given."""
        d = {(j, l): read(s.under(label, (j, l), x)) for j, l in combinations(sorted(over), 2)}
        if modulus is None:
            return {j: reduce(np.bitwise_xor, (d[min(j, l), max(j, l)] for l in over if l != j)) for j in over}
        return {j: sum(d[j, l] if l > j else -d[l, j] for l in over if l != j) % modulus for j in over}


def rho(bits):
    """The masks of scores of Signers.bits, by attempt and slot."""
    return bits.xor.astype(np.int64) @ 2**np.arange(13)


fes = lambda count: lambda s: obj(fe(s) for _ in range(count))
els = lambda count: lambda s: elements(s.read(32 * count))
raw = lambda size: lambda s: np.frombuffer(s.read(size), np.uint8)
