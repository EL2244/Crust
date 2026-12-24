"""Nunatak's check in the field of 256 bits, after section 5 of specs/nunatak.md. An element is an integer, with the coefficient
of x^i at bit i. An entry of a table is an integer of 16 bits, with the value of lane x at bit x."""
from functools import cache, reduce
from operator import xor

from group import le, num, require, split


def mul(a, b):
    eight = [0] * 8
    for k in range(1, 8):
        eight[k] = eight[k // 2] << 1 ^ a * (k & 1)
    out = 0
    for at in range(0, b.bit_length(), 3):
        out ^= eight[b >> at & 7] << at
    for _ in range(2):
        high, out = out >> 256, out % 2**256
        out ^= high ^ high << 2 ^ high << 5 ^ high << 10
    return out


@cache
def inverse(a):
    """a^(2^256 - 2)."""
    out = 1
    for _ in range(255):
        a = mul(a, a)
        out = mul(out, a)
    return out


def total(xs): return reduce(xor, xs, 0)
def inner(a, b): return total(mul(x, y) for x, y in zip(a, b, strict=True))
def draw(stream): return num(stream.read(32))
def write(xs): return b"".join(le(x, 32) for x in xs)


def coin(stream):
    while (z := draw(stream)) < 2**16:
        pass
    return z


@cache
def lagrange(lo, hi, z):
    product = lambda n, at: reduce(mul, (at ^ m for m in range(lo, hi + 1) if m != n), 1)
    return [mul(product(n, z), inverse(product(n, n))) for n in range(lo, hi + 1)]


def sizes(m):
    """Algorithm C1: L_2 to L_5."""
    out, m = [], max(m, 1)
    for i in range(2, 6):
        out.append(next(L for L in range(1, m + 1) if L**(6 - i) >= m))
        m = -(-m // out[-1])
    return out


def counts(slots): return [15] + [2 * L - 2 for L in sizes(slots)[:3]] + [2 * sizes(slots)[3]]


def over_lanes(table, z):
    """For each entry, the value at z of the polynomial through its bits at the nodes 1 to 16."""
    basis = lagrange(1, 16, z)
    known = {x: total(basis[lane] for lane in range(16) if x >> lane & 1) for x in set(table)}
    return [known[x] for x in table]


def blocks(v, L):
    b = -(-max(len(v), 1) // L)
    return split(v + [0] * (L * b - len(v)), b)


def over_blocks(parts, lo, z):
    basis = lagrange(lo, lo + len(parts) - 1, z)
    return [inner(basis, column) for column in zip(*parts)]


class Side:
    """One factor of all products, folded level by level: u with the weights of its slots, or v with none."""

    def __init__(s, table, weights=None): s.table, s.weights, s.L, s.level = table, weights, sizes(len(table)), 1

    def at(s, z):
        """The entries of the open level, at the element z."""
        if s.level > 1:
            return over_blocks(s.parts, s.level < 5, z)
        v = over_lanes(s.table, z)
        return [mul(w, x) for w, x in zip(s.weights, v)] if s.weights else v

    def fold(s, z, stream):
        """Algorithm C3, and the first steps of C4 and C5."""
        s.parts = blocks(s.at(z), s.L[s.level - 1])
        s.level += 1
        if s.level == 5:
            s.parts = [[draw(stream)]] + s.parts

    def nodes(s):
        """The nodes at which the prover shares the polynomial of the open level."""
        if s.level == 1:
            return range(17, 32)
        L = s.L[s.level - 2]
        return [n for n in range(s.level < 5, 2 * L + (s.level == 5)) if n != L]


def prove(u, v, first, second, point):
    """The five messages. point(n, message) gives the point after level n."""
    out = []
    for n in range(1, 6):
        out.append(write(inner(u.at(node), v.at(node)) ^ draw(first) for node in u.nodes()))
        z = point(n, out[-1])
        if n < 5:
            u.fold(z, first), v.fold(z, second)
    return out


def verify(side, linear, weights, stream, points, messages=None):
    """The final pair of a verifier. V2 has the messages, and V1 draws its shares from its stream."""
    shares = {x + 1: total(w for w, l in zip(weights, linear, strict=True) if l >> x & 1) for x in range(16)}
    for n, z in enumerate(points, 1):
        nodes = side.nodes()
        shares |= zip(nodes, map(num, split(messages[n - 1], 32)) if messages else [draw(stream) for _ in nodes], strict=True)
        if n > 1:
            L = side.L[n - 2]
            shares[L] = claim ^ total(shares[m] for m in range(1, L))
        claim, shares = inner(lagrange(min(shares), max(shares), z), [shares[m] for m in sorted(shares)]), {}
        if n < 5:
            side.fold(z, stream)
    return write([side.at(z)[0], claim, z])


def test(first, second):
    """Algorithm C6, on a pair and a last point from each verifier."""
    (u, g1, z1), (v, g2, z2) = (map(num, split(x, 32)) for x in (first, second))
    require(z1 == z2 and mul(u, v) == g1 ^ g2, "P5")
