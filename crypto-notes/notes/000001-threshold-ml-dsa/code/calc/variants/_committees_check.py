"""The circuit of a pool and Nunatak's check (specs/nunatak.md, section 5) in GF(2^16), for committees_inputs.py.

A wire is three masks over base values, one for each group. A piece of a base value is an integer with one bit for each attempt.
"""
from functools import cache, reduce
from itertools import combinations
from math import ceil

import numpy as np

from _inputs_kit import flow
from committees_pool import BITS, alias

EXP, LOG, x = np.zeros(2 * 65535, np.int64), np.zeros(65536, np.int64), 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    LOG[x], x = i, x << 1 ^ (0x1100B if x >> 15 else 0)
assert x == 1 and len(set(EXP.tolist())) == 65535


def mul(a, b): return np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])
def total(a, axis=-1): return np.bitwise_xor.reduce(a, axis=axis)
def elements(size, *a): return np.frombuffer(flow(2 * size, *a), "<u2").astype(np.int64)
def point(*a): return int(next(z for z in elements(32, *a) if z >= 64))      # no point is a node


def lag(lo, hi, z):
    """Lagrange basis values for the nodes lo to hi, one row for each z that is none of these nodes."""
    n, z = np.arange(lo, hi + 1), np.atleast_1d(z)
    up = LOG[z[:, None] ^ n]
    return EXP[(up.sum(1, keepdims=True) - up - LOG[n[:, None] ^ n].sum(1)) % 65535]


def sizes(m):
    out = []
    for i in range(2, 6):
        out.append(next(L for L in range(1, 999) if L ** (6 - i) >= max(m, 1)))
        m = ceil(max(m, 1) / out[-1])
    return out


def counts(slots): return [15] + [2 * L - 2 for L in sizes(slots)[:3]] + [2 * sizes(slots)[3]]
def spread(bits, basis): return total(np.where(bits[None], basis[:, :, None], 0), 1)
def blocks(a, L): return np.pad(a, (0, L * ceil(max(len(a), 1) / L) - len(a))).reshape(L, -1)
def at(values, basis): return total(mul(basis[:, :, None], values[None]), 1)


def cut(draws, slots):
    """The shares of the first verifier by level, and its pad, in the order of Table C3 there."""
    ends = np.cumsum([0] + counts(slots))
    return [draws[a + (n == 4):b + (n == 4)] for n, (a, b) in enumerate(zip(ends, ends[1:]))], draws[ends[4]]


def prove(u, v, rel, first, pv, wt, coin):
    """The five messages. coin(n, message) gives the point after level n."""
    (shares, pu), out = cut(first, len(rel)), []
    basis = lag(1, 16, np.arange(17, 32))
    out.append(total(mul(wt[rel], mul(spread(u, basis), spread(v, basis)))) ^ shares[0])
    basis = lag(1, 16, coin(1, out[0]))
    a, b = mul(wt[rel], spread(u, basis)[0]), spread(v, basis)[0]
    for n, L in enumerate(sizes(len(rel)), 2):
        a, b, lo = blocks(a, L), blocks(b, L), 1
        if n == 5:
            a, b, lo = np.r_[[[pu]], a], np.r_[[[pv]], b], 0
        basis = lag(lo, L, np.arange(L + 1, 2 * L + (n == 5)))
        out.append(np.r_[total(mul(a, b))[:-1], total(mul(at(a, basis), at(b, basis)))] ^ shares[n - 1])
        basis = lag(lo, L, coin(n, out[-1]))
        a, b = at(a, basis)[0], at(b, basis)[0]
    return out


def fold(table, lin, rel, wt, pts, shares, pad, first):
    """A verifier up to level 5: its values at the nodes 0 to L, and its claim."""
    claim = total(mul(lag(1, 31, pts[0])[0], np.r_[total(mul(wt, lin)), shares[0]]))
    a = spread(table, lag(1, 16, pts[0]))[0]
    a = mul(wt[rel], a) if first else a
    for n, L in enumerate(sizes(len(rel))[:3], 1):
        s = shares[n]
        claim = total(mul(lag(1, 2 * L - 1, pts[n])[0], np.r_[s[:L - 1], claim ^ total(np.r_[0, s[:L - 1]]), s[L - 1:]]))
        a = at(blocks(a, L), lag(1, L, pts[n]))[0]
    return np.r_[pad, blocks(a, sizes(len(rel))[3])[:, 0]], claim


def finish(bar, claim, s, z):
    """The final pair at each last point in z."""
    L = len(bar) - 1
    return total(mul(lag(0, L, z), bar)), total(mul(lag(0, 2 * L, z), np.r_[s[:L], claim ^ total(np.r_[0, s[1:L]]), s[L:]]))


class Circuit:
    """Section 3.1 of the proof: 155 gates in 25 layers at a chain of 13."""

    def __init__(c, chain):
        c.depth, c.rand, c.gates, one = [0], [], [], (1, 0, 0)
        add = lambda *w: tuple(reduce(int.__xor__, m, 0) for m in zip((0, 0, 0), *w))
        thr, other = alias(BITS)
        idx, mono = [c.fresh() for _ in range(5)], {(): one}
        for s in (s for size in range(1, 6) for s in combinations(range(5), size)):
            mono[s] = idx[s[0]] if len(s) == 1 else c.dot((mono[s[:len(s) // 2]], mono[s[len(s) // 2:]]))

        def table(values):
            a = list(values)
            for b in range(5):
                a = [a[i] ^ (a[i ^ 1 << b] if i >> b & 1 else 0) for i in range(32)]
            return add(*[mono[tuple(b for b in range(5) if i >> b & 1)] for i in range(32) if a[i]])

        def prefix(n):
            p = [one, c.fresh()]
            for _ in range(n - 1):
                p.append(c.dot((p[-1], c.fresh())))
            return p

        def adder(x, y):
            out, carry = [add(x[0], y[0])], c.dot((x[0], y[0]))
            for j in range(1, len(x)):
                out.append(add(x[j], y[j], carry))
                if j < len(x) - 1:
                    carry = add(c.dot((add(x[j], carry), add(y[j], carry))), carry)
            return out
        values, zero = [], []
        for m in range(BITS // 8):
            p = prefix(8)
            values.append(c.dot(*[(add(p[j], p[j + 1]), table(t >> (BITS - 1 - 8 * m - j) & 1 for t in thr)) for j in range(8)]))
            zero.append(p[-1])
        before = [one, zero[0]]
        for m in range(1, BITS // 8 - 1):
            before.append(c.dot((before[-1], zero[m])))
        c.coin = c.dot(*zip(before[1:], values[1:]))
        al = [table(t >> b & 1 for t in other) for b in range(5)]
        low = [add(al[b], c.dot((add(values[0], c.coin), add(idx[b], al[b])))) for b in range(5)]
        c.chain = run = prefix(chain)
        hot = [add(run[j], run[j + 1]) for j in range(chain)] + [run[chain]]
        c.number = low + [add(*[hot[j] for j in range(chain + 1) if j >> b & 1]) for b in range(4)]
        c.masks = bits = [c.fresh() for _ in range(9)]
        only = lambda j, *g: tuple(bits[j][h] * (h in g) for h in range(3))
        carry = [add(c.dot((only(j, 0, 2), only(j, 1, 2))), only(j, 2)) for j in range(8)]
        c.out = adder(c.number, [bits[0]] + adder(bits[1:], carry))
        c.layers = [[g for g in c.gates if c.depth[g[0]] == m] for m in range(max(c.depth) + 1)]
        c.rel = np.array([t for t, g in enumerate(c.gates) for _ in range(2 * len(g[1]))])

    def new(c, depth):
        c.depth.append(depth)
        return (1 << len(c.depth) - 1,) * 3

    def fresh(c):
        c.rand.append(len(c.depth))
        return c.new(0)

    def dot(c, *products):
        c.gates.append((len(c.depth), products))
        return c.new(1 + max(c.depth[b] for xy in products for w in xy for b in bases(w[0] | w[1] | w[2])))


@cache
def bases(mask): return [b for b in range(mask.bit_length()) if mask >> b & 1]
def base(w): return w[0].bit_length() - 1
def piece(val, w, g): return reduce(int.__xor__, (val[g][b] for b in bases(w[g])), 0)
def numbers(words, J): return [sum((w >> j & 1) << b for b, w in enumerate(words)) for j in range(J)]


def lanes(words, J):
    """Attempt j lies in lane j mod 16, and a lane lists its attempts in order."""
    size = (J + 7) // 8
    b = np.unpackbits(np.frombuffer(b"".join(w.to_bytes(size, "little") for w in words), np.uint8).reshape(len(words), size), axis=1, bitorder="little")
    return b[:, :J // 16 * 16].reshape(len(words), J // 16, 16).transpose(2, 1, 0).reshape(16, -1).astype(np.int64)


def clear(c, val, J):
    """The circuit on all three pieces of the random wires: the value of each gate, with its pieces in group 0."""
    value = lambda w: piece(val, w, 0) ^ piece(val, w, 1) ^ piece(val, w, 2)
    for b, products in c.gates:
        val[0][b], val[1][b], val[2][b] = reduce(int.__xor__, (value(x) & value(y) for x, y in products)), 0, 0
    return value
