"""The distributed proof of the stateless signer for four parties (proofs/stateless-four.md, section 3, steps 3 and 4), over GF(2^32).

A statement is a list of relations on bits, sum of u v + l1 + l2 = 0. The first verifier knows u and l1, and the second v and l2.
The proof runs on 16 lanes and then by halving, with the levels of specs/nunatak.md, section 5. The field has 32 bits where the design has 256.
An element is a pair over GF(2^16), modulo x^2 + x + LAM, in one integer.
"""
from functools import lru_cache

from _inputs_kit import *

EXP, LOG, x = np.zeros(1 << 18, np.uint32), np.zeros(1 << 16, np.int64), 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    LOG[x] = i
    x = x << 1 ^ (0x1100B if x & 0x8000 else 0)
LOG[0] = 131070      # a sum with this logarithm reads a zero of EXP
LAM = int(np.setdiff1d(np.arange(1 << 16), EXP[2 * LOG[1:]] ^ np.arange(1, 1 << 16))[0])      # no t has t^2 + t = LAM
FOLD = np.bitwise_xor.reduce


def small(a, b): return EXP[LOG[a] + LOG[b]]


def mul(a, b):
    a, b = np.asarray(a, np.uint32), np.asarray(b, np.uint32)
    a0, a1, b0, b1 = a & 0xFFFF, a >> 16, b & 0xFFFF, b >> 16
    low = small(a0, b0)
    return (small(a0 ^ a1, b0 ^ b1) ^ low) << 16 | low ^ small(small(a1, b1), LAM)


def inverse(a):
    a = np.asarray(a, np.uint32)
    a0, a1 = a & 0xFFFF, a >> 16
    norm = small(a0, a0 ^ a1) ^ small(small(a1, a1), LAM)
    return mul(a1 << 16 | a0 ^ a1, EXP[65535 - LOG[norm]])


def product(v): return functools.reduce(mul, v)
def elements(count, *label): return np.frombuffer(flow(4 * count, *label), "<u4").astype(np.uint32)


@lru_cache(maxsize=None)
def denominators(lo, hi):
    nodes = np.arange(lo, hi + 1, dtype=np.uint32)
    return nodes, inverse([product(x ^ nodes[nodes != x]) if hi > lo else 1 for x in nodes])


@lru_cache(maxsize=4096)
def lagrange(lo, hi, z):
    """The basis on the nodes lo to hi, at a point that is none of them."""
    nodes, w = denominators(lo, hi)
    d = nodes ^ np.uint32(z)
    return mul(mul(w, inverse(d)), product(d))


@lru_cache(maxsize=4096)
def sums(z):
    """For each byte of 16 lane bits, the sum of the basis values at z."""
    lag, t = lagrange(1, 16, z), np.zeros((2, 256), np.uint32)
    for i in range(8):
        t[:, 1 << i:2 << i] = t[:, :1 << i] ^ lag[[i, 8 + i]][:, None]
    return t


def lanes(rows, on):
    """rows holds one plane of bits for each slot or relation. Coordinate number c of the list on goes to lane c mod 16. Gives one word of 16 lanes for each group and row."""
    x = np.zeros((len(rows), -(-max(len(on), 1) // 16) * 16), np.uint8)
    x[:, :len(on)] = np.asarray(rows)[:, on]
    return np.packbits(x.reshape(len(rows), -1, 16), axis=2, bitorder="little").view("<u2")[:, :, 0].T.reshape(-1)


def at(words, z): return sums(z)[0][words & 255] ^ sums(z)[1][words >> 8]
def weigh(h0, shape, groups): return elements(len(shape) * groups, "weights", h0)
def spread(w, shape, groups): return np.repeat(w, np.tile(shape, groups))
def levels(slots): return max(slots - 1, 0).bit_length() + 2
def size(slots): return 15 + 2 * (levels(slots) - 1)


def point(h):
    for i in range(99):
        z = int(elements(1, "point", h, i)[0])
        if z > 31:
            return z


def chain(salt, h, values): return H("coins", salt, h, values.tobytes())


def half(v, z):
    """The fold of two blocks at nodes 1 and 2."""
    v = np.append(v, np.zeros(len(v) % 2, np.uint32))
    a, b = v[:len(v) // 2], v[len(v) // 2:]
    return a ^ mul(a ^ b, mul(z ^ 1, inverse(3)))


def prove(U, W, shape, salt, VP, one, two):
    """U and W are the words of both factors, one and two the keys of the streams shared with each verifier. Gives the coins and the values of all levels."""
    groups, pads = len(U) // sum(shape), elements(size(len(U)) + 1, "first", one)
    h = h0 = H("coins start", salt, VP)
    w = spread(weigh(h0, shape, groups), shape, groups)
    out = [np.array([FOLD(mul(w, small(at(U, n), at(W, n)))) for n in range(17, 32)], np.uint32) ^ pads[1:16]]
    h = chain(salt, h, out[0])
    pts = [point(h)]
    u, v = mul(w, at(U, pts[0])), at(W, pts[0])
    while len(u) > 1:
        k = (len(u) + 1) // 2
        out.append(np.array([FOLD(mul(u[:k], v[:k])), FOLD(mul(half(u, 3), half(v, 3)))], np.uint32) ^ pads[14 + 2 * len(out):16 + 2 * len(out)])
        h = chain(salt, h, out[-1])
        pts.append(point(h))
        u, v = half(u, pts[-1]), half(v, pts[-1])
    pu, pv, two_ = pads[0], elements(1, "second", two)[0], lagrange(0, 1, 2)
    out.append(np.array([mul(pu, pv), mul(FOLD(mul(two_, [pu, u[0]])), FOLD(mul(two_, [pv, v[0]])))], np.uint32) ^ pads[-2:])
    pts.append(point(chain(salt, h, out[-1])))
    return (h0, tuple(pts)), np.concatenate(out)


def finish(first, words, linear, shape, coins, shares, mask):
    """The pair of a verifier, from its words, its linear parts, its shares of the values of all levels and its mask."""
    (h0, pts), groups = coins, len(words) // sum(shape)
    w = weigh(h0, shape, groups)
    own = FOLD(w[:, None] * (linear[:, None] >> np.arange(16, dtype=np.uint32) & 1))
    claim = FOLD(mul(lagrange(1, 31, pts[0]), np.append(own, shares[:15])))
    v = mul(spread(w, shape, groups), at(words, pts[0])) if first else at(words, pts[0])
    for i, z in enumerate(pts[1:-1]):
        a, b = shares[15 + 2 * i:17 + 2 * i]
        claim, v = FOLD(mul(lagrange(1, 3, z), [a, a ^ claim, b])), half(v, z)
    return int(FOLD(mul(lagrange(0, 1, pts[-1]), [mask, v[0]]))), int(FOLD(mul(lagrange(0, 2, pts[-1]), [shares[-2], claim, shares[-1]])))


def first(U, l1, shape, coins, one):
    if len(coins) != 2 or len(coins[1]) != levels(len(U)) or not all(31 < z < 1 << 32 for z in coins[1]):
        raise Refused("base: coins")
    pads = elements(size(len(U)) + 1, "first", one)
    return finish(True, U, l1, shape, coins, pads[1:], pads[0])


def derive(salt, VP, values):
    h = h0 = H("coins start", salt, VP)
    pts = []
    for part in [values[:15]] + [values[i:i + 2] for i in range(15, len(values), 2)]:
        h = chain(salt, h, part)
        pts.append(point(h))
    return h0, tuple(pts)


def second(W, l2, shape, salt, VP, data, two):
    if len(data) != 4 * size(len(W)):
        raise Refused("base: levels")
    values = np.frombuffer(data, "<u4").astype(np.uint32)
    coins = derive(salt, VP, values)
    return finish(False, W, l2, shape, coins, values, elements(1, "second", two)[0]), coins


def agree(p, q): return int(mul(p[0], q[0])) == p[1] ^ q[1]


def mac(key, data):
    """A one-time MAC on a string with its length: a polynomial at a secret point, plus a pad."""
    delta, pad = np.frombuffer(key[:8], "<u4")
    x, powers = blocks(data), np.array([delta])
    while len(powers) < len(x):
        powers = np.append(powers, mul(powers, powers[-1]))
    return int(FOLD(mul(x, powers[:len(x)])) ^ pad)


def blocks(data): return np.append(np.frombuffer(data + bytes(-len(data) % 4), "<u4"), len(data)).astype(np.uint32)
