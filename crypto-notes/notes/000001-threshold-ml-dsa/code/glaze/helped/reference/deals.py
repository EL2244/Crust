"""Section 5 of specs/glaze-helped-dealt.md: runs of the wedge dealing in F_p and B, deals, listings, parts and (T1).
A value of either field is five limbs, of 16 bits or of one bit, so that a sum of products is one exact product of matrices."""
from functools import cache
from itertools import combinations
from math import comb

import numpy as np

import binary
import names
import prime
from base import H, Stream, le

p = prime.p


class Prime:
    byte, width = 0, 16
    times, minus, weights = (lambda x, y: x * y % p), (lambda x, y: (x - y) % p), prime.weights
    enc, dec, size = prime.enc, (lambda data, count: prime.array(prime.dec(data))), (lambda count: 10 * count)
    draw = lambda s, n: np.frombuffer(prime.enc(prime.residues(s, n)), "<u2").reshape(n, 5)

    def normal(x):
        """Limbs below 2^16 for the same residues, by 2^80 = 93."""
        while True:
            for c in range(4):
                x[..., c + 1] += x[..., c] >> 16
            top = x[..., 4] >> 16
            x &= 2**16 - 1
            if not top.any():
                return x
            x[..., 0] += 93 * top

    def values(x): return ((x[..., :3] @ [1, 2**16, 2**32]).astype(object) + ((x[..., 3:] @ [1, 2**16]).astype(object) << 48)) % p


class Binary:
    byte, width = 1, 1
    times, minus, weights = (lambda x, y: int(binary.MUL[x, y])), (lambda x, y: x ^ y), binary.lagrange
    enc, dec = (lambda values: names.pack_words(values, 5) if len(values) else b""), (lambda data, count: names.unpack_words(data, 5, count))
    size, normal, values = (lambda count: -(-5 * count // 8)), (lambda x: x & 1), (lambda x: x @ [1, 2, 4, 8, 16])
    draw = lambda s, n: np.unpackbits(np.frombuffer(s.read(40), np.uint8), bitorder="little").reshape(5, 64)[:, :n].T


def matrix(F, rows):
    """The map with these rows, from limbs to limbs."""
    limbs = lambda v: [v >> F.width * k & 2**F.width - 1 for k in range(5)]
    return np.array([[x for row in rows for x in limbs(F.times(row[q], 1 << F.width * i))] for q in range(len(rows[0])) for i in range(5)], float)


def apply(M, x):
    """The matrix acts on the last two axes. All sums lie below 2^53."""
    return (x.reshape(-1, len(M)).astype(float) @ M).astype(np.int64).reshape(*x.shape[:-2], -1, 5)


@cache
def sets(n, k):
    """The sets of k indices below n, in the order of the numbers with their bits."""
    return {J: at for at, J in enumerate(sorted(combinations(range(n), k), key=lambda J: J[::-1]))}


@cache
def joins(n, k):
    """For each set J of k - 1 indices and each index i: the number of J with i, and (-1)^pos(i, J with i), or 0 if J holds i."""
    both = [[(0, 0) if i in J else (sets(n, k)[tuple(sorted(J + (i,)))], (-1) ** sum(j < i for j in J)) for i in range(n)] for J in sets(n, k - 1)]
    return np.array(both).transpose(2, 0, 1)


@cache
def columns(F, T, f, dealer, U):
    """The matrix with the columns of all receivers, and the weights of the receivers outside U at 0 and at the dealer's point."""
    outside = [j for j in range(T) if j != dealer and j not in U]
    at = lambda x: dict(zip(outside, F.weights([j + 1 for j in outside], x)))
    rows = [[F.minus(0, w[j]) if j in w else int(j == u) for j in range(T) if j != dealer] for u in U for w in [at(u + 1)]]
    return matrix(F, rows), matrix(F, [list(at(0).values()), list(at(dealer + 1).values())]), outside


def wedge(F, T, f, dealer, U, a, w):
    """Runs of size a. w holds the limbs of w_B by run and by set B of receivers, in the order of sets(T - 1, a).
    It gives the listed values by run and coordinate, and by run and sharing a row r(0), r'(0), ..., r'(T - 1),
    where r'(j) is the draft of a receiver j and the point of the dealer. One member of each B at a time turns into its column."""
    M, ends, outside = columns(F, T, f, dealer, tuple(U))
    x = w[:, :, None].astype(np.int64)
    for t in range(a):
        drafts, (at, sign) = x, joins(T - 1, a - t)
        y = apply(M, (x[:, at] * (-1) ** (a - t - 1) * sign[:, :, None, None]).swapaxes(2, 3))
        J = list(sets(len(U), t + 1))
        x = F.normal(y[:, :, [sets(len(U), t)[j[1:]] for j in J], [j[0] for j in J]])
    drafts = np.insert(drafts.swapaxes(1, 2), dealer, 0, axis=2)
    zero, drafts[:, :, dealer] = F.normal(apply(ends, drafts[:, :, outside])).transpose(2, 0, 1, 3)
    return F.values(x[:, 0]), F.values(np.concatenate([zero[:, :, None], drafts], axis=2))


@cache
def Runs(count, a, s):
    """The sizes of the runs, in order."""
    if a == 1 or count <= 0:
        return (1,) * max(count, 0)
    n, w = count // comb(s, a - 1), comb(s, a - 1)
    down, up = (a,) * n + Runs(count - n * w, a - 1, s), (a,) * -(-count // w)
    listed = lambda runs: sum(comb(s, x) for x in runs)
    return down if listed(down) < listed(up) else up


@cache
def reads(count, a, s):
    """For each sharing below the count and each member i of U: the number of the listed value that its point reads, and the sign, or 0."""
    at, sign, start = [np.zeros((0, s), int)], [np.zeros((0, s), int)], 0
    for size in Runs(count, a, s):
        x, y = joins(s, size) if size <= s else np.zeros((2, 1, s), int)
        at, sign, start = at + [x + start], sign + [y], start + comb(s, size)
    return np.concatenate(at)[:count], np.concatenate(sign)[:count], start


class Shape:
    """The public side of a deal."""

    def __init__(d, T, f, a, pid, dealer, use, block, counts):
        d.T, d.f, d.a, d.dealer, d.s, d.counts = T, f, a, dealer, T - f - 2, dict(zip((Prime, Binary), counts))
        d.label, d.U = pid + le(dealer, 2) + bytes([use]) + le(block, 2), [(dealer + 1 + i) % T for i in range(T - f - 2)]
        d.reads = {F: reads(n, a, d.s) for F, n in d.counts.items()}

    def split(d, data, counts):
        """The values of both fields in a listing or a part."""
        first = Prime.size(counts[Prime])
        assert len(data) == first + Binary.size(counts[Binary])
        return {Prime: Prime.dec(data[:first], counts[Prime]), Binary: Binary.dec(data[first:], counts[Binary])}

    def leaf(d, i, part): return H("dealt-part", d.label, le(d.U[i], 2), part).read(64)
    def top(d, node): return H("dealt-root", d.label, node).read(64)
    def read(d, i): return {F: int(np.count_nonzero(sign[:, i])) for F, (_, sign, _) in d.reads.items()}

    def size(d, j):
        """The length of part and path for place j."""
        return sum(F.size(n) for F, n in d.read(d.U.index(j)).items()) + 64 * names.depth(d.s) if j in d.U else 0

    def cut(d, listing):
        """The root, and part and path for each place."""
        D = d.split(listing, {F: x[2] for F, x in d.reads.items()})
        parts = [b"".join(F.enc(D[F][at[sign[:, i] != 0, i]]) for F, (at, sign, _) in d.reads.items()) for i in range(d.s)]
        t = names.tree(d.label, [d.leaf(i, x) for i, x in enumerate(parts)], "dealt-node")
        return d.top(t[1]), [parts[d.U.index(j)] + names.path(t, d.U.index(j)) if j in d.U else b"" for j in range(d.T)]


class Deal(Shape):
    """sigma gives the seed of a group, which is a rising tuple of places. drafts[F] has a row for each sharing, as wedge gives it."""

    def __init__(d, T, f, a, pid, dealer, use, block, counts, sigma):
        super().__init__(T, f, a, pid, dealer, use, block, counts)
        d.drafts, d.listing, others = {}, b"", [j for j in range(T) if j != dealer]
        for F, count in d.counts.items():
            runs, listed, rows = Runs(count, a, d.s), [], [np.zeros((0, T + 1), int)]
            for size in sorted(set(runs), reverse=True):
                groups = (tuple(sorted([dealer, *(others[x] for x in B)])) for B in sets(T - 1, size))
                w = [F.draw(Stream("dealt-mask", sigma(G), G, d.label + bytes([F.byte, f])), runs.count(size)) for G in groups]
                D, points = wedge(F, T, f, dealer, d.U, size, np.array(w).swapaxes(0, 1))
                listed, rows = listed + list(D.ravel()), rows + [points.reshape(-1, T + 1)]
            d.drafts[F], d.listing = np.concatenate(rows)[:count], d.listing + F.enc(listed)
        d.root = d.cut(d.listing)[0]

    def points(d, j, root, data):
        """(T1) at place j on part and path, and then its points in both fields."""
        assert len(data) == d.size(j)
        out = {F: x[:, j + 1].copy() for F, x in d.drafts.items()}
        if j in d.U:
            i = d.U.index(j)
            part, path = data[:len(data) - 64 * names.depth(d.s)], data[len(data) - 64 * names.depth(d.s):]
            assert d.top(names.climb(d.label, i, d.leaf(i, part), path, "dealt-node")) == root
            for F, D in d.split(part, d.read(i)).items():
                sign = d.reads[F][1][:, i]
                out[F][sign != 0] = F.minus(out[F][sign != 0], D * (sign[sign != 0] if F is Prime else 1))
        return out

    def masks(d, root, data):
        """In both fields a row r(0), r(place 0), ..., r(place T - 1) for each sharing, from what each place got."""
        points = [d.points(j, root, x) for j, x in enumerate(data)]
        return tuple(np.stack([d.drafts[F][:, 0]] + [x[F] for x in points], axis=1) for F in (Prime, Binary))
