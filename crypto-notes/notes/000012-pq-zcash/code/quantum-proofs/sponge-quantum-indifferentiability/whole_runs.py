#!/usr/bin/env python3
"""Runs whole distinguishers against a tiny sponge or chain and against the simulator, and prints the
smallest distance between purifications of the two final states. This is the quantity that Theorems 1
and 25 bound. The script uses only the definitions of the two worlds and of the simulators: no
compressed permutation oracle, no intermediate oracle and no isometry.

A state is a list of rows. A row holds the distinguisher's registers, the hidden entries and an amplitude.
"""

from math import lgamma

import numpy as np
from scipy.linalg import hadamard
from scipy.sparse import coo_matrix

CHUNK = 2048
SHIFT, SLOTS = 8, 4  # an entry is (name << SHIFT) | content, with name >= 1; an empty slot is 0


class State:
    def __init__(self, registers, entries, amplitudes):
        self.reg, self.ent, self.amp = registers, entries, amplitudes

    def part(self, mask):
        return State(self.reg[mask], self.ent[mask], self.amp[mask])


def number(*columns):
    """Numbers the distinct rows of a table, and gives one representative of each."""
    table = np.column_stack(columns).astype(np.uint16)
    table = np.pad(table, ((0, 0), (0, -table.shape[1] % 4)))
    words = np.ascontiguousarray(table).view(np.uint64)
    order = np.lexsort(words.T)
    new = np.concatenate([[True], (words[order][1:] != words[order][:-1]).any(axis=1)])[: len(table)]
    index = np.empty(len(table), int)
    index[order] = np.cumsum(new) - 1
    return order[new], index


def join(parts):
    """The sum of several states."""
    parts = [p for p in parts if len(p.amp)]
    reg, ent = np.concatenate([p.reg for p in parts]), np.concatenate([p.ent for p in parts])
    first, index = number(reg, ent)
    amp = np.bincount(index, np.concatenate([p.amp for p in parts]))
    keep = abs(amp) > 1e-13
    return State(reg[first][keep], ent[first][keep], amp[keep])


def take(entries, hit):
    """Removes the entry marked in each row, if any, and returns the rest and that entry (0 if none)."""
    return -np.sort(-np.where(hit, 0, entries), axis=1), (entries * hit).sum(axis=1)


def put(entries, new):
    assert not entries[new > 0, -1].any(), "out of slots"
    entries = entries.copy()
    entries[:, -1] = np.where(new > 0, new, entries[:, -1])
    return -np.sort(-entries, axis=1)


def swap(allowed):
    """The reflection C_B on a register with basis (bottom, 0, 1, ...), for B given as a mask."""
    z = np.concatenate([[1.0], -allowed / max(allowed.sum(), 1) ** 0.5]) * allowed.any()
    return np.eye(len(z)) - np.outer(z, z)


def sandwich(state, rest, index, kind, out, size, tables, entry):
    """Applies M^T (add a value to register out) M to one hidden register of each row.

    index is the register's basis state, 0 for untouched, and rest holds the other entries. tables(row) gives
    the maps M and M^T, on arrays (group, output, index), and the values, for the rows of one kind.
    entry(row, index) turns a basis state back into an entry."""
    others = state.reg.copy()
    others[:, out] = 0
    done = []
    leaders, sort = number(kind)
    for k, leader in enumerate(leaders):
        rows = np.flatnonzero(sort == k)
        first, group = number(others[rows], rest[rows])
        order = np.argsort(group, kind="stable")
        bounds = np.searchsorted(group[order], np.arange(0, len(first) + CHUNK, CHUNK))
        for start, (lo, hi) in enumerate(zip(bounds, bounds[1:])):
            mine, heads = rows[order[lo:hi]], rows[first[CHUNK * start : CHUNK * (start + 1)]]
            before, after, values = tables(leader, heads)
            block = np.zeros((len(heads), size, len(values)))
            block[group[order[lo:hi]] - CHUNK * start, state.reg[mine, out], index[mine]] = state.amp[mine]
            block = after(before(block)[:, np.arange(size)[:, None] ^ values[None, :], np.arange(len(values))[None, :]])
            g, z, i = np.nonzero(abs(block) > 1e-13)
            reg = others[heads[g]]
            reg[:, out] = z
            done.append(State(reg, put(rest[heads[g]], entry(heads[g], i)), block[g, z, i]))
    return done


def matrix(M, values):
    return (lambda block: block @ M.T), (lambda block: block @ M), values


class World:
    """The distinguisher's side. sizes lists the dimensions of its registers, all powers of 2."""

    def __init__(self, sizes):
        self.sizes, self.cost = sizes, 0
        self.state = State(np.zeros((1, len(sizes)), np.int16), np.zeros((1, SLOTS), np.int16), np.ones(1))

    def mix(self, i, matrix=None):
        """A real orthogonal map on register i, by default the Hadamard transform."""
        s, n = self.state, self.sizes[i]
        matrix = hadamard(n) / n**0.5 if matrix is None else matrix
        others = s.reg.copy()
        others[:, i] = 0
        first, group = number(others, s.ent)
        block = np.zeros((len(first), n))
        block[group, s.reg[:, i]] = s.amp
        block = block @ matrix.T
        g, z = np.nonzero(abs(block) > 1e-13)
        reg = others[first[g]]
        reg[:, i] = z
        self.state = State(reg, s.ent[first[g]], block[g, z])

    def add(self, i, value):
        self.state.reg[:, i] ^= value(self.state.reg).astype(np.int16)

    def flip(self, test):
        self.state.amp = np.where(test(self.state.reg), -self.state.amp, self.state.amp)

    def columns(self):
        """The state as a matrix from hidden basis states to the distinguisher's basis states."""
        s = self.state
        first, hidden = number(s.ent)
        shape = (int(np.prod(self.sizes)), len(first))
        return (
            coo_matrix((s.amp, (np.ravel_multi_index(s.reg.T, self.sizes), hidden)), shape=shape).tocsc(),
            s.ent[first],
        )


class Real(World):
    """The primitive is purified. A row's entries are the pairs (x, y) that its branch has read, and stand
    for the normalized superposition of all the permutations, or functions, that contain those pairs."""

    def look(self, s, point, inverse=False):
        """Splits each row by the value at its point. Returns the new state, its source rows and the values."""
        x, y = (s.ent >> SHIFT) - 1, s.ent & (1 << SHIFT) - 1
        side, other = (y, x) if inverse else (x, y)
        known = (side == point[:, None]) & (s.ent > 0)
        free = np.ones((len(point), self.values), bool)
        if self.injective:
            used = np.nonzero(s.ent > 0)
            free[used[0], other[used]] = False
        has = known.any(axis=1)
        free[has] = False
        free[np.flatnonzero(has), (other * known).sum(axis=1)[has]] = True
        row, value = np.nonzero(free)
        pair = (value + 1 << SHIFT | point[row]) if inverse else (point[row] + 1 << SHIFT | value)
        amp = s.amp[row] / free.sum(axis=1)[row] ** 0.5
        return State(s.reg[row], put(s.ent[row], np.where(has[row], 0, pair)), amp), row, value

    def query(self, point, out, inverse=False):
        self.cost += 1
        self.state, _, value = self.look(self.state, point(self.state.reg), inverse)
        self.state.reg[:, out] ^= value.astype(np.int16)

    def hash(self, blocks, out, shift=0):
        """A construction query on the string whose blocks are functions of the registers."""
        self.cost += 2 * len(blocks) - 1
        value = np.zeros(len(self.state.amp), int)
        for block in blocks:
            self.state, _, value = self.look(self.state, self.step(value, block(self.state.reg)))
        self.state.reg[:, out] ^= (self.output(value) << shift).astype(np.int16)

    def density(self):
        A, records = self.columns()
        size = (records > 0).sum(axis=1)
        x, y = records >> SHIFT, records & (1 << SHIFT) - 1
        width, rho = size.max(), np.zeros((A.shape[0], A.shape[0]))
        for lo in range(0, len(size), 512):
            cut = slice(lo, lo + 512)
            common, clash = 0, False
            for i in range(width):
                for j in range(width):
                    both = (x[cut, i, None] > 0) & (x[None, :, j] > 0)
                    sx, sy = x[cut, i, None] == x[None, :, j], y[cut, i, None] == y[None, :, j]
                    common = common + (both & sx & sy)
                    clash = clash | both & (sx != sy if self.injective else sx & ~sy)
            gram = np.where(
                clash, 0, self.overlap(size[cut, None], size[None, :], size[cut, None] + size[None, :] - common)
            )
            rho += A[:, cut] @ (A @ gram.T).T
        return rho


class RealSponge(Real):
    injective = True

    def __init__(self, sizes, r, c, cap):
        super().__init__(sizes)
        self.c, self.values = c, 1 << r + c
        self.log = np.array([lgamma(max(self.values - t, 0) + 1) for t in range(2 * SLOTS + 1)])

    def step(self, value, block):
        return value ^ block << self.c

    def output(self, value):
        return value >> self.c

    def overlap(self, a, b, union):
        return np.exp(self.log[union] - (self.log[a] + self.log[b]) / 2)


class RealChain(Real):
    """Merkle-Damgard on one-bit blocks with start value 0. A point is (chaining value << 1) | block."""

    injective = False

    def __init__(self, sizes, n, length):
        super().__init__(sizes)
        self.values = 1 << n

    def step(self, value, block):
        return value << 1 | block

    def output(self, value):
        return value

    def overlap(self, a, b, union):
        return float(self.values) ** ((a + b) / 2 - union)


class Ideal(World):
    """Strings of one-bit blocks are named 1w in binary, and the point x is named POINT + x."""

    POINT = 16

    def density(self):
        B, _ = self.columns()
        return (B @ B.T).toarray()

    def on_name(self, s, name, kind, out, tables):
        rest, entry = take(s.ent, s.ent >> SHIFT == name[:, None])
        kind = np.column_stack([name] + kind)
        back = lambda row, i: np.where(i > 0, name[row] << SHIFT | i, 0)
        table = lambda row, _: matrix(*tables(kind[row]))
        return sandwich(s, rest, entry & (1 << SHIFT) - 1, kind, out, self.sizes[out], table, back)

    def off_tree(self, s, x, out):
        table = swap(np.ones(self.values)), np.concatenate([[0], np.arange(self.values)])
        return self.on_name(s, self.POINT + x, [], out, lambda k: table)

    @staticmethod
    def least(name, match):
        """The least matching name in each row, or 0."""
        low = np.where(match, name, 1 << 14).min(axis=1)
        return np.where(match.any(axis=1), low, 0)

    def hash(self, blocks, out, shift=0):
        self.cost += 2 * len(blocks) - 1
        name = np.ones(len(self.state.amp), int)
        for block in blocks:
            name = name << 1 | block(self.state.reg)
        self.state = join(self.on_name(self.state, name, [], out, lambda k: self.ask(shift)))


class IdealSponge(Ideal):
    """Section 5, at rate 1. The registers F_w and K_{w,rho} have the joint basis: F_w in the Hadamard basis
    with no entry (indices 0 and 1), and F_w = rho with the entry kappa (index 2 + (rho << c | kappa))."""

    def __init__(self, sizes, r, c, cap, inverse_search=True):
        super().__init__(sizes)
        assert r == 1
        self.c, self.cap, self.values, self.inverse_search = c, cap, 2 << c, inverse_search
        self.fourier = np.eye(2 + self.values)
        self.fourier[:2, :2] = hadamard(2) / 2**0.5
        self.content = np.concatenate([[0, 1 << c], np.arange(self.values)])  # bottom is read as 0

    def ask(self, shift):
        return self.fourier, self.content >> self.c << shift

    def read(self, left_out, add):
        M, K = np.eye(2 + self.values), 1 << self.c
        for rho in (0, 1):
            cell = [rho] + list(range(2 + rho * K, 2 + rho * K + K))
            M[np.ix_(cell, cell)] = swap((np.arange(K) != left_out) * 1.0)
        return M @ self.fourier, self.content ^ add

    def query(self, point, out, inverse=False):
        self.cost += 1
        s, c = self.state, self.c
        p = point(s.reg).astype(int)
        inner = p & (1 << c) - 1
        name, value = s.ent >> SHIFT, (s.ent & (1 << SHIFT) - 1) - 2
        node = (name > 0) & (name < self.POINT) & (value >= 0)
        read = lambda k: self.read(k[1], k[2])
        if not inverse:
            match = node & (value & (1 << c) - 1 == inner[:, None]) & (name < 1 << self.cap)
            parent = np.where(inner == 0, 1, self.least(name, match))
            rho = np.where(inner == 0, 0, ((name == parent[:, None]) * (value >> c)).sum(axis=1))
            on = parent > 0
            child = (parent << 1 | rho ^ p >> c)[on]
            parts = self.on_name(s.part(on), child, [inner[on], 0 * child], out, read)
            parts += self.off_tree(s.part(~on), p[~on], out)
        else:
            w = self.least(name, node & (value == p[:, None])) * self.inverse_search
            start, deep = s.part((w == 2) | (w == 3)), w > 3
            start.reg[:, out] ^= ((w[(w == 2) | (w == 3)] & 1) << c).astype(np.int16)
            parts = [start] + self.on_name(s.part(deep), w[deep] >> 1, [inner[deep], (w[deep] & 1) << c], out, read)
            hit = (name >= self.POINT) & (value + 1 == p[:, None])
            many = (w == 0) & (hit.sum(axis=1) > 1)
            several = s.part(many)
            several.reg[:, out] ^= (self.least(name, hit)[many] - self.POINT).astype(np.int16)
            parts += [several] + self.preimage(
                s.part((w == 0) & ~many), p[(w == 0) & ~many], hit[(w == 0) & ~many], out
            )
        self.state = join(parts)

    def preimage(self, s, y, hit, out):
        """V P' V on the table O."""
        rest, entry = take(s.ent, hit)
        points = np.arange(self.values)

        def table(_, rows):
            free = (rest[rows, :, None] >> SHIFT != self.POINT + points).all(axis=1)
            z = np.column_stack([np.ones(len(rows)), -(free / free.sum(axis=1, keepdims=True) ** 0.5)])[:, None, :]
            reflect = lambda block: block - (block * z).sum(axis=2, keepdims=True) * z
            return reflect, reflect, np.concatenate([[0], points])

        back = lambda row, i: np.where(i > 0, self.POINT + i - 1 << SHIFT | y[row] + 1, 0)
        index = np.where(entry > 0, (entry >> SHIFT) - self.POINT + 1, 0)
        return sandwich(s, rest, index, y[:, None], out, self.sizes[out], table, back)


class IdealChain(Ideal):
    """Section 8. The inputs are the strings of the given length. K_w has the basis (bottom, values), and
    F_w is held in the Hadamard basis."""

    def __init__(self, sizes, n, length, search=True):
        super().__init__(sizes)
        self.values, self.length, self.search = 1 << n, length, search

    def ask(self, shift):
        return hadamard(self.values) / self.values**0.5, np.arange(self.values) << shift

    def read(self, k):
        if k[0] >> self.length:
            return self.ask(0)
        return swap((np.arange(self.values) != k[1]) * 1.0), np.concatenate([[0], np.arange(self.values)])

    def query(self, point, out):
        self.cost += 1
        s = self.state
        p = point(s.reg).astype(int)
        slot = p >> 1
        name, value = s.ent >> SHIFT, (s.ent & (1 << SHIFT) - 1) - 1
        match = (name > 0) & (name < 1 << self.length) & (value == slot[:, None]) & self.search
        parent = np.where(slot == 0, 1, self.least(name, match))
        on = parent > 0
        left_out = np.where(slot == 0, -1, slot)
        parts = self.on_name(s.part(on), (parent << 1 | p & 1)[on], [left_out[on]], out, self.read)
        self.state = join(parts + self.off_tree(s.part(~on), p[~on], out))


def distance(rho, sigma):
    """The least Euclidean distance between purifications."""
    used = np.flatnonzero(rho.diagonal() > 1e-15)
    rho, sigma = rho[np.ix_(used, used)], sigma[np.ix_(used, used)]
    w, v = np.linalg.eigh(rho)
    root = v[:, w > 1e-12] * w[w > 1e-12] ** 0.5
    fidelity = np.sqrt(np.clip(np.linalg.eigvalsh(root.T @ sigma @ root), 0, None)).sum()
    return max(2 - 2 * fidelity, 0) ** 0.5


# ---- distinguishers, on two message bits A and B and two value registers U and V

A, B, U, V = range(4)
reg = lambda i: lambda R: R[:, i].astype(int)


class Steps:
    """The points of the first three blocks, for a sponge of capacity c (rate 1) or for a chain."""

    def __init__(self, c=None):
        self.first = (lambda R: R[:, A].astype(int) << c) if c else reg(A)
        self.second = (
            (lambda R: R[:, U] ^ R[:, B].astype(int) << c) if c else (lambda R: R[:, U].astype(int) << 1 | R[:, B])
        )
        self.third = (
            (lambda R: R[:, V] ^ R[:, A].astype(int) << c) if c else (lambda R: R[:, V].astype(int) << 1 | R[:, A])
        )
        self.shift = c or 0


def follow_erase_hash(w, p):
    """Computes both blocks, erases the first value, and cancels the output with a construction query."""
    w.mix(A), w.mix(B)
    w.query(p.first, U), w.query(p.second, V), w.query(p.first, U)
    w.hash([reg(A), reg(B)], V, p.shift)


def follow_erase_follow(w, p):
    """Erases the first value, turns the first block, and follows the new message into the same registers."""
    w.mix(A), w.mix(B)
    w.query(p.first, U), w.query(p.second, V), w.query(p.first, U)
    w.mix(A, np.array([[0.8, -0.6], [0.6, 0.8]]))
    w.query(p.first, U), w.query(p.second, V)


def hash_follow(w, p):
    """A construction query first, which the simulator does not see."""
    w.mix(A), w.mix(B)
    w.hash([reg(A), reg(B)], V, p.shift)
    w.query(p.first, U), w.query(p.second, V), w.query(p.first, U)


def guess_first(w, p):
    """Queries the second block at all values of U, marks the right guess, and repeats the query."""
    w.mix(U)
    w.query(p.second, V)
    w.query(p.first, U), w.flip(lambda R: R[:, U] == 0), w.query(p.first, U)
    w.query(p.second, V)


def three_blocks(w, p):
    """Follows the string A, 1, A with two value registers, erasing the first value to make room for the third."""
    w.mix(A), w.add(B, lambda R: 1 + 0 * R[:, B])
    w.query(p.first, U), w.query(p.second, V), w.query(p.first, U)
    w.query(p.third, U)
    w.hash([reg(A), reg(B), reg(A)], U, p.shift)


def erase_invert(w, p):
    """Erases the first value and gets it back from the second by an inverse query."""
    w.mix(A), w.mix(B)
    w.query(p.first, U), w.query(p.second, V), w.query(p.first, U)
    w.query(reg(V), U, True)
    w.add(U, lambda R: R[:, B] << p.shift)
    w.query(p.first, U)


def there_and_back(w, p):
    """A forward query at all points, whose input an inverse query then erases."""
    w.mix(U)
    w.query(reg(U), V), w.query(reg(V), U, True)


def invert_first(w, p):
    """An inverse query at all points, then the first block, then the forward query that undoes the first."""
    w.mix(V)
    w.query(reg(V), U, True)
    w.hash([reg(A)], B)
    w.query(reg(U), V)


def compare(label, run, cases, control=False):
    """Prints one line. The distance must fall at the last step in c, and for a control it must rise."""
    cells, found = [], []
    for c, real, ideal, steps in cases:
        run(real, steps), run(ideal, steps)
        d = distance(real.density(), ideal.density())
        assert abs(np.linalg.norm(ideal.state.amp) - 1) < 1e-9, "the simulator is not unitary"
        ideal.state = None
        found.append(d)
        cells.append("c %d: %.3f (%.2f)" % (c, d, d * 2 ** (c / 2)))
    print("%-40s cost %d   %s" % (label, real.cost, "   ".join(cells)), flush=True)
    assert len(found) < 2 or (found[-1] > found[-2]) == control


def sponges(capacities, cap=2, **option):
    return [
        (
            c,
            RealSponge([2, 2, 2 << c, 2 << c], 1, c, cap),
            IdealSponge([2, 2, 2 << c, 2 << c], 1, c, cap, **option),
            Steps(c),
        )
        for c in capacities
    ]


def chains(widths, length=2, **option):
    return [
        (
            n,
            RealChain([2, 2, 1 << n, 1 << n], n, length),
            IdealChain([2, 2, 1 << n, 1 << n], n, length, **option),
            Steps(),
        )
        for n in widths
    ]


if __name__ == "__main__":
    print("distance between the final states, and in brackets its ratio to 2^(-c/2)")
    for run, widths, length in (
        (follow_erase_hash, (2, 3, 4), 2),
        (hash_follow, (2, 3), 2),
        (follow_erase_follow, (2, 3), 2),
        (guess_first, (2, 3, 4, 5), 2),
        (three_blocks, (2, 3), 3),
    ):
        compare("chain, " + run.__name__, run, chains(widths, length))
    for run, capacities, cap in (
        (follow_erase_hash, (2, 3, 4), 2),
        (hash_follow, (2, 3), 2),
        (follow_erase_follow, (2,), 2),
        (guess_first, (2, 3), 2),
        (three_blocks, (2,), 3),
        (erase_invert, (2, 3), 2),
        (there_and_back, (2, 3, 4), 2),
        (invert_first, (2, 3), 2),
    ):
        compare("sponge, " + run.__name__, run, sponges(capacities, cap))
    print("controls")
    compare("chain, no search", follow_erase_hash, chains((2, 3, 4), search=False), control=True)
    compare("sponge, no search on inverse queries", erase_invert, sponges((2, 3), inverse_search=False), control=True)
