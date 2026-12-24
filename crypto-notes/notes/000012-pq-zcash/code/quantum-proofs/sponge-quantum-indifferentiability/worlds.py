"""The two worlds of the proof on tiny parameters: databases, the intermediate oracle H, the simulator S
and the maps T, for a sponge (Sections 5 and 6) and for a chain over a random function (Section 8).

The output register is held in the Fourier basis, so a query multiplies by a sign (-1)^(eta . answer),
and every operator is a real symmetric matrix for each eta.

A state of the registers G and O, or of the ideal world, is kept by *sectors*. A sector is a pair
(tree, points) with one array axis for each string of the tree and then one for each point at which
O has an entry. In the ideal world the axis of a string w is the space H_w, with |0_w> at index 0,
and the tree is the prefix closure of the strings that are not in |0_w>.
"""

import itertools
from collections import defaultdict
from functools import lru_cache

import numpy as np
from scipy.linalg import hadamard
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import LinearOperator, eigsh


def sign(eta, v):
    return -1.0 if bin(eta & v).count("1") & 1 else 1.0


def swap(n, allowed):
    """C_B on a register with basis (bottom, 0, ..., n-1)."""
    z = np.zeros(n + 1)
    if allowed:
        z[0] = 1
        z[[1 + b for b in allowed]] = -len(allowed) ** -0.5
    return np.eye(n + 1) - np.outer(z, z)


@lru_cache(None)
def cached_sandwich(n, allowed, eta):
    C = swap(n, allowed)
    return C @ np.diag([1.0] + [sign(eta, v) for v in range(n)]) @ C


def sandwich(n, allowed, eta):
    """C_B P C_B, where P gives the value v the sign (-1)^(eta . v) and fixes bottom."""
    return cached_sandwich(n, tuple(allowed), eta)


def along(matrix, array, axis):
    return np.moveaxis(np.tensordot(matrix, array, axes=(1, axis)), 0, axis)


def internal(w, tree):
    return any(v[:-1] == w for v in tree)


class Mode:
    """What the sponge and the chain share. Strings are tuples of blocks. Options switch off one clause."""

    def __init__(self, leaf_map="U'", internal_map="U", leave_out=True, avoid=True):
        self.leaf_map, self.internal_map, self.leave_out, self.avoid = leaf_map, internal_map, leave_out, avoid

    # ---- databases, as dictionaries from points to values

    def strings_of(self, J):
        """The strings whose whole chain lies in J, each with its point."""
        found, front = {}, [((), None)]
        while front:
            v, value = front.pop()
            for w in self.children(v):
                x = self.point(w, value)
                if x in J:
                    found[w] = x
                    front.append((w, J[x]))
        return found

    def reached_by(self, J, x):
        """The strings that reach the point x using pairs of J."""
        parents = [((), None)] + [(v, J[p]) for v, p in self.strings_of(J).items()]
        return [w for v, value in parents for w in self.children(v) if self.point(w, value) == x]

    def collision_free(self, J):
        inner = [self.inner(J[x]) for w, x in self.strings_of(J).items() if self.has_inner(w)]
        return 0 not in inner and len(set(inner)) == len(inner)

    def allowed_values(self, J, x):
        """The set B of Definition 13, for the rest J of the database."""
        if not (self.avoid and any(self.has_inner(w) for w in self.reached_by(J, x))):
            return list(range(self.values))
        L = {0} | {self.slot(p) for p in J}
        L |= {self.inner(J[p]) for w, p in self.strings_of(J).items() if self.has_inner(w)}
        return [y for y in range(self.values) if self.inner(y) not in L]

    def forward_H(self, J, x, eta):
        rest = {p: y for p, y in J.items() if p != x}
        M = sandwich(self.values, self.allowed_values(rest, x), eta)
        column = M[:, 1 + J[x] if x in J else 0]
        return [(rest if i == 0 else {**rest, x: i - 1}, a) for i, a in enumerate(column) if abs(a) > 1e-14]

    def file(self, J):
        """The sector and the array index of a collision-free database."""
        strings = self.strings_of(J)
        tree = tuple(sorted(strings))
        others = tuple(sorted(set(J) - set(strings.values())))
        return (tree, others), tuple(J[strings[w]] for w in tree) + tuple(J[x] for x in others)

    def databases(self, t, off_tree):
        """Collision-free databases with at most t pairs, whose list of pairs off the tree satisfies off_tree."""
        for size in range(t + 1):
            for domain in itertools.combinations(range(self.points), size):
                for image in itertools.product(range(self.values), repeat=size):
                    J = dict(zip(domain, image))
                    rooted = set(self.strings_of(J).values())
                    if off_tree([(x, y) for x, y in J.items() if x not in rooted]) and self.collision_free(J):
                        yield J

    # ---- the maps T and T_w on sectors

    def factor(self, w, tree, moved=None):
        name = "iota" if w == moved else self.internal_map if internal(w, tree) else self.leaf_map
        return self.maps(w)[name][:, 1:]

    def T(self, state, moved=None, adjoint=False):
        out = {}
        for (tree, others), array in state.items():
            for axis, w in enumerate(tree):
                W = self.factor(w, tree, moved)
                array = along(W.T if adjoint else W, array, axis)
            out[tree, others] = array
        return out

    # ---- the simulator on sectors

    def on_string(self, out, key, array, w, matrix):
        """Apply a matrix to H_w, and add the result to out."""
        tree, others = key
        for v in (w[:i] for i in range(1, len(w) + 1)):
            if v not in tree:  # give v an axis, in the state |0_v>
                tree = tuple(sorted(tree + (v,)))
                start = np.zeros(self.maps(v)["U"].shape[0])
                start[0] = 1
                array = np.moveaxis(np.multiply.outer(start, array), 0, tree.index(v))
        self.settle(out, (tree, others), along(matrix, array, tree.index(w)), w)

    def settle(self, out, key, array, w):
        """Move the part in which the leaf w is in |0_w> to the smaller tree, and go on with its parent."""
        tree, others = key
        if w and not internal(w, tree):
            index = (slice(None),) * tree.index(w) + (0,)
            self.settle(out, (tuple(v for v in tree if v != w), others), array[index].copy(), w[:-1])
            array[index] = 0
        out[key] += array

    def on_point(self, out, key, array, x, eta):
        """C P C on the register O_x."""
        tree, others = key
        M = sandwich(self.values, range(self.values), eta)
        wide = tuple(sorted(set(others) | {x}))
        axis = len(tree) + wide.index(x)
        full = along(M[:, 1:], array, axis) if x in others else np.moveaxis(np.multiply.outer(M[:, 0], array), 0, axis)
        out[tree, tuple(p for p in wide if p != x)] += full[(slice(None),) * axis + (0,)]
        out[tree, wide] += full[(slice(None),) * axis + (slice(1, None),)]

    def split(self, key, array, matches):
        """Yield (alpha, Pi_alpha array) for the least match alpha, and (None, rest). A match is (w, index, data)."""
        array = array.copy()
        for match in matches:
            index = (slice(None),) * key[0].index(match[0]) + (match[1],)
            part = np.zeros_like(array)
            part[index] = array[index]
            array[index] = 0
            yield match, part
        yield None, array

    def forward_S(self, state, x, eta):
        out = defaultdict(float)
        for key, array in state.items():
            start = self.start_string(x)
            if start:
                self.on_string(out, key, array, start, self.read(start, eta, 0))
                continue
            for match, part in self.split(key, array, self.forward_matches(key[0], x)):
                if match:
                    self.on_string(out, key, part, match[2], self.read(match[2], eta, self.slot(x)))
                else:
                    self.on_point(out, key, part, x, eta)
        return out


class Sponge(Mode):
    """A state is (outer << c) | inner. H_w has the basis: (rho, bottom) in the Fourier basis, *, (rho, kappa)."""

    def __init__(self, r, c, cap, **options):
        super().__init__(**options)
        self.r, self.c, self.cap = r, c, cap
        self.points = self.values = 1 << (r + c)
        R, K, N = 1 << r, 1 << c, self.values
        self.first = R + 1  # index in H_w of the value 0
        self.fourier = np.eye(self.first + N)
        self.fourier[:R, :R] = hadamard(R) / R**0.5
        U, iota = np.zeros((self.first + N, N + 1)), np.zeros((self.first + N, N + 1))
        U[R, 0] = 1
        for rho in range(R):
            U[np.ix_(self.cell(rho), range(1 + rho * K, 1 + rho * K + K))] = swap(K, range(K))[:, 1:]
        iota[self.first :, 1:] = np.eye(N)
        U = self.fourier @ U
        self.local = {"U": U, "U'": U @ swap(N, range(N)), "iota": iota}

    def cell(self, rho):
        """The indices of K_{w,rho}: bottom, then the inner parts."""
        K = 1 << self.c
        return [rho] + list(range(self.first + rho * K, self.first + rho * K + K))

    def maps(self, w):
        return self.local

    def inner(self, y):
        return y & ((1 << self.c) - 1)

    slot = inner

    def has_inner(self, w):
        return True

    def children(self, v):
        return [v + (m,) for m in range(1 << self.r)] if len(v) < self.cap else []

    def point(self, w, parent_value):
        return (parent_value or 0) ^ (w[-1] << self.c)

    def start_string(self, x):
        return (x >> self.c,) if self.inner(x) == 0 else None

    @lru_cache(None)
    def read(self, w, eta, left_out=None, add=0, flag=1.0):
        """R_w of Definition 12, with g(y) = y xor add. flag = -1 gives the marked form at flag phase -1."""
        K = 1 << self.c
        allowed = [k for k in range(K) if not (self.leave_out and k == left_out)]
        M, C = np.eye(self.first + self.values), swap(K, allowed)
        for rho in range(1 << self.r):
            signs = [flag * sign(eta, (rho << self.c | k) ^ add) for k in [0] + list(range(K))]
            M[np.ix_(self.cell(rho), self.cell(rho))] = C @ np.diag(signs) @ C
        return self.fourier @ M @ self.fourier

    def forward_matches(self, tree, x):
        return [
            (w, self.first + (rho << self.c | self.inner(x)), w + ((x >> self.c) ^ rho,))
            for w in tree
            if len(w) < self.cap
            for rho in range(1 << self.r)
        ]

    def inverse_matches(self, tree, y):
        return [(w, self.first + y, None) for w in tree]

    def inverse_H(self, J, y, eta):
        rooted = set(self.strings_of(J).values())
        hits = sorted(x for x in J if J[x] == y)
        if rooted & set(hits):
            return [(J, sign(eta, min(rooted & set(hits))))]
        if len(hits) > 1:
            return [(J, sign(eta, hits[0]))]
        rest = {x: v for x, v in J.items() if v != y}
        allowed = [x for x in range(self.points) if x not in rest and not (self.avoid and self.reached_by(rest, x))]
        M = sandwich(self.points, allowed, eta)
        column = M[:, 1 + hits[0] if hits else 0]
        return [(rest if i == 0 else {**rest, i - 1: y}, a) for i, a in enumerate(column) if abs(a) > 1e-14]

    def inverse_S(self, state, y, eta, most=99):
        """Sectors with more than most axes are left out of the result."""
        out, groups = defaultdict(float), defaultdict(dict)
        for key, array in state.items():
            tree, others = key
            for match, part in self.split(key, array, self.inverse_matches(tree, y)):
                if match:
                    w, add = match[0], match[0][-1] << self.c
                    if len(w) == 1:
                        out[key] += sign(eta, add) * part
                    else:
                        self.on_string(out, key, part, w[:-1], self.read(w[:-1], eta, self.inner(y), add))
                    continue
                if not part.any():
                    continue
                # no match in K: sort by the entries of O that equal y
                grids = np.ix_(*[np.arange(n) for n in part.shape])[len(tree) :]
                count = sum((g == y) * 1 for g in grids) + np.zeros(part.shape, int)
                groups[key][None] = part * (count == 0)
                several = part * (count > 1)
                for i, x in enumerate(others):
                    index = (slice(None),) * (len(tree) + i) + (y,)
                    groups[tree, others[:i] + others[i + 1 :]][x] = (part * (count == 1))[index]
                    least = np.zeros_like(several)
                    least[index] = several[index]
                    several[index] = 0
                    out[key] += sign(eta, x) * least
        for (tree, others), parts in groups.items():  # V P' V on each rest
            if not any(a.any() for a in parts.values()):
                continue
            allowed = [x for x in range(self.points) if x not in others]
            M = sandwich(self.points, allowed, eta)
            if len(tree) + len(others) >= most:
                M = M[:1]
            mixed = sum(np.multiply.outer(M[:, 0 if x is None else 1 + x], a) for x, a in parts.items())
            out[tree, others] += mixed[0]
            for x in allowed if len(tree) + len(others) < most else []:
                wide = tuple(sorted(others + (x,)))
                placed = np.zeros(mixed.shape[1:] + (self.values,))
                placed[..., y] = mixed[1 + x]
                out[tree, wide] += np.moveaxis(placed, -1, len(tree) + wide.index(x))
        return out

    def cpO(self, J, point, eta, inverse):
        """One query to the compressed permutation oracle, on a record."""
        if inverse:
            flip = lambda D: {y: x for x, y in D.items()}
            return [(flip(D), a) for D, a in self.cpO(flip(J), point, eta, False)]
        rest = {x: y for x, y in J.items() if x != point}
        allowed = [y for y in range(self.values) if y not in rest.values()]
        M = sandwich(self.values, allowed, eta)
        column = M[:, 1 + J[point] if point in J else 0]
        return [(rest if i == 0 else {**rest, point: i - 1}, a) for i, a in enumerate(column) if abs(a) > 1e-14]


class Chain(Mode):
    """Merkle-Damgard on one-bit blocks with start value 0, values of n bits of which c are passed on,
    and a prefix-free set of inputs. A point is (slot << 1) | block."""

    def __init__(self, n, c, inputs, **options):
        super().__init__(**options)
        self.c, self.last = c, set(inputs)
        self.strings = {w[:i] for w in inputs for i in range(1, len(w) + 1)}
        self.points, self.values = 2 << c, 1 << n
        M = self.values
        C = swap(M, range(M))
        # inner strings: bottom, *, values; last strings: values in the Fourier basis, *
        U, iota = np.zeros((M + 2, M + 1)), np.zeros((M + 2, M + 1))
        U[1, 0] = 1
        U[np.ix_([0] + list(range(2, M + 2)), range(1, M + 1))] = C[:, 1:]
        iota[2:, 1:] = np.eye(M)
        self.inner_maps = {"U": U, "U'": U @ C, "iota": iota}
        self.fourier = np.eye(M + 1)
        self.fourier[:M, :M] = hadamard(M) / M**0.5
        U = np.zeros((M + 1, M + 1))
        U[M, 0] = 1
        U[:M, 1:] = self.fourier[:M, :M]
        self.last_maps = {"U": U, "U'": U @ C}

    def maps(self, w):
        return self.last_maps if w in self.last else self.inner_maps

    def inner(self, y):
        return y & ((1 << self.c) - 1)

    def slot(self, x):
        return x >> 1

    def has_inner(self, w):
        return w not in self.last

    def children(self, v):
        return [w for w in (v + (0,), v + (1,)) if w in self.strings]

    def point(self, w, parent_value):
        return self.inner(parent_value or 0) << 1 | w[-1]

    def start_string(self, x):
        return (x,) if (x,) in self.strings and x < 2 else None

    @lru_cache(None)
    def read(self, w, eta, left_out=None):
        M = self.values
        if w in self.last:
            return self.fourier @ np.diag([sign(eta, y) for y in range(M)] + [1.0]) @ self.fourier
        allowed = [y for y in range(M) if not (self.leave_out and self.inner(y) == left_out)]
        R, cell = np.eye(M + 2), [0] + list(range(2, M + 2))
        R[np.ix_(cell, cell)] = sandwich(M, allowed, eta)
        return R

    def forward_matches(self, tree, x):
        if self.slot(x) == 0:
            return []
        hit = [2 + y for y in range(self.values) if self.inner(y) == self.slot(x)]
        return [(v, hit, v + (x & 1,)) for v in tree if v + (x & 1,) in self.strings]


class Space:
    """A numbering of filed databases. The first ones span the domain of the maps that we measure."""

    def __init__(self, mode, domain):
        self.mode, self.number, self.filed = mode, {}, []
        self.domain = list(domain)
        for J in self.domain:
            self.add(J)

    def add(self, J):
        name = tuple(sorted(J.items()))
        if name not in self.number:
            assert self.mode.collision_free(J), "left the collision-free databases"
            self.number[name] = len(self.filed)
            self.filed.append(self.mode.file(J))
        return self.number[name]

    def matrix(self, query):
        """The matrix of a query on the domain. Afterward the numbering is complete."""
        entries = [(self.add(D), i, a) for i, J in enumerate(self.domain) for D, a in query(J)]
        rows, columns, data = zip(*entries)
        sectors = defaultdict(lambda: ([], []))
        for i, (key, index) in enumerate(self.filed):
            sectors[key][0].append(i)
            sectors[key][1].append(index)
        self.sectors = {
            key: (np.array(rows_), tuple(np.array(index).reshape(len(rows_), -1).T))
            for key, (rows_, index) in sectors.items()
        }
        return coo_matrix((data, (rows, columns)), shape=(len(self.filed), len(self.domain))).tocsr()

    def spread(self, vector):
        """From a vector on the numbered databases to sectors."""
        vector = np.concatenate([vector, np.zeros(len(self.filed) - len(vector))])
        state = {}
        for key, (rows, index) in self.sectors.items():
            if vector[rows].any():
                state[key] = np.zeros((self.mode.values,) * len(index))
                state[key][index] = vector[rows] if index else vector[rows][0]
        return state

    def gather(self, state):
        vector = np.zeros(len(self.filed))
        for key, array in state.items():
            if key in self.sectors:
                rows, index = self.sectors[key]
                vector[rows] = array[index]
        return vector


def combine(a, b, scale=-1.0):
    return {key: a.get(key, 0) + scale * b.get(key, 0) for key in set(a) | set(b)}


def length(state):
    return sum(float(np.sum(np.square(a))) for a in state.values()) ** 0.5


def norm(n, gram):
    """The operator norm of A, given the map v -> A* A v on vectors of length n."""
    start = np.cos(np.arange(n) + 1.0)
    if np.linalg.norm(gram(start)) < 1e-12:
        return 0.0
    top = eigsh(
        LinearOperator((n, n), gram), k=1, which="LA", v0=start, ncv=min(n - 1, 12), tol=1e-3, return_eigenvectors=False
    )
    return max(top[0], 0) ** 0.5
