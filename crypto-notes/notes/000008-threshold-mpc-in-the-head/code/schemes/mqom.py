"""MQOM 3.0 at level 1 as a selection signature.

Algorithm numbers refer to the specification. The last hash H is Hash4, the
string mu is Hash3(msg), and iota is the presignature identifier
Hash2(pk, com1, Hash1(alphas)). The hidden value a holds the pairs
(alpha0, alpha1) of the last two repetitions.

In both variants a right child is the left child plus the parent. With
correlated trees (ct) each repetition has its own tree, whose root is the
first 128 bits of the key and whose node 2 is drawn at random. With one tree
(ot) the root is drawn at random.
"""
import hashlib
from dataclasses import dataclass
from functools import cache

import numpy as np

from . import cipher, field, tree
from .selection import Challenge, SelectionSignature


@dataclass(frozen=True)
class Parameters:
    base_bits: int   # bits of an element of the base field F
    n: int           # unknowns and equations over F
    tau: int         # repetitions
    log_leaves: int  # log2 of the number N of leaves of a repetition
    w: int           # grinding parameter; w - 1 bits are tested
    t_open: int      # nodes in an opening of the one tree; 0 for correlated trees


SETS = {
    "mqom-gf16-fast-ct": Parameters(4, 64, 17, 8, 9, 0),
    "mqom-gf16-fast-ot": Parameters(4, 64, 17, 8, 9, 119),
    "mqom-gf16-short-ct": Parameters(4, 64, 12, 11, 8, 0),
    "mqom-gf16-short-ot": Parameters(4, 64, 12, 11, 8, 120),
    "mqom-gf2-shorter-ct": Parameters(1, 160, 10, 12, 18, 0),
    "mqom-gf2-shorter-ot": Parameters(1, 160, 10, 13, 8, 110),
}

# Values of the selector in TweakSalt.
COMMIT_FIRST, COMMIT_SECOND, DERIVE, EXPAND = range(4)


def xof(index, *parts, length=32):
    """XOF_index of the specification; Hash_index for the default length."""
    return hashlib.shake_128(bytes([index]) + b"".join(parts)).digest(length)


def xor_sum(array, axis=0):
    return np.bitwise_xor.reduce(array, axis=axis)


def psi(blocks):
    """The orthomorphism (left, right) -> (left + right, left) on rows of 16 bytes."""
    return np.concatenate([blocks[..., :8] ^ blocks[..., 8:], blocks[..., :8]], axis=-1)


def gray(i):
    return i ^ (i >> 1)


class ExtensionField:
    """GF(2^8) or GF(2^16), on integer arrays, by tables of logarithms.

    GF(2^8) = GF(2)[xi] / (xi^8 + xi^4 + xi^3 + xi + 1) and GF(2^16) =
    GF(2^8)[nu] / (nu^2 + nu + xi^5). The integer e0 + 256 e1 stands for e0 + e1 nu.
    """

    def __init__(self, bits):
        self.dtype = np.dtype("u1" if bits == 8 else "<u2")
        order = (1 << bits) - 1
        for generator in range(2, order):
            powers = [1, generator]
            while powers[-1] != 1:
                powers.append(self._slow_mul(powers[-1], generator))
            if len(powers) == order + 1:
                break
        # The logarithm of 0 is set so large that every sum with it reads a zero entry.
        self.exp = np.zeros(4 * order + 1, self.dtype)
        self.exp[:2 * order] = powers[:-1] * 2
        self.log = np.full(order + 1, 2 * order, np.int32)
        self.log[powers[:-1]] = np.arange(order)
        # GF(16) = GF(2)[rho] / (rho^4 + rho + 1) embeds by rho -> xi^7 + xi^6 + xi^5.
        rho = [1]
        for _ in range(3):
            rho.append(self._mul_256(rho[-1], 0xE0))
        self.lift_16 = np.zeros(16, self.dtype)
        for value in range(16):
            for j in range(4):
                self.lift_16[value] ^= rho[j] * (value >> j & 1)

    @staticmethod
    @cache
    def _mul_256(a, b):
        result = 0
        for _ in range(8):
            result ^= a * (b & 1)
            b >>= 1
            a <<= 1
            a ^= 0x11B * (a >> 8)
        return result

    def _slow_mul(self, a, b):
        mul = self._mul_256
        a0, a1, b0, b1 = a & 255, a >> 8, b & 255, b >> 8
        top = mul(a1, b1)
        return (mul(a0, b0) ^ mul(top, 0x20)) | (mul(a0, b1) ^ mul(a1, b0) ^ top) << 8

    def mul(self, a, b):
        return self.exp[self.log[a] + self.log[b]]

    def dot(self, a, b):
        """Sum of products along the last axis."""
        return xor_sum(self.mul(a, b), axis=-1)

    def parse(self, data):
        return np.frombuffer(bytes(data), self.dtype)


extension_field = cache(ExtensionField)


class MQOM(SelectionSignature):
    hidden_length = 4

    def __init__(self, name, compact=False):
        p = SETS[name]
        self.name, self.compact, self.p = name, compact, p
        self.one_tree = p.t_open > 0
        self.tau, self.leaves = p.tau, 1 << p.log_leaves
        ext_bits = 8 if self.leaves <= 256 else 16
        self.ext = extension_field(ext_bits)
        self.equations = p.n * p.base_bits // ext_bits
        self.eta = 128 // ext_bits
        self.key_bytes = p.n * p.base_bits // 8
        self.pk_bytes = 32 + self.key_bytes
        self.masked_bytes = self.key_bytes - (0 if self.one_tree else 16)
        self.stream_blocks = -(-(self.key_bytes + 16) // 16)
        self.tweak_bytes = 3 if self.one_tree else 2
        self.answer_length = p.t_open or p.tau * p.log_leaves
        self.signature_bytes = 52 + 16 * self.answer_length + p.tau * (48 + self.masked_bytes)
        self.tree_count = 1 if self.one_tree else p.tau
        self.tree_leaves = p.tau * self.leaves // self.tree_count
        if not compact:
            self.table_length = 1 + self.tree_count * (self.tree_leaves - 1)
        elif self.one_tree:
            self.sketch = tree.Sketch(self.tree_leaves, p.tau, half=True)
            self.table_length = self.sketch.length
        else:
            self.table_length = 1 + p.tau * p.log_leaves
        self.last_tree = None
        self._equations_of = {}

    # Keys (Algorithms 1, 2 and 36)

    def lift(self, data):
        """Rows of bytes that encode vectors over F, as vectors over the extension field."""
        if self.p.base_bits == 1:
            return np.unpackbits(data, axis=-1, bitorder="little").astype(self.ext.dtype)
        nibbles = np.stack([data & 15, data >> 4], axis=-1)
        return self.ext.lift_16[nibbles.reshape(*data.shape[:-1], -1)]

    def expand_equations(self, seed):
        """The lower triangular matrices A and the vectors b of the public key."""
        if seed not in self._equations_of:
            n = self.p.n
            count = n + n * (n + 1) // 2
            blocks = -(-count * self.ext.dtype.itemsize // 16)
            counters = field.from_ints(range(blocks))
            A = np.zeros((self.equations, n, n), self.ext.dtype)
            b = np.zeros((self.equations, n), self.ext.dtype)
            for i in range(self.equations):
                key = xof(0, seed, i.to_bytes(2, "little"), length=16)
                stream = self.ext.parse(cipher.encrypt(key, counters))
                A[i][np.tril_indices(n)] = stream[:count - n]
                b[i] = stream[count - n:count]
            self._equations_of = {seed: (A, b)}
        return self._equations_of[seed]

    def gen(self, rng):
        key, seed = rng(self.key_bytes), rng(32)
        A, b = self.expand_equations(seed)
        x = self.lift(np.frombuffer(key, np.uint8))
        y = self.ext.dot(self.ext.dot(A, x) ^ b, x)
        pk = seed + y.tobytes()
        return pk + key, pk

    # Seeds and trees (Algorithms 21 to 35)

    def tweak_salt(self, salt, selector, index):
        """The AES key for a role: the salt with its last bytes replaced by a tweak."""
        tweak = (selector + 4 * index).to_bytes(self.tweak_bytes, "little")
        return salt[:-self.tweak_bytes] + tweak

    def node_key(self, salt, t, node):
        """The key under which a node of tree t gives its left child."""
        index = node if self.one_tree else t + 64 * (node.bit_length() - 1)
        return self.tweak_salt(salt, DERIVE, index)

    def expander(self, salt, t):
        """The function from nodes of one depth of tree t to their children."""
        def expand(nodes, parents):
            if self.one_tree:
                keys = field.vector(b"".join(self.node_key(salt, t, int(v)) for v in nodes))
                out = cipher.encrypt_each(keys, parents[:, None, :])[:, 0]
            else:
                out = cipher.encrypt(self.node_key(salt, t, int(nodes[0])), parents)
            left = out ^ psi(parents)
            return left, left ^ parents
        return expand

    def expand_tree(self, salt, t, nodes, values):
        """The array of the values of tree t below the given nodes, and zero elsewhere."""
        array = np.zeros((2 * self.tree_leaves, 16), np.uint8)
        known = np.zeros(2 * self.tree_leaves, bool)
        array[nodes], known[nodes] = values, True
        tree.fill(array, known, self.expander(salt, t))
        return array

    def leaf_nodes(self, e):
        """The tree of repetition e and the node numbers of its N leaves."""
        if not self.one_tree:
            return e, self.leaves + np.arange(self.leaves)
        total = self.tree_leaves
        bottom = 1 << (total - 1).bit_length()  # the first node of the greatest depth
        deep = 2 * total - bottom               # the number of leaves of that depth
        index = self.tau * np.arange(self.leaves) + e
        return 0, np.where(index < deep, bottom + index, total + index - deep)

    def hidden_leaves(self, hidden):
        """For each tree, the node numbers of its hidden leaves."""
        result = [[] for _ in range(self.tree_count)]
        for e, i in enumerate(hidden):
            t, nodes = self.leaf_nodes(e)
            result[t].append(int(nodes[i]))
        return result

    def covers(self, ch):
        """For each tree, the open children of hidden nodes, from the root down."""
        return [tree.cover(leaves) for leaves in self.hidden_leaves(ch.hidden)]

    def path_nodes(self, ch):
        """For each tree, the nodes whose values a signature lists, in its order."""
        if not self.one_tree:
            return [nodes[::-1] for nodes in self.covers(ch)]
        # Algorithm 27: open nodes are replaced by their children until there are t_open.
        hidden = tree.hidden_nodes(self.hidden_leaves(ch.hidden)[0])
        size = len(hidden) - 2 * self.tau + 1
        path, stack = [], [1]
        while stack:
            node = stack.pop()
            inner = node < self.tree_leaves
            if node not in hidden:
                if size == self.p.t_open or not inner:
                    path.append(node)
                    continue
                size += 1
            if inner:
                stack += [2 * node + 1, 2 * node]
        return [path]

    def commit_seeds(self, salt, e, seeds):
        halves = [cipher.encrypt(self.tweak_salt(salt, selector, e), seeds) ^ psi(seeds)
                  for selector in (COMMIT_FIRST, COMMIT_SECOND)]
        return np.concatenate(halves, axis=1)

    def expand_seeds(self, salt, e, seeds):
        """The streams of leaves: a share of the key, then a share of the mask (16 bytes)."""
        blocks = [cipher.encrypt(self.tweak_salt(salt, EXPAND, e + 64 * i), seeds)
                  for i in range(self.stream_blocks)]
        if self.one_tree:
            blocks = [block ^ psi(seeds) for block in blocks]
        else:
            blocks = [seeds] + [block ^ blocks[0] for block in blocks[1:]]
        return np.concatenate(blocks, axis=1)[:, :self.key_bytes + 16]

    # Lines and the answers alpha (Algorithms 5 to 8, 11 and 12)

    def weighted_sums(self, streams, weights):
        """The sums of the key shares and of the mask shares, times weights[i] for row i."""
        x = np.zeros(self.p.n, self.ext.dtype)
        u = np.zeros(self.eta, self.ext.dtype)
        for bit in range(self.p.log_leaves):
            part = xor_sum(streams[(weights >> bit) & 1 == 1])
            x ^= self.ext.mul(self.lift(part[:self.key_bytes]), 1 << bit)
            u ^= self.ext.mul(self.ext.parse(part[self.key_bytes:]), 1 << bit)
        return x, u

    def line_commitment(self, salt, e, commitments, masked):
        return xof(7, bytes([e]), salt, commitments.tobytes(), masked.tobytes())

    def gamma(self, com1):
        length = self.eta * self.equations * self.ext.dtype.itemsize
        return self.ext.parse(xof(8, com1, length=length)).reshape(self.eta, self.equations)

    def public_part(self, pk, salt, commitments, masked, com1, alphas):
        """(pub, a) of the plain form; alphas has the rows alpha0[0], alpha1[0], alpha0[1], ..."""
        pub = {"pk": pk, "salt": salt, "commitments": commitments, "masked": masked,
               "com1": b"".join(com1), "alphas": alphas[:-4]}
        return pub, alphas[-4:]

    # The interface

    def pre(self, sk, rng):
        salt = rng(16)
        return self.pre_from(sk, salt, field.vector(rng(16 * self.tree_count)))

    def pre_from(self, sk, salt, starts):
        """Pre for a given salt and given values of node 2 of each tree (ct) or of the root (ot)."""
        pk, key = sk[:self.pk_bytes], np.frombuffer(sk[self.pk_bytes:], np.uint8)
        if self.one_tree:
            trees = [self.expand_tree(salt, 0, [1], starts)]
        else:
            trees = [self.expand_tree(salt, t, [2, 3], [start, start ^ key[:16]])
                     for t, start in enumerate(starts)]
            for array in trees:
                array[1] = key[:16]
        self.last_tree = trees
        A, b = self.expand_equations(pk[:32])
        x = self.lift(key)
        t1 = self.ext.dot(A, x) ^ b
        commitments, masked, com1, alphas = [], [], [], []
        for e in range(self.tau):
            t, nodes = self.leaf_nodes(e)
            seeds = trees[t][nodes]
            streams = self.expand_seeds(salt, e, seeds)
            total = xor_sum(streams)
            commitments.append(self.commit_seeds(salt, e, seeds))
            masked.append((key ^ total[:self.key_bytes])[-self.masked_bytes:])
            com1.append(self.line_commitment(salt, e, commitments[e], masked[e]))
            x0, u0 = self.weighted_sums(streams, gray(np.arange(self.leaves)))
            u1 = self.ext.parse(total[self.key_bytes:])
            t0 = self.ext.dot(A, x0)
            z0 = self.ext.dot(t0, x0)
            z1 = self.ext.dot(t0, x) ^ self.ext.dot(t1, x0)
            gamma = self.gamma(com1[e])
            alphas += [u0 ^ self.ext.dot(gamma, z0), u1 ^ self.ext.dot(gamma, z1)]
        pub, a = self.public_part(pk, salt, np.array(commitments), np.array(masked), com1,
                                  field.vector(np.array(alphas).tobytes()))
        if self.compact:
            pub["commitment_sums"] = xor_sum(pub.pop("commitments"), axis=1)
        return pub, a, self.table(trees)

    def table(self, trees):
        """The table x. Except for the sketch of one tree, entry 0 is the root, and then
        come all left children (plain) or their sums at each depth (compact), tree by tree."""
        if self.compact and self.one_tree:
            return self.sketch.compress(trees[0])
        rows = [trees[0][1:2]]
        for array in trees:
            if self.compact:
                rows += [xor_sum(array[1 << j:2 << j:2])[None] for j in range(1, self.p.log_leaves + 1)]
            else:
                rows.append(array[2::2])
        return np.concatenate(rows)

    def stored(self, pub):
        return pub["com1"] + pub["alphas"].tobytes()

    def inp(self, pk, stored, a):
        com1, alphas = stored[:32 * self.tau], stored[32 * self.tau:]
        return xof(2, pk, com1, xof(1, alphas, a.tobytes()))

    def digest(self, msg):
        return xof(3, msg)

    def last_hash(self, iota, mu):
        return xof(4, iota, mu)

    def grinding_material(self, row):
        """The two keys and the two fixed parts of the inputs of the grinding calls."""
        material = xof(5, row, length=56)
        keys = [material[start:start + 15] + bytes([material[start + 15] & 0x3F | top])
                for start, top in ((24, 0x80), (40, 0xC0))]
        return keys, [material[:12], material[12:24]]

    def first_admissible(self, row, start, stop):
        """Algorithm 9 on a range of counters."""
        nonces = np.arange(start, stop, dtype="<u4").view(np.uint8).reshape(-1, 4)
        outputs = []
        for key, fixed in zip(*self.grinding_material(row)):
            prefix = np.tile(np.frombuffer(fixed, np.uint8), (len(nonces), 1))
            outputs.append(cipher.encrypt(key, np.concatenate([prefix, nonces], axis=1)))
        low_words = (outputs[0] ^ outputs[1]).view("<u4")[:, 0]
        for k in np.flatnonzero(low_words % (1 << (self.p.w - 1)) == 0):
            data = xof(6, row, nonces[k].tobytes(), outputs[0][k].tobytes(), outputs[1][k].tobytes(),
                       length=2 * self.tau)
            hidden = [int(v) % self.leaves for v in np.frombuffer(data, "<u2")]
            ch = Challenge(row, start + int(k), hidden)
            if sum(map(len, self.covers(ch))) <= self.answer_length:
                return ch
        return None

    def sel(self, row):
        step = 1 << min(self.p.w - 1, 12)
        for start in range(0, 1 << 32, step):
            ch = self.first_admissible(row, start, start + step)
            if ch is not None:
                return ch
        return None

    def phi(self, ch, x):
        if self.compact and self.one_tree:
            return self.sketch.pick(self.hidden_leaves(ch.hidden)[0], x)
        rows = []
        for t, nodes in enumerate(self.covers(ch)):
            for node in nodes:
                if self.compact:
                    row = x[t * self.p.log_leaves + node.bit_length() - 1] ^ (node & 1) * x[0]
                else:
                    row = self.node_from_table(x, t, node)
                rows.append(row)
        return np.array(rows, np.uint8)

    def node_from_table(self, x, t, node):
        """A node as a sum of entries of the plain table."""
        if node == 1:
            return x[0]
        left = x[t * (self.tree_leaves - 1) + node // 2]
        return left ^ self.node_from_table(x, t, node // 2) if node & 1 else left

    def open_nodes(self, pub, ch, z):
        """The values of the nodes of the covers, from z = phi(ch, x)."""
        if not self.compact:
            return z
        covers = self.covers(ch)
        if self.one_tree:
            leaves = self.hidden_leaves(ch.hidden)[0]
            return self.sketch.recover(leaves, z, self.expander(pub["salt"], 0))[0][covers[0]]
        # All nodes of one depth add up to the root. So an entry of z is the sum of all
        # left or of all right children at its depth, and only the opened one is unknown.
        result = z.copy()
        for t, nodes in enumerate(covers):
            expand = self.expander(pub["salt"], t)
            level = np.zeros((0, 16), np.uint8)  # the open nodes one depth above
            for j, node in enumerate(nodes):
                row = t * len(nodes) + j
                children = expand([node // 2], level) if j else (level, level)
                result[row] ^= field.total(children[node & 1])
                level = np.concatenate([*children, result[row:row + 1]])
        return result

    def open_trees(self, salt, node_lists, values):
        """The trees expanded from values for the nodes in node_lists (one list for each tree)."""
        parts = np.split(values, np.cumsum([len(nodes) for nodes in node_lists])[:-1])
        return [self.expand_tree(salt, t, nodes, part)
                for t, (nodes, part) in enumerate(zip(node_lists, parts))]

    def open_seeds(self, trees, ch, e):
        """The indices and the seeds of the open leaves of repetition e."""
        t, nodes = self.leaf_nodes(e)
        index = np.delete(np.arange(self.leaves), ch.hidden[e])
        return index, trees[t][nodes[index]]

    def hidden_commitments(self, pub, ch, nodes):
        if not self.compact:
            return pub["commitments"][np.arange(self.tau), ch.hidden]
        trees = self.open_trees(pub["salt"], self.covers(ch), nodes)
        result = pub["commitment_sums"].copy()
        for e in range(self.tau):
            result[e] ^= xor_sum(self.commit_seeds(pub["salt"], e, self.open_seeds(trees, ch, e)[1]))
        return result

    def paths(self, salt, ch, nodes):
        """For each tree, the values of path_nodes, from those of the covers."""
        if not self.one_tree:
            return [part[::-1] for part in np.split(nodes, self.tau)]
        values = dict(zip(self.covers(ch)[0], nodes, strict=True))
        expand = self.expander(salt, 0)

        def value(node):
            if node not in values:
                parent = node // 2
                left, right = expand([parent], value(parent)[None])
                values[2 * parent], values[2 * parent + 1] = left[0], right[0]
            return values[node]
        return [np.array([value(node) for node in self.path_nodes(ch)[0]])]

    def rec_inputs(self, pub, a, ch, z):
        """The arguments of rec for a session, read from what its signature shows."""
        nodes = self.open_nodes(pub, ch, z)
        alpha1 = np.concatenate([pub["alphas"], a])[1::2]
        commitments = self.hidden_commitments(pub, ch, nodes)
        return pub["pk"], pub["salt"], ch, nodes, commitments, pub["masked"], alpha1

    def enc(self, pub, a, ch, z):
        _, salt, _, nodes, commitments, masked, alpha1 = self.rec_inputs(pub, a, ch, z)
        paths = self.paths(salt, ch, nodes)
        if self.one_tree:
            opening = [paths[0], commitments, masked, alpha1]
        else:
            opening = [part for chunk in zip(paths, commitments, masked, alpha1) for part in chunk]
        head = ch.row + salt + ch.counter.to_bytes(4, "little")
        return head + b"".join(part.tobytes() for part in opening)

    def recompute(self, pk, salt, ch, trees, commitments, masked, alpha1):
        """(pub, a) from the open parts of the trees: steps 5 and 6 of Algorithm 4."""
        A, b = self.expand_equations(pk[:32])
        y = self.ext.parse(pk[32:])
        all_commitments = np.zeros((self.tau, self.leaves, 32), np.uint8)
        com1, alphas = [], []
        for e in range(self.tau):
            index, seeds = self.open_seeds(trees, ch, e)
            all_commitments[e, index] = self.commit_seeds(salt, e, seeds)
            all_commitments[e, ch.hidden[e]] = commitments[e]
            com1.append(self.line_commitment(salt, e, all_commitments[e], masked[e]))
            r = gray(ch.hidden[e])
            vx, vu = self.weighted_sums(self.expand_seeds(salt, e, seeds), gray(index) ^ r)
            correction = np.zeros(self.key_bytes, np.uint8)
            correction[-self.masked_bytes:] = masked[e]
            vx ^= self.ext.mul(self.lift(correction), r)
            vt = self.ext.dot(A, vx) ^ self.ext.mul(b, r)
            vz = self.ext.dot(vt, vx) ^ self.ext.mul(y, self.ext.mul(r, r))
            slope = self.ext.parse(alpha1[e])
            alphas += [vu ^ self.ext.dot(self.gamma(com1[e]), vz) ^ self.ext.mul(slope, r), slope]
        return self.public_part(pk, salt, all_commitments, masked, com1,
                                field.vector(np.array(alphas).tobytes()))

    def rec(self, pk, salt, ch, nodes, commitments, masked, free):
        trees = self.open_trees(salt, self.covers(ch), nodes)
        return self.recompute(pk, salt, ch, trees, commitments, masked, free)

    def sim(self, pk, ch, rng):
        def rows(count, width):
            return np.frombuffer(rng(count * width), np.uint8).reshape(count, width)
        salt = rng(16)
        z = rows(sum(map(len, self.covers(ch))), 16)
        commitments, masked, alpha1 = (rows(self.tau, width) for width in (32, self.masked_bytes, 16))
        return *self.rec(pk, salt, ch, z, commitments, masked, alpha1), z

    def verify(self, pk, mu, sig):
        if len(pk) != self.pk_bytes or len(sig) != self.signature_bytes:
            return False
        row, salt, counter = sig[:32], sig[32:48], int.from_bytes(sig[48:52], "little")
        ch = self.challenge_at(row, counter)
        if ch is None:
            return False
        opening = np.frombuffer(sig[52:], np.uint8)
        widths = [32, self.masked_bytes, 16]
        if self.one_tree:
            sizes = [16 * self.p.t_open] + [self.tau * width for width in widths]
            path, *rest = np.split(opening, np.cumsum(sizes)[:-1])
            rest = [part.reshape(self.tau, -1) for part in rest]
        else:
            sizes = [16 * self.p.log_leaves] + widths
            path, *rest = np.split(opening.reshape(self.tau, -1), np.cumsum(sizes)[:-1], axis=1)
        trees = self.open_trees(salt, self.path_nodes(ch), path.reshape(-1, 16))
        pub, a = self.recompute(pk, salt, ch, trees, *rest)
        return self.last_hash(self.inp(pk, self.stored(pub), a), mu) == row

    def sign_reference(self, sk, msg, rng):
        """Algorithm 3 with its own coins: for ct, node 2 of each tree comes from one seed."""
        seed, salt = field.vector(rng(16)), rng(16)
        if not self.one_tree:
            seed = np.concatenate([self.expander(salt, t)([1], seed)[0] for t in range(self.tau)])
        return self.fin(*self.pre_from(sk, salt, seed), self.digest(msg))
