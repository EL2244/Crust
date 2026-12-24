"""FAEST v3 and FAEST′ at the 128-bit level, with the stages of signing exposed.

FAEST′ (the variant "prime" in the code) is the variant of the Potluck paper, which hashes the message last.
A signer runs commit, prove, find_challenge and assemble; a verifier runs open and accepts.
A secret key has 16 bytes, and a public key is the 32 bytes x || y.

The root of the tree is node 0, and node n has the children 2n + 1 and 2n + 2.
"""

import hashlib
import importlib.util
import os
import pathlib
from types import SimpleNamespace
from typing import NamedTuple

import aes
import native
from common import (apply_rows, are_bytes, combine, cut, decode, encode, evaluate, multiply,
                    require, to_bytes, to_int, xor)

# The specification's constant tables, as regenerated for the Potluck implementation.
POTLUCK = pathlib.Path(__file__).resolve().parents[2] / "potluck" / "rust"
_spec = importlib.util.spec_from_file_location("crt_tables", POTLUCK / "tools" / "crt_tables.py")
crt_tables = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(crt_tables)

# name: (identifier, witness bits, groups of leaves, grinding bits, most opened nodes)
PARAMETER_SETS = {
    "128s": (1, 960, 11, 7, 102),
    "128f": (2, 960, 17, 8, 108),
    "EM-128s": (7, 640, 11, 7, 103),
    "EM-128f": (8, 640, 17, 8, 105),
}
MASKS = 10  # six hide the polynomial a, and four hide the VOLE hash
GATE_BYTES = 39  # a mask's correction has one bit for each of 312 gates


class Challenge(NamedTuple):
    """An admissible last challenge."""
    digest: bytes
    hidden: list  # for each group, the index of its hidden leaf
    opened: list  # the numbers of the opened nodes, in the order of the signature


class Tree:
    """What follows from the given nodes. A given node overrides the one its parent derives."""

    def __init__(self, scheme, iv, given):
        self.iv, self.nodes = iv, native.expand_tree(scheme.leaf_count, iv, given)
        hash_key = None if scheme.even_mansour else scheme.hash(0, iv, 48)
        self.known, self.seeds, self.commitments = [], [], []
        for i, group in enumerate(scheme.groups):
            leaves = [self.nodes[n] for n in group]
            tweak = scheme.leaf_count - 1 + i
            seeds, commitments = native.commit_leaves(leaves, iv, tweak, hash_key)
            self.known.append([leaf is not None for leaf in leaves])
            self.seeds.append(seeds)
            self.commitments.append(commitments)

    def streams(self, group, bits, hidden=0):
        depth = len(self.known[group]).bit_length() - 1
        return native.sum_streams(self.seeds[group], self.known[group], depth, hidden,
                                  self.iv, 2**31 + group, bits)


def vole_hash(challenge, values):
    keys = decode(challenge)
    sums = [evaluate(values[:-4][::-1], point) for point in keys[4:]]
    return [multiply(keys[j], sums[0]) ^ sums[j + 1] ^ values[j - 4] for j in range(4)]


def constraint_hash(challenge, values):
    r0, r1, s, t = decode(challenge)
    return multiply(r0, evaluate(values[::-1], s)) ^ multiply(r1, evaluate(values[::-1], t))


class Faest:
    def __init__(self, name="EM-128f", variant="v3", witness_bits=None):
        require(variant in ("v3", "prime"), "variant")
        number, bits, tau, self.grinding_bits, self.most_opened = PARAMETER_SETS[name]
        self.name, self.variant, self.even_mansour = name, variant, name.startswith("EM")
        self.identifier, self.witness_bits = bytes([1, number]), witness_bits or bits
        self.tables = crt_tables.derive(tau, self.grinding_bits)
        self.depths = [modulus.bit_length() - 1 for modulus in self.tables.moduli]
        self.starts = [sum(self.depths[:i]) for i in range(tau)]
        self.leaf_count = sum(2**depth for depth in self.depths)

        # Leaves are dealt out in turn to the groups that still have room.
        self.groups = [[] for _ in range(tau)]
        turns = sorted((j, i) for i in range(tau) for j in range(2**self.depths[i]))
        for node, (_, i) in enumerate(turns, self.leaf_count - 1):
            self.groups[i].append(node)

        self.commitment_bytes = 32 if self.even_mansour else 48
        self.layout = dict(
            c=(tau - 1) * self.witness_bits // 8, c_mult=MASKS * GATE_BYTES, u_tilde=64,
            d=self.witness_bits // 8, a=96, commitments=tau * self.commitment_bytes,
            nodes=16 * self.most_opened, chall3=16, iv_pre=16, counter=4)
        self.signature_bytes = sum(self.layout.values())

    def public_key(self, key, x):
        if self.even_mansour:
            return x + xor(native.prg(x, key, 0, 16), key)
        return x + native.prg(key, x, 0, 16)

    def random_key(self, random=os.urandom):
        while (key := random(16))[0] & 3 == 3:  # the specification excludes these keys
            pass
        return key

    def generate_keys(self, random=os.urandom):
        key = self.random_key(random)
        return key, self.public_key(key, random(16))

    def is_key(self, key, public_key):
        return (len(key) == 16 and len(public_key) == 32 and key[0] & 3 != 3
                and self.public_key(key, public_key[:16]) == public_key)

    def witness(self, key, public_key):
        x = public_key[:16]
        if self.even_mansour:
            return key + aes.block_witness(x, key)
        return key + aes.key_schedule_witness(key) + aes.block_witness(key, x)

    def constraints(self, algebra, wires, public_key):
        result = algebra.booleans(wires) + [algebra.product(wires[0], wires[1])]
        if self.even_mansour:
            return result + algebra.even_mansour(wires[:128], public_key, wires[128:])
        schedule, keys = algebra.key_schedule(wires[:128], wires[128:448])
        x, y = algebra.public(public_key[:16]), algebra.public(public_key[16:])
        return result + schedule + algebra.block(keys, x, y, wires[448:])

    def hash(self, domain, data, length):
        return hashlib.shake_128(data + bytes([domain])).digest(length)

    def digest(self, public_key, message):
        """The message digest, mu."""
        return self.hash(8, public_key + message, 32)

    def _label(self, public_key, mu):
        return mu if self.variant == "v3" else self.hash(12, self.identifier + public_key, 32)

    def iv(self, public_key, mu, iv_pre):
        return self.hash(4, iv_pre + self._label(public_key, mu), 16)

    def _first_challenge(self, public_key, mu, tree, corrections, iv_pre):
        groups = b"".join(self.hash(1, b"".join(group), 32) for group in tree.commitments)
        label = self._label(public_key, mu)
        return self.hash(9, label + self.hash(1, groups, 32) + corrections + iv_pre, 136)

    def last_prefix(self, chall2, a, mu):
        """The input of the last hash, without the counter."""
        return chall2 + encode(a) + (b"" if self.variant == "v3" else mu)

    def _toggle_mask(self, a, mu):
        return a if self.variant == "v3" else xor(a[:32], mu) + a[32:]

    def challenge(self, digest):
        """Decodes a last challenge, or gives None if it is not admissible."""
        bits = to_int(digest)
        if bits >> (128 - self.grinding_bits):
            return None
        hidden = [(bits >> start) % 2**depth for start, depth in zip(self.starts, self.depths)]
        paths = set()
        for group, j in zip(self.groups, hidden):
            node = group[j]
            while node:
                paths.add(node)
                node = (node - 1) // 2
        siblings = {node + 1 if node % 2 else node - 1 for node in paths}
        opened = sorted(siblings - paths, reverse=True)
        return Challenge(digest, hidden, opened) if len(opened) <= self.most_opened else None

    # From columns of bits to VOLE correlations over K

    def _lift_rows(self, columns):
        rows = [0] * self.witness_bits
        for column, image in zip(columns, self.tables.w_crt, strict=True):
            for i in range(self.witness_bits):
                if column >> i & 1:
                    rows[i] ^= image
        return rows

    def _gate_bits(self, iv, columns, offset, masks):
        """For each mask, one bit from the hash of each gate's label plus offset."""
        low = [column % 2**128 for column in columns]
        labels = [combine(low, row) ^ offset for row in self.tables.g]
        hashes = [to_int(self.hash(5, iv + to_bytes(e, 4) + to_bytes(label, 16), 2))
                  for e, label in enumerate(labels)]
        return [sum((h >> t & 1) << e for e, h in enumerate(hashes)) for t in range(masks)]

    def _mask_bits(self, stream, t, depth):
        return (stream >> (self.witness_bits + t * self.depths[0])) % 2**depth

    def _lift_mask(self, columns, t, gate_bits):
        residues = 0
        for start, depth, modulus in zip(self.starts, self.depths, self.tables.moduli):
            product = 0
            for b in range(depth):
                product ^= self._mask_bits(columns[start + b], t, depth) << b
            residues |= crt_tables.poly_mod(product, modulus) << start
        return apply_rows(self.tables.w_tree, residues) ^ apply_rows(self.tables.w_gate, gate_bits)

    def commit(self, public_key, mu, root, iv_pre, planted=None, high=None, masks=MASKS):
        """Expands a tree and returns the signer's secret state. FAEST′ ignores mu here.

        planted maps node numbers to keys that replace the derived ones. high replaces the
        masks' bits that the root would give. Masks beyond the tenth enter none of the hashes.
        """
        iv = self.iv(public_key, mu, iv_pre)
        tree = Tree(self, iv, {0: root} | (planted or {}))
        sums, columns = [], []
        for i in range(len(self.groups)):
            first, *rest = tree.streams(i, self.witness_bits + masks * self.depths[0])
            sums.append(first)
            columns += rest
        u, *others = [stream % 2**self.witness_bits for stream in sums]

        high = to_int(high or native.prg(root, iv, 2**31 - 1, masks))
        u_masks = []
        for t in range(masks):
            bits = (high >> t * self.grinding_bits) % 2**self.grinding_bits
            for stream, depth in zip(sums[::-1], self.depths[::-1]):
                bits = bits << depth | self._mask_bits(stream, t, depth)
            u_masks.append(combine(self.tables.mask_basis, bits))
        zero = self._gate_bits(iv, columns, 0, masks)
        one = self._gate_bits(iv, columns, u % 2**128, masks)
        return SimpleNamespace(
            public_key=public_key, mu=mu, iv_pre=iv_pre, tree=tree,
            u=u, v=self._lift_rows(columns), c=[u ^ other for other in others],
            u_masks=u_masks, v_masks=[self._lift_mask(columns, t, zero[t]) for t in range(masks)],
            c_mult=[apply_rows(self.tables.f, u_masks[t]) ^ zero[t] ^ one[t]
                    for t in range(masks)])

    def prove(self, state, key):
        """Answers the first two challenges. Adds chall2 and a to the state, and returns it."""
        size, witness = self.witness_bits // 8, to_int(self.witness(key, state.public_key))
        corrections = encode(state.c, size) + encode(state.c_mult[:MASKS], GATE_BYTES)
        chall1 = self._first_challenge(
            state.public_key, state.mu, state.tree, corrections, state.iv_pre)
        u_bits = [state.u >> i & 1 for i in range(self.witness_bits)]
        u_tilde = encode(vole_hash(chall1, u_bits + state.u_masks[:MASKS]))
        v_tilde = encode(vole_hash(chall1, state.v + state.v_masks[:MASKS]))
        d = to_bytes(witness ^ state.u, size)
        state.head = corrections + u_tilde + d
        state.chall2 = self.hash(10, chall1 + u_tilde + v_tilde + d, 56)

        wires = [[v, witness >> i & 1] for i, v in enumerate(state.v)]
        constraints = self.constraints(aes.ProverAlgebra(), wires, state.public_key)
        self.check_satisfied(constraints)
        coefficients = zip(*([0] * (8 - len(c)) + c for c in constraints))
        state.a = [constraint_hash(state.chall2, values) ^ v ^ u for values, v, u
                   in zip(coefficients, state.v_masks[:6] + [0], [0] + state.u_masks[:6])]
        return state

    def check_satisfied(self, constraints):
        """Only the proof of a true statement hides its witness."""
        require(not any(c[-1] for c in constraints), "false statement")

    def challenges(self, state, mu):
        """Yields each admissible counter with its challenge."""
        prefix = self.last_prefix(state.chall2, state.a, mu)
        for counter in range(2**32):
            if challenge := self.challenge(self.hash(11, prefix + to_bytes(counter, 4), 16)):
                yield counter, challenge

    def find_challenge(self, state, mu):
        return next(self.challenges(state, mu))

    def assemble(self, state, mu, counter, challenge):
        """The signature. Opening one state on two challenges reveals the key."""
        hidden = b"".join(group[j] for group, j in zip(state.tree.commitments, challenge.hidden))
        nodes = b"".join(state.tree.nodes[n] for n in challenge.opened)
        return (state.head + self._toggle_mask(encode(state.a[1:]), mu) + hidden
                + nodes.ljust(self.layout["nodes"], b"\0")
                + challenge.digest + state.iv_pre + to_bytes(counter, 4))

    def finish(self, state, mu):
        return self.assemble(state, mu, *self.find_challenge(state, mu))

    def sign(self, key, public_key, message, rho=None):
        """An ordinary signature, without the checks for faults that Potluck's signer makes."""
        rho = os.urandom(16) if rho is None else rho
        mu = self.digest(public_key, message)
        if self.variant == "v3":
            root, iv_pre = cut(self.hash(3, key + mu + rho, 32), 16, 16)
        else:
            root, salt = cut(self.hash(3, self.identifier + key + mu + rho, 48), 16, 32)
            iv_pre = self.hash(7, salt + mu, 16)
        return self.finish(self.prove(self.commit(public_key, mu, root, iv_pre), key), mu)

    def parse(self, signature):
        """The fields of a well-formed signature, its challenge and its opened nodes; or None."""
        if not are_bytes(signature) or len(signature) != self.signature_bytes:
            return None
        parts = SimpleNamespace(**dict(zip(self.layout, cut(signature, *self.layout.values()))))
        parts.challenge = self.challenge(parts.chall3)
        if not parts.challenge or any(parts.nodes[16 * len(parts.challenge.opened):]):
            return None
        parts.opened = {node: parts.nodes[16 * i:16 * i + 16]
                        for i, node in enumerate(parts.challenge.opened)}
        return parts

    def replace_node(self, signature, node, key):
        parts = self.parse(signature)
        start = 16 * parts.challenge.opened.index(node)
        parts.nodes = parts.nodes[:start] + key + parts.nodes[start + 16:]
        return b"".join(getattr(parts, name) for name in self.layout)

    def open(self, public_key, mu, signature, planted=None, extra_corrections=()):
        """Rebuilds what the verifier knows up to chall2, or gives None. FAEST′ ignores mu here.

        For an honest signer, q[i] = v[i] + (bit i of the witness) * delta, and
        q_masks[t] = v_masks[t] + u_masks[t] * delta.
        """
        view = self.parse(signature)
        if view is None:
            return None
        iv, bits = self.iv(public_key, mu, view.iv_pre), to_int(view.chall3)
        tree = Tree(self, iv, view.opened | (planted or {}))
        c_mult = decode(view.c_mult, GATE_BYTES) + list(extra_corrections)
        c, size, columns = [0] + decode(view.c, self.witness_bits // 8), self.commitment_bytes, []
        for i, j in enumerate(view.challenge.hidden):
            tree.commitments[i][j] = view.commitments[size * i:size * (i + 1)]
            _, *rest = tree.streams(i, self.witness_bits + len(c_mult) * self.depths[0], j)
            columns += [column ^ c[i] * (j >> b & 1) for b, column in enumerate(rest)]

        view.delta, d = combine(self.tables.w_crt, bits), to_int(view.d)
        rows, selected = self._lift_rows(columns), apply_rows(self.tables.g, bits)
        view.q = [row ^ view.delta * (d >> i & 1) for i, row in enumerate(rows)]
        view.q_masks = [self._lift_mask(columns, t, gate_bits ^ selected & c_mult[t])
                        for t, gate_bits in enumerate(self._gate_bits(iv, columns, 0, len(c_mult)))]
        chall1 = self._first_challenge(public_key, mu, tree, view.c + view.c_mult, view.iv_pre)
        v_tilde = [q ^ multiply(view.delta, u) for q, u
                   in zip(vole_hash(chall1, rows + view.q_masks[:MASKS]), decode(view.u_tilde))]
        view.chall2 = self.hash(10, chall1 + view.u_tilde + encode(v_tilde) + view.d, 56)
        return view

    def accepts(self, public_key, mu, view):
        """The rest of verification."""
        if view is None:
            return False
        algebra = aes.VerifierAlgebra(view.delta)
        constraints = self.constraints(algebra, [(q, 1) for q in view.q], public_key)
        a = decode(self._toggle_mask(view.a, mu))
        a0 = (constraint_hash(view.chall2, [algebra.lift(c, 7) for c in constraints])
              ^ evaluate(view.q_masks[:6], view.delta) ^ evaluate([0] + a, view.delta))
        prefix = self.last_prefix(view.chall2, [a0] + a, mu)
        return self.hash(11, prefix + view.counter, 16) == view.chall3

    def verify(self, public_key, message, signature):
        if not are_bytes(public_key, message) or len(public_key) != 32:
            return False
        mu = self.digest(public_key, message)
        return self.accepts(public_key, mu, self.open(public_key, mu, signature))
