"""Tests of the schemes: known answers, the definition of a selection signature, both tables,
Rec and the simulator, the rejections of the verifier, and key recovery from two openings.

    python3 test_schemes.py [SET ...]
"""
import itertools
import os
import pathlib
import random
import sys
from contextlib import contextmanager
from multiprocessing import Pool
from unittest import mock

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

import schemes
from schemes import cipher, field, mqom, sdith, tree

VECTORS = pathlib.Path(__file__).resolve().parent.parent / "vectors"
ROWS = 30      # rows on which sel is run
BELOW = 2000   # counters below the chosen one that are tried one by one


class Drbg:
    """The generator of NIST's known-answer files: CTR_DRBG with AES-256, no derivation function."""

    def __init__(self, seed):
        self.key, self.counter = bytes(32), 0
        self._update(seed)

    def _blocks(self, count):
        data = b""
        for _ in range(count):
            self.counter = (self.counter + 1) % (1 << 128)
            data += self.counter.to_bytes(16, "big")
        return Cipher(algorithms.AES(self.key), modes.ECB()).encryptor().update(data)

    def _update(self, provided):
        state = bytes(a ^ b for a, b in zip(self._blocks(3), provided))
        self.key, self.counter = state[:32], int.from_bytes(state[32:], "big")

    def __call__(self, length):
        out = self._blocks(-(-length // 16))[:length]
        self._update(bytes(48))
        return out


def known_answers(name):
    entry = {}
    for line in (VECTORS / f"{name}.rsp").read_text().splitlines():
        if " = " in line:
            key, value = line.split(" = ")
            entry[key] = value
            if key == "sm":
                yield {k: bytes.fromhex(entry[k]) for k in ("seed", "msg", "pk", "sk", "sm")}


def test_known_answers(name):
    """Keys and signatures equal those of the reference code; returns the number of entries."""
    scheme = schemes.load(name)
    count = 0
    for entry in known_answers(name):
        rng = Drbg(entry["seed"])
        sk, pk = scheme.gen(rng)
        assert (sk, pk) == (entry["sk"], entry["pk"])
        sig = scheme.sign_reference(sk, entry["msg"], rng)
        assert entry["sm"] in (entry["msg"] + sig, sig + entry["msg"])
        assert scheme.verify(pk, scheme.digest(entry["msg"]), sig)
        count += 1
    return count


def equal(u, v):
    if isinstance(u, dict):
        return u.keys() == v.keys() and all(equal(u[key], v[key]) for key in u)
    if isinstance(u, (list, tuple)):
        return len(u) == len(v) and all(equal(p, q) for p, q in zip(u, v))
    return np.array_equal(u, v) if isinstance(u, np.ndarray) else u == v


def flat(value):
    """The byte strings in a nested tuple of arrays and strings."""
    if isinstance(value, tuple):
        return [part for item in value for part in flat(item)]
    return [bytes(value)]


class Coins:
    """A generator of coins that keeps what it has handed out."""

    def __init__(self, seed):
        self.source, self.drawn = random.Random(seed), []

    def __call__(self, length):
        self.drawn.append(self.source.randbytes(length))
        return self.drawn[-1]


class Session:
    """One key and one presignature, in both forms and from the same coins, and its signature."""

    def __init__(self, name):
        self.is_mqom = name in mqom.SETS
        self.plain, self.compact = schemes.load(name), schemes.load(name, compact=True)
        self.sk, self.pk = self.plain.gen(Coins(1))
        self.coins = Coins(2)
        self.pre = {s: s.pre(self.sk, coins) for s, coins in ((self.plain, self.coins), (self.compact, Coins(2)))}
        self.pub, self.a, self.x = self.pre[self.plain]
        self.mu = self.plain.digest(b"message")
        self.iota = self.plain.inp(self.pk, self.plain.stored(self.pub), self.a)
        self.ch = self.plain.sel(self.plain.last_hash(self.iota, self.mu))
        self.z = self.plain.phi(self.ch, self.x)
        self.sig = self.plain.enc(self.pub, self.a, self.ch, self.z)

    def trees(self, scheme):
        """For each tree, the values of its nodes, its hidden leaves and its cover."""
        if self.is_mqom:
            return list(zip(scheme.last_tree, scheme.hidden_leaves(self.ch.hidden), scheme.covers(self.ch)))
        leaves = scheme.hidden_leaves(self.ch)
        return [(scheme.last_tree, leaves, tree.cover(leaves))]

    def cover_size(self, ch):
        if self.is_mqom:
            return sum(len(tree.cover(leaves)) for leaves in self.plain.hidden_leaves(ch.hidden))
        return len(tree.cover(self.plain.hidden_leaves(ch)))


@contextmanager
def hash_calls(s):
    """Lists the calls of H and of the g_j as triples (domain byte, input, output), and for SDitH
    the lengths of the inputs that have no domain byte."""
    module, name = (mqom, "xof") if s.is_mqom else (sdith, "shake")
    original, calls, lengths = getattr(module, name), [], []

    def logged(*parts, **options):
        out = original(*parts, **options)
        if s.is_mqom:
            if parts[0] in (1, 2, 4):
                calls.append((parts[0], b"".join(parts[1:]), out))
        elif bytes(parts[0]) == sdith.HASH_PIOP:
            calls.append((4, b"".join(map(bytes, parts[1:])), out))
        elif len(parts[0]) > 1:
            lengths.append(sum(len(bytes(part)) for part in parts))
        return out

    setattr(module, name, logged)
    try:
        yield calls, lengths
    finally:
        setattr(module, name, original)


@contextmanager
def programmed(scheme, iota, mu, row):
    """H with the given row at (iota, mu)."""
    original = scheme.last_hash
    scheme.last_hash = lambda i, m: row if (i, m) == (iota, mu) else original(i, m)
    try:
        yield
    finally:
        del scheme.last_hash


def test_definition(s):
    """Clauses (i) to (iv) of the definition, and linearity of phi over K, for both tables."""
    assert not type(s.plain)(s.plain.name).compact
    for scheme, (pub, a, x) in s.pre.items():
        assert a.shape == (scheme.hidden_length, 16) and x.shape == (scheme.table_length, 16)
        z = scheme.phi(s.ch, x)
        assert z.shape == (s.cover_size(s.ch), 16) and len(z) <= scheme.answer_length
        rng = Coins(5)
        c, other = int.from_bytes(rng(16), "little"), field.vector(rng(x.size))
        assert equal(scheme.phi(s.ch, field.scale(c, x) ^ other), field.scale(c, z) ^ scheme.phi(s.ch, other))

    scheme = s.plain
    with hash_calls(s) as (calls, lengths):
        scheme.gen(Coins(1))
        s.compact.pre(s.sk, Coins(2))
        scheme.sel(s.ch.row)
        scheme.enc(s.pub, s.a, s.ch, scheme.phi(s.ch, s.x))
        scheme.sim(s.pk, s.ch, Coins(3))
        assert calls == []
        # inp hashes a along the chain g_1, ..., g_d, and iota contains the last value.
        iota, value = scheme.inp(s.pk, scheme.stored(s.pub), s.a), s.a.tobytes()
        assert [domain for domain, _, _ in calls] == ([1, 2] if s.is_mqom else [])
        for _, data, out in calls:
            assert data.endswith(value)
            value = out
        assert iota.endswith(value)
        calls.clear()
        assert scheme.verify(s.pk, s.mu, s.sig)
        assert [data for domain, data, _ in calls if domain == 4] == [iota + s.mu]
    assert max(lengths, default=0) < 1 + len(iota)


def test_coins_of_pre(s):
    """The coins of Pre are the salt and the roots, each drawn on its own."""
    start = 2 if s.is_mqom and not s.plain.one_tree else 1
    roots = b"".join(bytes(values[start]) for values, _, _ in s.trees(s.plain))
    assert b"".join(s.coins.drawn) == s.pub["salt"] + roots


def test_tables_and_rec(s):
    """Both tables give the same signature, Rec returns the honest (pub, a), and the compact
    form of pub is a function of the plain one."""
    assert s.sig == s.compact.sign(s.sk, b"message", Coins(2))
    assert equal(s.plain.rec(*s.plain.rec_inputs(s.pub, s.a, s.ch, s.z)), (s.pub, s.a))
    expected = dict(s.pub)
    expected["commitment_sums"] = np.bitwise_xor.reduce(expected.pop("commitments"), axis=1)
    assert equal(expected, s.pre[s.compact][0])


def test_answers(s):
    """The plain answer lists the cover. The compact one does not change with the hidden nodes."""
    assert equal(s.z, np.concatenate([values[cover] for values, _, cover in s.trees(s.plain)]))
    scheme, rng = s.compact, Coins(4)
    changed = []
    shift = field.vector(rng(16))[0]
    for values, leaves, _ in s.trees(scheme):
        values = values.copy()
        if not s.is_mqom:
            hidden = list(tree.hidden_nodes(leaves))
            values[hidden] = field.vector(rng(16 * len(hidden)))
        else:
            # A parent is the sum of its children, so a shift of a hidden leaf also shifts its
            # ancestors. Correlated trees have one root and so take one shift.
            for leaf in leaves:
                if scheme.one_tree:
                    shift = field.vector(rng(16))[0]
                values[list(tree.hidden_nodes([leaf]))] ^= shift
        changed.append(values)
    x = s.pre[scheme][2]
    other = scheme.table(changed) if s.is_mqom else scheme.sketch.compress(changed[0])
    assert not equal(x, other) and equal(scheme.phi(s.ch, x), scheme.phi(s.ch, other))


def test_simulator(s):
    """Sim passes its coins to Rec as they are, and its triple verifies once H is programmed
    at its input, and not before. Returns kappa, the number of free bits in a."""
    scheme, coins = s.plain, Coins(3)
    row = Coins(6)(32)
    ch = scheme.sel(row)
    pub, a, z = scheme.sim(s.pk, ch, coins)
    pk, salt, _, *drawn, free = scheme.rec_inputs(pub, a, ch, z)
    assert sorted(coins.drawn) == sorted(flat((salt, *drawn, free)))
    assert equal(s.compact.sim(s.pk, ch, Coins(3)), (pub, a, z))

    sig, iota = scheme.enc(pub, a, ch, z), scheme.inp(pk, scheme.stored(pub), a)
    assert not scheme.verify(pk, s.mu, sig)
    with programmed(scheme, iota, s.mu, row):
        assert scheme.verify(pk, s.mu, sig)
        assert not scheme.verify(pk, scheme.digest(b"other"), sig)
    with programmed(scheme, iota, s.mu, row[:-1] + bytes([row[-1] ^ 0x80])):
        assert not scheme.verify(pk, s.mu, sig)

    # The free coefficients that a contains can be redrawn without a change of pub.
    in_a = [i for i, entry in enumerate(free) if any(equal(entry, other) for other in a)]
    free = free.copy()
    free[in_a] = field.vector(coins(16 * len(in_a)))
    new_pub, new_a = scheme.rec(pk, salt, ch, *drawn, free)
    assert equal(pub, new_pub)
    assert all(any(equal(free[i], entry) for entry in new_a) for i in in_a)
    kappa = 128 * len(in_a)
    assert kappa == (256 if s.is_mqom else 384)
    return kappa


def field_sizes(s):
    """The lengths of the fields of a signature, in order."""
    scheme, p = s.plain, s.plain.p
    if not s.is_mqom:
        return [16, 16 * len(s.z), 16 * (p.t_open - len(s.z)), 32 * p.tau, sdith.STREAM_BYTES * (p.tau - 1),
                sdith.CHECK_BYTES, sdith.WITNESS_BYTES, 16 * (sdith.DEGREE - 1), 32, 4]
    if scheme.one_tree:
        return [32, 16, 4, 16 * p.t_open, 32 * p.tau, scheme.masked_bytes * p.tau, 16 * p.tau]
    chunk = [16 * p.log_leaves, 32, scheme.masked_bytes, 16]
    return [32, 16, 4] + chunk + [sum(chunk) * (p.tau - 1)]


def test_rejections(s):
    """The verifier rejects another message, other lengths and a change at either end of any field."""
    scheme, pk, mu, sig = s.plain, s.pk, s.mu, s.sig
    assert not scheme.verify(pk, scheme.digest(b"other"), sig)
    for key, signature in ((pk, sig + b"\0"), (pk, sig[:-1]), (pk + b"\0", sig), (pk[:-1], sig)):
        assert not scheme.verify(key, mu, signature)
    sizes = field_sizes(s)
    assert sum(sizes) == len(sig)
    for start, size in zip(np.cumsum([0] + sizes), sizes):
        for place, bit in ((start, 1), (start + size - 1, 0x80)) if size else ():
            assert not scheme.verify(pk, mu, sig[:place] + bytes([sig[place] ^ bit]) + sig[place + 1:])


def test_padding(s):
    """SDitH fills a short opening with zeros, and its verifier tests all of them."""
    scheme = s.plain
    row = next(row for row in iter(lambda rng=Coins(7): rng(32), None)
               if s.cover_size(scheme.sel(row)) < scheme.p.t_open)
    ch = scheme.sel(row)
    sig = scheme.enc(s.pub, s.a, ch, scheme.phi(ch, s.x))
    with programmed(scheme, s.iota, s.mu, row):
        assert scheme.verify(s.pk, s.mu, sig)
        for place in (16 + 16 * s.cover_size(ch), 16 + 16 * scheme.p.t_open - 1):
            assert not scheme.verify(s.pk, s.mu, sig[:place] + b"\1" + sig[place + 1:])


def test_path(s):
    """With one tree, the nodes of a signature of MQOM cover each open leaf once, also if the first leaf is hidden."""
    scheme = s.plain
    size = scheme.tree_leaves
    index = next(int(np.flatnonzero(nodes == size)[0]) for e in range(scheme.tau)
                 if size in (nodes := scheme.leaf_nodes(e)[1]))
    ch = mqom.Challenge(bytes(32), 0, [index] * scheme.tau)
    path, leaves = scheme.path_nodes(ch)[0], scheme.hidden_leaves(ch.hidden)[0]
    assert size in leaves and len(path) == scheme.p.t_open
    while path:
        node = path.pop()
        path += [2 * node, 2 * node + 1] * (node < size)
        leaves += [node] * (node >= size)
    assert sorted(leaves) == list(range(size, 2 * size))


def zero_bits(s, ch):
    """The number of zero bits with which the grinding value of a challenge starts."""
    scheme, counter = s.plain, ch.counter.to_bytes(4, "little")
    if s.is_mqom:
        keys, fixed = scheme.grinding_material(ch.row)
        inputs = [field.vector(part + counter) for part in fixed]
    elif scheme.p.cipher_grinding:
        keys, inputs = scheme.grinding_inputs(ch.row, [ch.counter])
        assert (keys[0][0] & 1, keys[1][0] & 1) == (0, 1)
    else:
        value = int.from_bytes(sdith.shake(ch.row, counter), "little") >> scheme.p.tau * scheme.p.kappa
        return (value & -value).bit_length() - 1
    value = field.to_ints(cipher.encrypt(keys[0], inputs[0]) ^ cipher.encrypt(keys[1], inputs[1]))[0]
    return (value & -value).bit_length() - 1


def test_challenges(s):
    """sel takes the least counter that the verifier admits, grinding tests the right number of bits,
    openings reach their bound and do not exceed it, and SDitH refuses exactly the index vector 0."""
    scheme, rng = s.plain, Coins(8)
    chosen = [scheme.sel(rng(32)) for _ in range(ROWS)]
    assert max(map(s.cover_size, chosen)) == scheme.answer_length
    # Grinding makes up what the soundness error, (2/N)^tau or 4/N^tau, lacks to 2^-128.
    # Grinding by the cipher makes two calls for a counter and tests one bit less.
    p = scheme.p
    if s.is_mqom:
        tested = 128 - p.tau * (p.log_leaves - 1) - 1
    else:
        tested = 128 - (p.tau * p.kappa - 2) - p.cipher_grinding
    assert min(zero_bits(s, ch) for ch in chosen) == tested
    for ch in chosen[:3]:
        assert scheme.challenge_at(ch.row, ch.counter) == ch
        assert all(scheme.challenge_at(ch.row, c) is None for c in range(max(0, ch.counter - BELOW), ch.counter))
        assert scheme.first_admissible(ch.row, 0, ch.counter) is None
    # sel goes through the counters from 0 on and skips none.
    ranges = []
    scheme.first_admissible = lambda row, *limits: ranges.append(limits) or (chosen[0] if len(ranges) == 3 else None)
    scheme.sel(bytes(32))
    del scheme.first_admissible
    assert [start for start, _ in ranges] == [0] + [stop for _, stop in ranges[:-1]]
    with mock.patch.object(mqom if s.is_mqom else sdith, "range", create=True, return_value=()) as counters:
        assert scheme.sel(bytes(32)) is None and counters.call_args.args[:2] == (0, 2**32)
    if not s.is_mqom:
        for indices in (0, 1):
            scheme._grind = lambda row, counters: [(0, indices)]
            assert (scheme.challenge_at(bytes(32), 0) is None) == (indices == 0)
        del scheme._grind


def test_two_openings(s):
    """The verifier accepts the next admissible counter as well, and the two openings give the key."""
    scheme, pub, first = s.plain, s.pub, s.ch
    second = next(ch for start in range(first.counter + 1, 1 << 32, 4096)
                  if (ch := scheme.first_admissible(first.row, start, start + 4096)))
    z = scheme.phi(second, s.x)
    assert scheme.verify(s.pk, s.mu, scheme.enc(pub, s.a, second, z))
    # In a repetition with two different hidden leaves, each opening shows the leaf that the other hides.
    e = next(e for e, (i, j) in enumerate(zip(first.hidden, second.hidden)) if i != j)
    if s.is_mqom:
        streams = {}
        for ch, nodes in ((first, s.z), (second, z)):
            index, seeds = scheme.open_seeds(scheme.open_trees(pub["salt"], scheme.covers(ch), nodes), ch, e)
            streams.update(zip(index.tolist(), scheme.expand_seeds(pub["salt"], e, seeds)))
        key = mqom.xor_sum(np.array(list(streams.values())))[:scheme.key_bytes]
        key[-scheme.masked_bytes:] ^= pub["masked"][e]
    else:
        one, two = (scheme.evaluate(pub["salt"], ch, nodes, pub["aux"])[1][e]
                    for ch, nodes in ((first, s.z), (second, z)))
        u = np.bitwise_xor.reduce(one, axis=0) ^ two[first.hidden[e]] ^ (pub["aux"][e - 1] if e else 0)
        key = sdith.pack(sdith.bits(u)[sdith.WITNESS]) ^ pub["delta_wit"]
    assert s.pk + bytes(key) == s.sk


def raises(function, *args):
    try:
        function(*args)
    except ValueError:
        return True
    return False


def test_cipher():
    """A record lists the calls made while it is open, and rows of keys and blocks must pair up."""
    key, blocks = bytes(range(16)), field.vector(Coins(9)(32))
    with cipher.record() as calls:
        out = cipher.encrypt(key, blocks)
    cipher.encrypt(key, blocks)
    assert calls == [(key, bytes(block), bytes(value)) for block, value in zip(blocks, out)]
    assert raises(cipher.encrypt_each, blocks[:1], blocks[:, None]) and raises(field.inner, [1], [1, 1])


def test_sketch():
    """On small trees, the sketch gives all open nodes for every choice of hidden leaves."""
    for leaf_count, tau, half in itertools.product((3, 5, 6), (1, 2), (False, True)):
        def expand(nodes, parents):
            left, right = cipher.encrypt(bytes(16), parents), cipher.encrypt(bytes([1] * 16), parents)
            return left, left ^ parents if half else right

        values, known = np.zeros((2 * leaf_count, 16), np.uint8), np.arange(2 * leaf_count) == 1
        values[1] = 1
        tree.fill(values, known, expand)
        sketch = tree.Sketch(leaf_count, tau, half)
        x = sketch.compress(values)
        for leaves in itertools.combinations(range(leaf_count, 2 * leaf_count), tau):
            found, known = sketch.recover(leaves, sketch.pick(leaves, x), expand)
            assert set(np.flatnonzero(~known)) == tree.hidden_nodes(leaves) | {0}
            assert equal(found[known], values[known])
        assert raises(sketch.recover, leaves, np.zeros((len(tree.cover(leaves)) + 1, 16), np.uint8), expand)


def test_positions():
    """Key generation of SDitH refuses the words from 2^32 - 81 on, and then reads further blocks."""
    limit = 2**32 - 81
    assert limit % sdith.CHUNK == 0
    words = [limit - 1, limit, 2**32 - 1] + list(range(53)) + [limit] * 4 + [7, 8, 9, 10]
    blocks = np.array(words, "<u4").view(np.uint8).reshape(-1, 16)
    with mock.patch.object(sdith, "counter_mode", lambda seed, count: blocks[:count]):
        assert sdith.expand_positions(bytes(16)) == [sdith.CHUNK - 1] + list(range(53)) + [7, 8]


def test_syndrome():
    """Keys of SDitH meet the constraints if two columns of I share a byte, and on both sides of [I | H']."""
    for third in (61, 62):
        with mock.patch.object(sdith, "expand_positions", lambda seed: [184, 0, third] + [0] * (sdith.WEIGHT - 3)):
            sk, pk = schemes.load("sdith-fast").gen(Coins(10))
        witness = np.zeros((1, 8 * sdith.WITNESS_BYTES, 16), np.uint8)
        witness[0, :, 0] = sdith.bits(sdith.as_array(sk[len(pk):]))
        assert not sdith.Constraints(pk, bytes(32)).at(witness).any()


def run(name):
    count = test_known_answers(name)
    s = Session(name)
    for test in (test_coins_of_pre, test_tables_and_rec, test_answers, test_definition, test_rejections,
                 test_challenges, test_two_openings) + (
            (test_padding,) if not s.is_mqom else (test_path,) if s.plain.one_tree else ()):
        test(s)
    kappa = test_simulator(s)
    return (f"{name:22} {count:5} {s.a.size:5} {kappa:6} {len(s.plain.stored(s.pub)):7}"
            f" {s.plain.table_length:7} {s.compact.table_length:8}")


if __name__ == "__main__":
    for test in (test_cipher, test_sketch, test_positions, test_syndrome):
        test()
    print("All tests passed on every line. Known answers reproduced, bytes of a, kappa in bits,")
    print("bytes of the stored part of pub, and entries of the two tables.")
    print(f"{'set':22} known     a  kappa  stored   plain  compact")
    names = sys.argv[1:] or schemes.NAMES
    with Pool(min(len(names), os.cpu_count())) as pool:
        for line in pool.imap(run, names):
            print(line, flush=True)
