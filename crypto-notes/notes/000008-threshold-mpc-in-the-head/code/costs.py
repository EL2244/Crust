"""Counts behind the cost table: one presignature and one signature at security level 1,
for each of three parties with threshold 2.

An AES-128 call has ten layers of 16 S-boxes and its key schedule 40 more. Calls on the same
secret under public values that differ in a few bytes share S-boxes in their first rounds; these
are counted once. On replicated shares an S-box costs each party 18 bits and any other product
one bit per output bit (note 000006, section on the MPC protocols).

The formulas for MQOM and SDitH are compared with the code in schemes/ (lengths of tables and
signatures, and for the fast sets the AES calls of Pre) and with the sessions in threshold.out
(bytes sent and stored). ../rust/results/stages.out compares traffic and layers with measurements.

    python3 costs.py          the counts (costs.out)
    python3 costs.py --tex    the rows of the table in the paper (../tex/tab-cost.tex)
    python3 costs.py --md     the rows of the table in ../README.md
"""
import random
import re
import sys
from dataclasses import dataclass
from math import ceil, log2
from pathlib import Path

import schemes
from schemes import cipher, field, sdith

LAMBDA, HOLDERS = 128, 3
SESSIONS = Path(__file__).with_name('threshold.out').read_text()
PUBLISHED = {  # signature sizes in bytes, from the specifications
    'MQOM fast-ct': 3316, 'MQOM fast-ot': 3316, 'MQOM short-ct': 2932, 'MQOM short-ot': 2932,
    'MQOM shorter-ct': 2492, 'MQOM shorter-ot': 2492, 'SDitH fast': 4914, 'SDitH fast-cipherpow': 4643,
    'SDitH short': 3721, 'SDitH short-cipherpow': 3721, 'RYDE 1-fast': 3597,
}


def nbytes(bits):
    return ceil(bits / 8)


def blocks(bits):
    return ceil(bits / LAMBDA)


# ---- S-boxes shared between calls on one secret ----

def xtime(a):
    return ((a << 1) ^ 0x11b) & 0xff if a & 0x80 else a << 1


def gmul(a, b):
    r = 0
    while b:
        r ^= a if b & 1 else 0
        a, b = xtime(a), b >> 1
    return r


def sbox_table():
    inverse = {a: next(b for b in range(1, 256) if gmul(a, b) == 1) for a in range(1, 256)}
    inverse[0] = 0
    rot = lambda x, k: ((x << k) | (x >> (8 - k))) & 0xff
    return [x ^ rot(x, 1) ^ rot(x, 2) ^ rot(x, 3) ^ rot(x, 4) ^ 0x63 for x in (inverse[a] for a in range(256))]


SBOX = sbox_table()


def sbox_inputs(key, block):
    """The 160 inputs of the S-boxes of one encryption, in a fixed order."""
    words, rcon = [list(key[4 * i:4 * i + 4]) for i in range(4)], 1
    for i in range(4, 44):
        t = list(words[i - 1])
        if i % 4 == 0:
            t = [SBOX[b] for b in t[1:] + t[:1]]
            t[0] ^= rcon
            rcon = xtime(rcon)
        words.append([a ^ b for a, b in zip(words[i - 4], t)])
    round_key = lambda r: [b for w in words[4 * r:4 * r + 4] for b in w]
    state, seen = [a ^ b for a, b in zip(block, round_key(0))], []
    for r in range(1, 11):
        seen += state
        s = [SBOX[b] for b in state]
        s = [s[(i + 4 * (i % 4)) % 16] for i in range(16)]
        if r < 10:
            s = [gmul(s[c + i], 2) ^ gmul(s[c + (i + 1) % 4], 3) ^ s[c + (i + 2) % 4] ^ s[c + (i + 3) % 4]
                 for c in range(0, 16, 4) for i in range(4)]
        state = [a ^ b for a, b in zip(s, round_key(r))]
    assert bytes(state) == cipher.encrypt(key, field.vector(block)).tobytes()
    return seen


def distinct_sboxes(publics, secret_is_key):
    """S-boxes of the calls on one secret, where publics(salt) lists the public keys or blocks.
    Two S-boxes count as one if their inputs agree for eight random secrets and salts."""
    rng, runs = random.Random(1), []
    for _ in range(8):
        secret, salt = rng.randbytes(16), rng.randbytes(16)
        runs.append([sbox_inputs(secret, p) if secret_is_key else sbox_inputs(p, secret) for p in publics(salt)])
    calls = range(len(runs[0]))
    return len({(i, tuple(run[c][i] for run in runs)) for c in calls for i in range(160)})


def offset_label(salt, constant):
    return bytes(a ^ b for a, b in zip(salt, constant.ljust(16, b'\0')))


# ---- rows ----

@dataclass
class Row:
    name: str
    calls: int          # calls of AES on nodes
    sboxes: int
    other_bits: int     # traffic for products other than S-boxes
    layers: int         # dependent layers of S-boxes
    plain: int          # entries of the tables
    compact: int
    hidden: int         # entries of a
    kappa: int
    opened: int         # entries of the answer in round 2, at most
    stored: int         # bytes of pub that a signer keeps
    signature: int

    @property
    def megabytes(self):
        return (18 * self.sboxes + self.other_bits) / 8e6

    @property
    def online(self):
        return 16 * (self.hidden + HOLDERS + self.opened)


def one_tree_layers(leaves):
    return 10 * (ceil(log2(leaves)) + 1)


def sketch_entries(tau, leaves, half=False):
    """Entries of the compact table of one tree: two sums per layer and per hidden node it can hold.
    If siblings add up to their parent, the root and one sum suffice."""
    height = {}
    for v in range(2 * leaves - 1, 0, -1):
        height[v] = 0 if v >= leaves else 1 + max(height[2 * v], height[2 * v + 1])
    layers = {}
    for v in range(1, leaves):
        layers[height[v]] = layers.get(height[v], 0) + 1
    sums = sum(min(size, tau) for size in layers.values())
    return 1 + sums if half else 2 * sums


def mqom_row(name, s):
    tau, depth, t_open, key = s.p.tau, s.p.log_leaves, s.p.t_open, s.p.n * s.p.base_bits
    n_leaves, log_k = 2 ** depth, 8 if depth <= 8 else 16
    leaves, eta, stream_calls = tau * n_leaves, LAMBDA // log_k, blocks(key + LAMBDA)
    leaf = distinct_sboxes(lambda salt: [s.tweak_salt(salt, 0, 5), s.tweak_salt(salt, 1, 5)]
                           + [s.tweak_salt(salt, 3, 5 + 64 * b) for b in range(stream_calls)], False)
    # per repetition: eta * n products in K (three in the half-size field each) and as many of K by F
    other = tau * eta * s.p.n * ({8: 12, 16: 36}[log_k] + log_k)
    if not t_open:
        inner, layers, opened = tau * (n_leaves - 2), 10 * depth, tau * depth
        plain, compact = 1 + tau * (n_leaves - 1), 1 + tau * depth
        signature = 4 + 48 + tau * (16 + nbytes(key - LAMBDA) + 16 * depth + 32)
    else:
        inner, layers, opened = leaves - 1, one_tree_layers(leaves), t_open
        plain, compact = leaves, sketch_entries(tau, leaves, half=True)
        signature = 4 + 48 + tau * (16 + nbytes(key) + 32) + 16 * t_open
    return Row(name, inner + (2 + stream_calls) * leaves, 160 * inner + leaf * leaves, other, layers,
               plain, compact, 4, 2 * LAMBDA, opened, 32 * tau + 32 * (tau - 2), signature)


def seeds_as_keys(name, tau, n_leaves, node_labels, leaf_labels, other, hidden_bits, kappa, t_open,
                  stored, signature):
    leaves = tau * n_leaves
    node, leaf = (40 + distinct_sboxes(f, True) for f in (node_labels, leaf_labels))
    calls = 2 * (leaves - 1) + len(leaf_labels(bytes(16))) * leaves
    return Row(name, calls, node * (leaves - 1) + leaf * leaves, other, one_tree_layers(leaves),
               2 * leaves - 2, sketch_entries(tau, leaves), blocks(hidden_bits), kappa, t_open, stored, signature)


def sdith_row(name, s):
    tau, t_open, witness, degree, check = s.p.tau, s.p.t_open, 616, 4, 144
    stream = witness + (degree - 1) * LAMBDA + check
    # 56 multiplexer trees of arities 4, 4, 4, 3; the first level is linear; four unit-vector checks each
    products = 56 * (12 * 3 * 4 + 3 * 3 * 6 + 2 * 8 + 4 * 4)
    return seeds_as_keys(name, tau, 2 ** s.p.kappa,
                         lambda salt: [bytes(label) for label in s.tree_labels(salt, 500)],
                         lambda salt: [bytes(label) for label in s.tree_labels(salt, s.leaf_count + 5)]
                         + [bytes(label) for label in s.stream_labels(salt, 5)],
                         products * LAMBDA, degree * LAMBDA, (degree - 1) * LAMBDA, t_open, 32,
                         48 + (tau - 1) * nbytes(stream) + nbytes(check) + nbytes(witness) + 16 * (degree - 1)
                         + 16 * t_open + 32 * tau + 4)


def ryde_row():
    """RYDE 2.1, set 1-fast, with commitments from AES."""
    m, n, r, rho, tau, n_leaves, t_open = 53, 53, 4, 3, 17, 256, 118
    aux, answer = (r - 1) * m + r * (n - r), rho * m
    tagged = lambda s, dom, b: offset_label(s, bytes([dom]) + (700).to_bytes(8, 'little') + bytes([b]))
    return seeds_as_keys('RYDE 1-fast', tau, n_leaves,
                         lambda s: [tagged(s, 4, b) for b in (0, 1)],
                         lambda s: [tagged(s, 3, b) for b in (0, 1)]
                         + [offset_label(s, bytes([b])) for b in range(blocks(aux + answer))],
                         tau * 3 * (r - 1) * (n - r) * m, 4 * answer, 2 * answer, t_open, 0,
                         72 + 16 * t_open + 32 * tau + nbytes(tau * (aux + answer)))


def checked_row(set_name):
    """The row of a set in schemes/, compared with that code."""
    plain, compact = schemes.load(set_name), schemes.load(set_name, compact=True)
    is_sdith = isinstance(plain, sdith.SDitH)
    name = 'SDitH ' + set_name[6:] if is_sdith else 'MQOM ' + set_name.split('-', 2)[2]
    row = (sdith_row if is_sdith else mqom_row)(name, plain)
    assert (row.plain, row.compact, row.hidden, row.opened, row.signature) == (
        plain.table_length, compact.table_length, plain.hidden_length, plain.answer_length,
        plain.signature_bytes), name
    first, second, keeps = re.search(rf'^{set_name} +compact 2/3 +(?:\S+ +){{3}}(\d+) +(\d+) +(\d+)', SESSIONS, re.M).groups()
    assert (row.online, 32 + row.stored) == (int(first) + int(second), int(keeps)), name
    if 'fast' in name:
        rng = random.Random(1).randbytes
        with cipher.record() as gen_calls:
            sk, _ = plain.gen(rng)
        with cipher.record() as pre_calls:
            plain.pre(sk, rng)
        assert row.calls == len(set(pre_calls) - set(gen_calls)), name
    return row


# FAEST', set EM-128f, from note 000006: 7.6 MB for S-boxes, 2.7 MB for SHAKE, 5,200 products in K,
# 2,304 leaves in 17 repetitions, a hidden value of 7 elements and openings of at most 105 nodes
FAEST = Row("FAEST' EM-128f", 0, 7.6e6 * 8 / 18, 2.7e6 * 8 + 5200 * LAMBDA, one_tree_layers(2304),
            2 * 2304 - 2, sketch_entries(17, 2304), 7, 0, 105, 0, 4170)
ROWS = {row.name: row for row in [FAEST, *map(checked_row, schemes.NAMES), ryde_row()]}
assert all(ROWS[name].signature == size for name, size in PUBLISHED.items())


def print_tex():
    for name in (FAEST.name, 'MQOM fast-ct', 'MQOM fast-ot', 'MQOM short-ct', 'MQOM shorter-ct',
                 'SDitH fast', 'SDitH fast-cipherpow', 'SDitH short', 'RYDE 1-fast'):
        r = ROWS[name]
        print(rf"{name.replace(FAEST.name[:6], chr(92) + 'FP')} & {r.sboxes / 1e6:.1f}\,M & {r.layers} & "
              rf"{r.megabytes:.1f}\,MB & {r.plain:,} & {r.compact} & {r.online:,} & {r.signature:,}\\")
    print(r'\bottomrule')


def print_md():
    for name, label in ((FAEST.name, 'FAEST′ EM-128f (note 000006)'), ('MQOM fast-ct', 'MQOM fast, correlated trees'),
                        ('MQOM short-ct', 'MQOM short, correlated trees'), ('SDitH fast',) * 2, ('SDitH short',) * 2):
        r = ROWS[name]
        print(f'| {label} | {r.sboxes / 1e6:.1f} M | {r.layers} | {r.megabytes:.1f} MB | {r.online:,} B '
              f'| {r.signature:,} B |')


def print_counts():
    print('Traffic in MB; tables in entries of 16 bytes; a, online, stored and signature in bytes.')
    print('set                       calls   S-boxes layers traffic (other)  plain compact   a kappa'
          '  online  stored signature')
    for r in ROWS.values():
        print(f"{r.name:22} {r.calls or '-':>8} {r.sboxes / 1e6:7.2f} M {r.layers:6} {r.megabytes:7.1f}"
              f" {r.other_bits / 8e6:7.2f} {r.plain:6} {r.compact:7} {16 * r.hidden:3} {r.kappa or '-':>5}"
              f" {r.online:7} {r.stored or '-':>7} {r.signature:9}")
    fast, short = ROWS['MQOM fast-ct'], ROWS['MQOM short-ct']
    print()
    print(f'MQOM short-ct against fast-ct: {short.calls / fast.calls:.1f} times the calls of AES, '
          f'a signature {100 * (1 - short.signature / fast.signature):.0f}% shorter')
    # Before batching, each of the 32 equations over GF(256) has 64 products in GF(256), taken as
    # two products of GF(256) by GF(16), and 64 more of GF(256) by GF(16), in each repetition.
    print(f'MQOM fast-ct, products of the equations before batching: {17 * 32 * 64 * 3 * 8 / 8e6:.2f} MB')
    print(f'MQOM fast-ct, layers of S-boxes if the roots come from one seed: {fast.layers + 10}')
    one_tree = [r.compact for r in ROWS.values() if r.name.endswith('-ot') or r.name.startswith('SDitH')]
    print(f'compact tables of the one-tree sets of MQOM and SDitH: {min(one_tree)} to {max(one_tree)} entries')
    for scheme, bits in (('MQOM over F16', 256), ('MQOM over F2', 160), ('SDitH', 616)):
        exponent = next(s for s in range(blocks(bits) + 2, blocks(bits) + 4) if s % 2)
        print(f'key check, {scheme}: {blocks(bits)} elements, exponent {exponent}, error {exponent} / 2^128')
    for kappa, depth in ((256, 2), (256, 0), (264, 0), (318, 0), (384, 0)):
        print(f'last term of the bound on pre, over q + q_p, for q_p = 2^64, kappa = {kappa}, d = {depth}: '
              f'2^{64 + log2(2.0 ** -kappa + depth * 2.0 ** -256):.1f}')


if __name__ == '__main__':
    {'--tex': print_tex, '--md': print_md}.get(sys.argv[-1], print_counts)()
