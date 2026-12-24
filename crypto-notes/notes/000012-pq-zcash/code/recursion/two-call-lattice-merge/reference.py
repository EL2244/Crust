#!/usr/bin/env python3
"""A second verifier for trees of narrow merges, with turning and late openings.

It follows Sections C and E of the page with Python's integers, and shares no code with the C++
program except the sampler's table. It checks the tree in bin/tree.bin, which tests.cpp writes,
and some damaged copies. Needs the package blake3; the output is stored in reference.out."""
import re
import struct
from decimal import Decimal, getcontext
from hashlib import blake2b
from io import BytesIO

from blake3 import blake3

D, Q, W = 256, 2 ** 40 - 687, 27
ROWS, COLUMNS, RANK, LEVELS = 8, 24, 4, 3
BASE, CAP2 = 13, 68 ** 2 * D * ROWS * COLUMNS
P = 2 ** 254 + 0x224698FC094CF91B992D30ED00000001
OMEGA = pow(5, (P - 1) // 64, P)
COLUMN, ROW = 0, 1
ALIAS = [int(x, 16) for x in re.findall(r"0x\w+", open("gaussian_table.h").read())]

getcontext().prec = 40
PI = Decimal("3.141592653589793238462643383279502884197")
ETA2 = int(Decimal("2.5") * D * Decimal("16.2") ** 2 / (2 * PI) * CAP2)


class Refused(Exception):
    pass


def need(condition, reason):
    if not condition:
        raise Refused(reason)


# ---- Arithmetic in R and in S = R / (p, X^8 - omega)

def inner(a, b):
    """The sum of a_i b_i in R, by evaluating at X = 2^128."""
    def value(x):
        return sum(c << 128 * k for k, c in enumerate(x))
    n, full = sum(value(x) * value(y) for x, y in zip(a, b, strict=True)), []
    for _ in range(2 * D):
        full.append((n + 2 ** 127) % 2 ** 128 - 2 ** 127)
        n = (n - full[-1]) >> 128
    return [x - y for x, y in zip(full[:D], full[D:])]


def add(a, scale, b):
    return [[x + scale * y for x, y in zip(s, t)] for s, t in zip(a, b, strict=True)]


def fold(c, vectors):
    return [inner(c, entries) for entries in zip(*vectors)]


def norm2(v):
    return sum(x * x for element in v for x in element)


def reduce(x):
    return [sum(x[8 * t + j] * pow(OMEGA, t, P) for t in range(32)) % P for j in range(8)]


def inner_in_s(a, b):
    full = [0] * 16
    for x, y in zip(a, b, strict=True):
        for i in range(8):
            for j in range(8):
                full[i + j] += x[i] * y[j]
    return [(full[j] + OMEGA * full[j + 8]) % P for j in range(8)]


# ---- The hash, the oracle and the table

def h(message):
    padded = message + bytes(1024 - len(message) % 1024)
    words = [padded[i:i + 8] for i in range(0, len(padded), 8)]
    lanes = b"".join(blake2b(b"".join(words[lane::8])).digest() for lane in range(8))
    return blake2b(lanes + struct.pack("<Q", len(message))).digest()


def elements(flat):
    """Coefficients are listed in groups of eight elements, by degree and then by element."""
    return [flat[e // 8 * 8 * D + e % 8:(e // 8 + 1) * 8 * D:8] for e in range(len(flat) // D)]


def test_challenge(identifier, stage, digest, n):
    stream = blake3(identifier + bytes([stage]) + digest).digest(4 * D * n)
    flat = []
    for (word,) in struct.iter_unpack("<I", stream):
        entry = ALIAS[word >> 25]
        flat.append((word >> 25 if word % 2 ** 25 < entry % 2 ** 25 else entry >> 25) - 64)
    return elements(flat)


def fold_challenge(identifier, d1, d2, count):
    entry, out = blake3(identifier + b"\2" + d1 + d2), []
    for j in range(count):
        stream = entry.digest(1024, seek=j << 24)
        signs, c = int.from_bytes(stream[:4], "little"), [0] * D
        for placed, position in enumerate(list(dict.fromkeys(stream[4:]))[:W]):
            c[position] = -1 if signs >> placed & 1 else 1
        out.append(c)
    return out


NAME = f"narrow {ROWS}x{COLUMNS}".encode()
SEED = h(NAME)


def key_row(r):
    entry, flat, spare = blake3(SEED + b"\xff" + bytes([r]) + bytes(63)), [], 2 ** 40
    stream = entry.digest(5 * D * ROWS * COLUMNS)
    for i in range(0, len(stream), 5):
        x = int.from_bytes(stream[i:i + 5], "little")
        while x >= Q:
            x, spare = int.from_bytes(entry.digest(5, seek=spare), "little"), spare + 5
        flat.append(x)
    return elements(flat)


# (level, side, turning); entry 0 is the fresh identifier
TABLE = [(0, COLUMN, 0)] + [(level, kind % 2, kind // 2) for level in range(1, LEVELS + 1) for kind in range(4)]


def admitted(parent, child):
    (level, side, turning), (child_level, child_side, _) = TABLE[parent], TABLE[child]
    return child_level < level and (child_level == 0 or turning or child_side != side)


def digests():
    text = b"two-call lattice merge, d 256, q 2^40 - 687, s 16.2, w 27, P 2^130, " + NAME + SEED
    text += struct.pack("<3i", ROWS, COLUMNS, RANK)
    for i, (level, side, turning) in enumerate(TABLE):
        children = [j for j in range(len(TABLE)) if admitted(i, j)]
        shape = (2, 2, BASE, 32, turning + 4) if level else (0, 0, 0, 32, 0)
        text += struct.pack("<9iQ", level, 100, side, *shape, len(children), CAP2)
        text += b"".join(struct.pack("<i", j) + ETA2.to_bytes(16, "little") for j in children)
    return [h(h(text) + struct.pack("<i", i)) for i in range(len(TABLE))]


DIGEST = digests()


def psi_length(side):
    return COLUMNS if side == COLUMN else ROWS


# ---- Encodings

def take(stream, n):
    data = stream.read(n)
    need(len(data) == n, "encoding")
    return data


def number(stream, n):
    return int.from_bytes(take(stream, n), "little")


def get_small(stream, n, bits):
    count, start = n * D, stream.tell()
    k = number(stream, 1)
    need(k <= bits, "encoding")
    low, quotients, zeros = take(stream, count // 8 * k), [], 0
    while len(quotients) < count:
        byte = number(stream, 1)
        for _ in range(8):
            if byte & 1:
                quotients.append(zeros)
                zeros = -1
            byte, zeros = byte >> 1, zeros + 1
    need(len(quotients) == count and stream.tell() - start <= count * (bits + 2) // 8 + 2, "encoding")
    flat = []
    for i, quotient in enumerate(quotients):
        eight = int.from_bytes(low[i // 8 * k:(i // 8 + 1) * k], "little")
        z = quotient << k | (eight >> i % 8 * k) % 2 ** k
        need(z < 2 ** bits, "encoding")
        flat.append(z // 2 if z % 2 == 0 else -(z + 1) // 2)
    return elements(flat)


def put_small(v):
    z = [2 * x if x >= 0 else -2 * x - 1 for g in range(0, len(v), 8) for row in zip(*v[g:g + 8]) for x in row]
    least = max(0, (sum(z) // len(z) | 1).bit_length() - 2)
    k = min(range(least, least + 3), key=lambda k: k * len(z) + sum(x >> k for x in z))
    low = b"".join(sum(x % 2 ** k << t * k for t, x in enumerate(z[i:i + 8])).to_bytes(k, "little")
                   for i in range(0, len(z), 8))
    unary = "".join("0" * (x >> k) + "1" for x in z)
    return bytes([k]) + low + int(unary[::-1], 2).to_bytes((len(unary) + 7) // 8, "little")


def get_commitment(stream):
    flat = [number(stream, 5) for _ in range(D * RANK)]
    need(max(flat) < Q, "encoding")
    return [flat[r::RANK] for r in range(RANK)]


def get_field(stream):
    x = number(stream, 32)
    need(x < P, "encoding")
    return x


def get_input(data, side):
    stream = BytesIO(data)
    x = {"id": number(stream, 2)}
    need(x["id"] < len(TABLE), "encoding")
    x["U"] = get_commitment(stream)
    level, own_side, _ = TABLE[x["id"]]
    if level:
        x["d1"], x["d2"] = take(stream, 64), take(stream, 64)
        x["u"] = get_small(stream, psi_length(1 - own_side), 32)
    count = number(stream, 1)
    need(count <= 8, "encoding")
    x["late"] = [(get_field(stream), [[get_field(stream) for _ in range(8)] for _ in range(psi_length(side))])
                 for _ in range(count)]
    need(not stream.read(), "encoding")
    return x


def put_instance(x):
    commitment = b"".join(c.to_bytes(5, "little") for row in zip(*x["U"]) for c in row)
    return struct.pack("<H", x["id"]) + commitment + x["d1"] + x["d2"] + put_small(x["u"])


# ---- The verifier

def verify_merge(encoded, record):
    stream = BytesIO(record)
    index = number(stream, 2)
    need(0 < index < len(TABLE), "identifier")
    need(1 <= len(encoded) <= 2, "arity")
    (_, side, turning), digest = TABLE[index], DIGEST[index]
    width, height = psi_length(side), psi_length(1 - side)
    inputs = [get_input(data, side) for data in encoded]
    need(all(admitted(index, x["id"]) for x in inputs), "child not admitted")

    top = [get_commitment(stream) for _ in inputs]
    m1 = digest + struct.pack("<H", len(inputs))
    m1 += b"".join(struct.pack("<I", len(data)) + data for data in encoded) + record[2:stream.tell()]
    start = stream.tell()
    if turning:
        m1 = h(m1)
        psi_turn = test_challenge(digest, 0, m1, height)
        for x in inputs:
            if x["id"] and TABLE[x["id"]][1] == side:
                x["turned"] = get_small(stream, width, 40)
    take(stream, 4)
    d1 = h(m1 + record[start:stream.tell()])
    d2 = h(record[stream.tell():])
    v = [get_small(stream, height, 32) for _ in range(2 * len(inputs))]
    take(stream, 4)
    need(not stream.read(), "encoding")

    star, commitments = test_challenge(digest, 1, d1, width), []
    for i, x in enumerate(inputs):
        commitments += [add(x["U"], -BASE, top[i]), top[i]]
        whole = add(v[2 * i], BASE, v[2 * i + 1])
        need(norm2(whole) <= ETA2, "height test")
        for point, values in x["late"]:
            e = [[pow(point, a, P)] + [0] * 7 for a in range(height)]
            need(inner_in_s(e, [reduce(y) for y in whole]) == inner_in_s(values, [reduce(y) for y in star]),
                 "late opening")
        if not x["id"]:
            continue
        psi, u = test_challenge(DIGEST[x["id"]], 1, x["d1"], psi_length(TABLE[x["id"]][1])), x["u"]
        if "turned" in x:
            need(inner(x["turned"], psi) == inner(psi_turn, u), "turning check")
            psi, u = psi_turn, x["turned"]
        need(inner(psi, whole) == inner(u, star), "switch check")
    c = fold_challenge(digest, d1, d2, len(v))
    folded = [[x % Q for x in element] for element in fold(c, commitments)]
    return {"id": index, "U": folded, "d1": d1, "d2": d2, "u": fold(c, v)}


def verify_node(stream, depth=1):
    need(depth <= LEVELS, "identifier")  # levels fall from a node to its children
    record, encoded = take(stream, number(stream, 4)), []
    for _ in range(number(stream, 2)):
        shown = number(stream, 1)
        need(shown <= 1, "encoding")
        instance = put_instance(verify_node(stream, depth + 1)) if shown else b""
        encoded.append(instance + take(stream, number(stream, 4)))
    return verify_merge(encoded, record)


def verify_tree(tree, witness):
    tree, witness = BytesIO(tree), BytesIO(witness)
    root, m = verify_node(tree), get_small(witness, ROWS * COLUMNS, 32)
    need(not tree.read() and not witness.read(), "encoding")
    need(norm2(m) <= CAP2, "decider: norm")
    side = TABLE[root["id"]][1]
    psi = test_challenge(DIGEST[root["id"]], 1, root["d1"], psi_length(side))
    lines = [m[j::COLUMNS] for j in range(COLUMNS)] if side == ROW else \
        [m[i * COLUMNS:(i + 1) * COLUMNS] for i in range(ROWS)]
    need([inner(psi, line) for line in lines] == root["u"], "decider: claim")
    need([[x % Q for x in inner(key_row(r), m)] for r in range(RANK)] == root["U"], "decider: commitment")


def report(what, tree, witness, honest=False):
    try:
        verify_tree(tree, witness)
        print(f"{what}: accepted")
        assert honest
    except Refused as reason:
        print(f"{what}: refused, {reason}")
        assert not honest


file = open("bin/tree.bin", "rb")
tree, witness = take(file, number(file, 4)), take(file, number(file, 4))
report(f"the tree of {len(tree)} bytes with its witness of {len(witness)}", tree, witness, honest=True)
for at in range(1000, len(tree), len(tree) // 8):
    report(f"byte {at} changed", tree[:at] + bytes([tree[at] ^ 1]) + tree[at + 1:], witness)
report("witness changed", tree, witness[:9] + bytes([witness[9] ^ 2]) + witness[10:])
report("5,000 nested nodes", b"\0\0\0\0\1\0\1" * 5000, witness)
