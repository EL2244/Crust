"""Compiles native.c in a temporary directory and wraps its functions."""

import ctypes
import os
import pathlib
import platform
import subprocess
import tempfile

_NEEDED = "an x86-64 processor with AES-NI and PCLMULQDQ is required"
if platform.machine().lower() not in ("x86_64", "amd64"):
    raise SystemExit(_NEEDED)

with tempfile.TemporaryDirectory() as _directory:
    _output = os.path.join(_directory, "native.so")
    _source = pathlib.Path(__file__).with_suffix(".c")
    _flags = ["-O2", "-maes", "-mpclmul", "-shared", "-fPIC"]
    try:
        subprocess.run([os.environ.get("CC", "cc"), *_flags, _source, "-o", _output], check=True)
    except FileNotFoundError as error:
        raise SystemExit(f"a C compiler is required, and {error.filename} was not found") from None
    _library = ctypes.CDLL(_output)
if not _library.supported():
    raise SystemExit(_NEEDED)

_buffer = ctypes.create_string_buffer
_word = ctypes.c_uint32


def _check(condition):
    if not condition:
        raise ValueError("an argument has the wrong size")


def multiply(a, b):
    """The product of two elements of GF(2^128), given as integers."""
    if not a or not b:
        return 0
    out = _buffer(16)
    _library.multiply(a.to_bytes(16, "little"), b.to_bytes(16, "little"), out)
    return int.from_bytes(out.raw, "little")


def prg(seed, iv, tweak, length):
    """The first length bytes of FAEST's AES-CTR under the key seed."""
    _check(len(seed) == len(iv) == 16)
    blocks = (length + 15) // 16
    out = _buffer(16 * blocks)
    _library.prg(seed, iv, _word(tweak), blocks, out)
    return out.raw[:length]


def expand_tree(leaves, iv, given):
    """All nodes of a tree, from {number: key}. A node that cannot be derived is None."""
    count = 2 * leaves - 1
    _check(len(iv) == 16 and all(number in range(count) for number in given))
    nodes, known = _buffer(16 * count), _buffer(count)
    for number, key in given.items():
        nodes[16 * number:16 * number + 16] = key
        known[number] = 1
    _library.expand_tree(nodes, known, leaves, iv)
    nodes = nodes.raw
    return [nodes[16 * n:16 * n + 16] if flag else None for n, flag in enumerate(known.raw)]


def commit_leaves(leaves, iv, tweak, hash_key):
    """The concatenated seeds and the listed commitments of one group of leaves."""
    size = 32 if hash_key is None else 48
    seeds, out = _buffer(16 * len(leaves)), _buffer(size * len(leaves))
    keys = b"".join(leaf or bytes(16) for leaf in leaves)
    _check(len(iv) == 16 and len(keys) == len(seeds) and (hash_key is None or len(hash_key) == 48))
    _library.commit_leaves(keys, len(leaves), iv, _word(tweak), hash_key, seeds, out)
    out = out.raw
    return seeds.raw, [leaf and out[size * j:size * (j + 1)] for j, leaf in enumerate(leaves)]


def sum_streams(seeds, known, depth, hidden, iv, tweak, bits):
    """The sum of a group's streams, followed by its depth columns, as integers."""
    _check(len(iv) == 16 and len(seeds) == 16 * len(known) == 16 << depth)
    size = 16 * ((bits + 127) // 128)
    out = _buffer((depth + 1) * size)
    _library.sum_streams(seeds, bytes(known), depth, hidden, iv, _word(tweak), size // 16, out)
    return [int.from_bytes(out[size * row:size * (row + 1)], "little") % 2**bits
            for row in range(depth + 1)]


def evaluate_rows(coefficients, rows, points):
    """For each encoded point in turn, the encoded values of all the rows there."""
    out = _buffer(rows * len(points))
    length = len(coefficients) // (16 * rows)
    _library.evaluate_rows(coefficients, rows, length, points, len(points) // 16, out)
    return out.raw
