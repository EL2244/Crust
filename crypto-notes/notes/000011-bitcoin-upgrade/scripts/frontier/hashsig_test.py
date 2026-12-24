#!/usr/bin/env python3
"""Tests hashsig.cpp on the seven hash-based sets in table 1 of compare.out, plus eight at the edges.

For each set the program runs its own tests. A plain verifier written here checks its signature and that
every WOTS+C counter is the least valid one. For the first three sets, ../shrincs/shrincs.py also has to
make the same key and signature.

    python3 hashsig_test.py            (about three minutes; needs g++)
    python3 hashsig_test.py PROGRAM    one build that is given, without shrincs.py's signatures
"""

import os
import platform
import subprocess
import sys
import tempfile
from functools import cache
from hashlib import sha256

sys.dont_write_bytecode = True
sys.path.insert(0, "../shrincs")
os.environ.pop("SHRINCS_BIP", None)
from reference import load, words

SETS = """45 5 16 35 0 10 81920 0
20 2 16 35 0 12 98304 0
63 7 16 35 0 14 57344 0
44 4 16 32 240 8 524288 97
41 5 32 24 386 11 81920 111
32 4 64 21 820 11 61440 106
24 3 64 20 655 10 73728 97
68 17 16 35 0 33 2112 0
66 22 16 35 0 32 2048 0
20 4 16 32 240 14 5000 112
12 3 16 32 240 40 1000 160
20 5 16 32 240 14 2000 90
12 2 128 17 1252 8 5000 70
57 8 4 68 0 10 1280 0
22 4 256 18 0 9 4608 0""".split("\n")
EIGHT_LANES = ["-mavx2" if platform.machine() == "x86_64" else "-D__AVX2__"]
SK_SEED, SK_PRF = (bytes.fromhex("".join(f"{i + j:08x}" for j in range(4))) for i in (1, 5))
MESSAGE = bytes(32)
S = load()
number, word = int.from_bytes, lambda x: x.to_bytes(4)


def digits(data, bits, count):
    return [number(data) >> 8 * len(data) - bits * (i + 1) & 2**bits - 1 for i in range(count)]


def verify(seed, root, message, signature, h, d, w, l, total, k, t, m):
    """The formats that hashsig.cpp describes, one hash at a time."""
    at = 0

    def take(n=16):
        nonlocal at
        at += n
        return signature[at - n : at]

    def climb(node, index, height, *place):
        for z in range(height):
            pair = take() + node if index >> z & 1 else node + take()
            node = hash(*place, z + 1, index >> z + 1, pair)
        return node

    hash = lambda *a: S.tweaked_hash(seed, S.address(*a[:-1]), a[-1])
    heights = [(h + d - 1 - layer) // d for layer in range(d)]
    if m:
        inner = sha256(take(32) + seed + root + message).digest()
        y = digits(b"".join(sha256(inner + word(i)).digest() for i in range(0, 48, 8)), 32, k + 3)
        leaves = sorted({t + (x * t >> 32) for x in y[:k]})
        if len(leaves) < k or any(x * t % 2**32 < 2**32 % t for x in y[:k]):
            return False
        tree, key = (y[k] << 32 | y[k + 1]) % 2 ** (h - heights[0]), y[k + 2] % 2 ** heights[0]
        known = {i: hash(0, tree, 3, key, 0, i, take()) for i in leaves}
        end = at + 16 * m
        while 1 not in known:
            depth = max(known).bit_length()
            for i in sorted(known):
                if i.bit_length() == depth and i in known:
                    pair = {i: known.pop(i), i ^ 1: known.pop(i ^ 1, None) or take()}
                    known[i // 2] = hash(0, tree, 3, key, 1, i // 2, pair[i & ~1] + pair[i | 1])
        if at > end or any(take(end - at)):
            return False
        node = known[1]
    else:
        a, R = (t // k).bit_length() - 1, take()
        inner = R + seed + sha256(R + seed + root + message).digest()
        y = b"".join(sha256(inner + word(i)).digest() for i in range(4))
        sizes = [-(-bits // 8) for bits in (k * a, h - heights[0], heights[0])]
        tree = number(y[sizes[0] :][: sizes[1]]) % 2 ** (h - heights[0])
        key = number(y[sizes[0] + sizes[1] :][: sizes[2]]) % 2 ** heights[0]
        leaves = [i * 2**a + x for i, x in enumerate(digits(y, a, k))]
        roots = [climb(hash(0, tree, 3, key, 0, i, take()), i, a, 0, tree, 3, key) for i in leaves]
        node = hash(0, tree, 4, key, 0, 0, b"".join(roots))
    bits = w.bit_length() - 1
    for layer, height in enumerate(heights):
        if layer:
            tree, key = divmod(tree, 2**height)
        if total:
            digest = lambda c: hash(layer, tree, 7, key, 0, 0, node + word(c) + bytes(12))
            fits = lambda x: not number(x) % 2 ** (128 - l * bits) and sum(digits(x, bits, l)) == total
            counter = number(take(4))
            if not fits(digest(counter)) or any(fits(digest(c)) for c in range(counter)):
                return False
            start = digits(digest(counter), bits, l)
        else:
            start = digits(node, bits, 128 // bits)
            extra = l - len(start)
            start += [sum(w - 1 - x for x in start) >> bits * (extra - 1 - i) & w - 1 for i in range(extra)]
        ends = b""
        for i in range(l):
            x = take()
            for link in range(start[i], w - 1):
                x = hash(layer, tree, 0, key, i, link, x)
            ends += x
        node = climb(hash(layer, tree, 1, key, 0, 0, ends), key, height, layer, tree, 2, 0)
    return node == root and at == len(signature)


@cache
def slh_dsa(seed, R, h, d, k, t):
    """shrincs.py's root and signature, for a given randomizer."""
    a = (t // k).bit_length() - 1
    T = load(SPHX_LAYER_COUNT=d, SPHX_XMSS_HEIGHT=h // d, SPHX_FORS_HEIGHT=a, SPHX_FORS_COUNT=k)
    T.encode_message, T.PRF_msg_sl = lambda ctx, message: message, lambda *_: R
    root = T.xmss_node(SK_SEED, 0, h // d, seed, d - 1, 0)
    return root + T.slh_dsa_sign(MESSAGE, None, SK_SEED, None, seed, root, None)


def test(program, compare):
    for n, text in enumerate(SETS):
        h, d, _, _, total, k, t, m = p = [int(x) for x in text.split()]
        run = lambda mode: subprocess.check_output([program, mode, *text.split()], text=True)
        v = bytes.fromhex(run("vector"))
        assert verify(v[:16], v[16:32], MESSAGE, v[32:], *p)
        assert m or v[32:48] == sha256(v[:16] + bytes(48) + SK_PRF + MESSAGE + word(0)).digest()[:16]
        assert n > 2 or not compare or v[16:] == slh_dsa(v[:16], v[32:48], h, d, k, t)
        run("test")
        print(f"{text}: {len(v) - 32} bytes, digest {sha256(v).hexdigest()[:16]}, calls {run('count')}", end="")


if len(sys.argv) > 1:
    test(sys.argv[1], False)
else:
    with tempfile.TemporaryDirectory() as directory:
        for name, flags in ("One lane", ["-fno-tree-vectorize"]), ("Eight lanes", EIGHT_LANES):
            subprocess.run(["g++", "-O2", "-w", *flags, "hashsig.cpp", "-o", directory + "/h"], check=True)
            print(name)
            test(directory + "/h", True)
