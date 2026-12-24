#!/usr/bin/env python3
"""Computed figures of the page that are not round errors.

Prints: the sums of losses (Section 2, and Section 0 of terminal-proof-joins.md), the
bits per opened column (Section 3.1), the calls that each
layer proves, the chance that a nonce meets the cap on paths (Section 4.1), the bytes
that the suffixes export (Section 5), and the chance that a mask drops rank (Section 6).
"""
import math
import os
import random
import re
import subprocess
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
SHAPES = os.path.join(HERE, "..", "shapes")


def bits(steps):
    """log2 of the query count C = 2^128 x at which the losses add up to 1.

    A step with clash count j loses x/16 + j x^2/2.  The history proof adds
    x/4096 + x^2, and collisions add x^2/2.
    """
    a = len(steps) / 16 + 1 / 4096
    b = float(sum(steps)) / 2 + 1.5
    return 128 + math.log2((-a + math.sqrt(a * a + 4 * b)) / (2 * b))


def sums():
    print("sums of losses: clash counts of the steps above the history proof, bits")
    s, w = Fr(5, 3), [1, 1]  # sorted tree or BLAKE3 level; the two wallet proofs
    rows = [
        ("tower, top", [1, s] + w),
        ("tower, terminal of two layers, plain last tree", [1, 1, s] + w),
        ("tower, terminal of two layers, sorted", [s, 1, s] + w),
        ("tower, terminal of three layers, sorted", [s, 1, 1, s] + w),
        ("inner top, two layers", [s, 1, 4, s] + w),
        ("inner top, three layers", [s, 1, 1, 4, s] + w),
        ("ranked merges, wrap", [s] * 6 + w),
        ("terminal in place of the wrap, two layers", [s, 1, 4] + [s] * 5 + w),
        ("terminal in place of the wrap, three layers", [s, 1, 1, 4] + [s] * 5 + w),
        ("merged form, two layers", [s, 1, 4] + [s] * 4 + w),
        ("merged form, three layers", [s, 1, 1, 4] + [s] * 4 + w),
    ]
    for name, steps in rows:
        print(f"  {name:48s} {bits(steps):.2f}")
    for j in (1, Fr(5, 3), 2, 4):
        a, b = (1 + 2**-18) / 16, float(j) / 2
        x = (-a + math.sqrt(a * a + 4 * b)) / (2 * b)
        print(f"  one step of Theorem 4 with j = {j}: {128 + math.log2(x):.2f}")


def per_column():
    n, k, a = 2**23, 450, 708
    j = math.sqrt(n * k)
    print(f"last layer of the tower's terminal: Johnson bound {j:.0f}, "
          f"{math.log2(n / j):.1f} bits a column there, {math.log2(n / a):.1f} at a = {a}")


def read(name):
    head, layers = {}, []
    for line in open(os.path.join(SHAPES, name)):
        words = line.split()
        if not words or line[0] == "#":
            continue
        d = dict(x.split("=") for x in words if "=" in x)
        layers.append(d) if words[0] == "layer" else head.update(d)
    return head, layers


def nodes(pos, arity, depth):
    """Nodes on the paths of the positions, as the hidden layers count them."""
    return sum(len({p // arity**h for p in pos}) for h in range(1, depth + 1))


def siblings(pos, depth, trees):
    """Digests that a pruned opening of a binary forest sends."""
    total, level = 0, set(pos)
    for _ in range(depth):
        up = {p // 2 for p in level}
        total += 2 * len(up) - len(level)
        level = up
    return total + trees - len(level)


def share(test, n, q, rng, runs=20000):
    return sum(test(rng.sample(range(n), q)) for _ in range(runs)) / runs


def per_shape():
    print("shape: BLAKE3 calls of the program; Keccak calls that each later layer proves;")
    print("       share of nonces whose positions meet the cap, by tree (- for a sorted tree)")
    rng = random.Random(1)
    key = lambda s: [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", s)]
    lo = 1
    for name in sorted((f for f in os.listdir(SHAPES) if not f.startswith("recursive-design")), key=key):
        head, layers = read(name)
        out = subprocess.run([sys.executable, os.path.join(HERE, "round_errors.py"), os.path.join(SHAPES, name)],
                             capture_output=True, text=True, check=True).stdout
        calls = re.findall(r"calls in (\d+)", out)
        caps = []
        for i, d in enumerate(layers):
            trees = [("j", 5)] * ("jk" in d) + [("", 2 if i == len(layers) - 1 else 5)]
            for pre, arity in trees:
                depth, m = map(int, (d[pre + "dep"] + "x1").split("x")[:2])
                n, q = m * arity**depth, int(d[pre + "q"])
                if arity == 5:
                    cap = int(d[pre + "nodes"])
                    p = share(lambda s: nodes(s, 5, depth) <= cap, n, q, rng)
                elif "gst" in d:
                    caps.append("-")
                    continue
                else:
                    cap = int(d["maxpath"]) // 256
                    p = share(lambda s: siblings(s, depth, m) <= cap, n, q, rng)
                lo = min(lo, p)
                caps.append(f"{p:.2f}")
        blake = int(head["nb"]) * int(head.get("kc", 1))
        print(f"  {name[:-4]:30s} {blake:7d}; {', '.join(calls):9s}; {' '.join(caps)}")
    print(f"  least share {lo:.3f}")


def exports():
    print("bytes that the cycle's suffix exports, packed:", math.ceil(sum(132 + j - 18 for j in (5, 5, 4, 5, 5, 5, 5)) / 8))
    print("bytes for eight rounds on 50 variables, packed:", math.ceil((8 * (132 - 18) + 50) / 8))
    print("errors of the continuation, bits: combining 64 and 128 claims",
          ", ".join(f"{128 + 7 - math.log2(m):.2f}" for m in (6, 7)),
          f"; sumcheck round {128 + 5 - 1:.2f}; suffix round on 5 and on 7 variables",
          ", ".join(f"{132 + j - math.log2(2**j - 1):.2f}" for j in (5, 7)))


def aborts():
    print("masked layer of one level:")
    for L in (20, 21):
        q = 2.0**L
        print(f"  a random 2 x 3 matrix drops rank at one of Q = 2^{L} points: about 2^{math.log2(q * (q**-2 + q**-3)):.1f}")


sums()
per_column()
exports()
aborts()
per_shape()
