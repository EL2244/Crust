#!/usr/bin/env python3
"""Lemma 0 of proofs/simplex-prepared.md: honest posts lie within the bounds of the board.

    python3 prepared_fit.py

The constants are read from the Rust source. For each N from 4 to 128 and each plan below, the script forms the
largest honest body and part of each step, over all counts of dealers and active parties that the cores admit,
and compares them with max_head and max_part of commonware/prepared/src/board.rs.
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[3]


def const(path, name):
    return re.search(rf"const {name}: usize = ([^;]+);", (ROOT / path).read_text()).group(1)


SEED, KEYS, BOARD = "code/varve/src/", "code/varve-keys/src/", "commonware/prepared/src/board.rs"
WIDTH, TAIL = int(const(SEED + "setup.rs", "WIDTH")), int(const(SEED + "setup.rs", "TAIL"))
DIGEST, CAPSULE = int(const(SEED + "wire.rs", "DIGEST")), int(const(SEED + "wire.rs", "CAPSULE"))
VERIFYING, ROWS = int(const(SEED + "wire.rs", "VERIFYING")), int(const(SEED + "deal.rs", "ROWS"))
VECTOR, DIGITS = int(const(KEYS + "ring.rs", "VECTOR")), int(const(KEYS + "secret.rs", "DIGITS"))
LARGE, BLIND = int(const(BOARD, "LARGE")), int(const(BOARD, "BLIND"))
assert const(SEED + "setup.rs", "COIN") == "2 * WIDTH + TAIL - 1"
assert const(KEYS + "secret.rs", "SQUARES") == "8 * VECTOR + 32"
COIN, SQUARES = 2 * WIDTH + TAIL - 1, 8 * VECTOR + 32
SIG87 = 4627  # FIPS 204, Table 2
SIG65 = int(const("code/varve/src/wire.rs", "SIGNATURE"))


def up(a, b):
    return -(-a // b)


def pk(n):
    return n + up(n, 2)


def bounds(n, f, rows, keys):
    t, pads = n - f, WIDTH * rows + TAIL * keys
    pairs, other = pads + WIDTH * rows, CAPSULE + pk(3 * n * BLIND)
    part = {
        "deal": CAPSULE + pk(pairs + COIN + BLIND),
        "spread": pk(up(WIDTH * n * rows + f * pads, f + 1)),
        "keys deal": CAPSULE + 2 * pk(up(keys * (SQUARES + DIGITS), t - f) + BLIND),
        "keys spread": pk(up(keys * SQUARES, f + 1)),
        "keys spread keys": pk(up(keys * (VECTOR + TAIL), f + 1)),
    }
    body = {
        "join": CAPSULE + 2 * LARGE,
        "answer": f * (DIGEST + part["deal"]),
        "file": f * (CAPSULE + pk(pairs)),
        "spread": pk(WIDTH * rows * f),
        "gather": part["spread"],
        "keys gather": DIGEST + part["keys spread"],
        "keys digits": pk(keys * DIGITS),
        "keys gather keys": part["keys spread keys"],
    }
    return (lambda s: 8 + DIGEST * n + body.get(s, other) + LARGE), (lambda s: part.get(s, 0))


def honest(n, f, rows, keys, d, blind=ROWS):
    """Step, body and part for d dealers, members or active parties, T <= d <= N."""
    t, pads = n - f, WIDTH * rows + TAIL * keys
    pairs, missing = pads + WIDTH * rows, n - d
    dealt, entries = CAPSULE + pk(pairs + COIN + blind), pk(up(WIDTH * d * rows + (d - t) * pads, f + 1))
    out = [
        ("join", CAPSULE + (2 if keys else 1) * VERIFYING, 0),
        ("deal", pk(blind * (f + 1)), dealt),
        ("state", (1 + DIGEST) * d, 0),
        ("answer", f * (1 + 32 + 4 + dealt - CAPSULE), 0),
        ("file", missing * (CAPSULE + pk(pairs)), 0),
        ("echo", 0, 0),
        ("coin", pk(COIN), 0),
        ("spread", pk(WIDTH * rows * missing), entries),
        ("gather", entries, 0),
    ]
    if keys:
        both = pk(up(keys * (SQUARES + DIGITS), d - f) + blind) + pk(up(keys * SQUARES, d - f) + blind)
        squares, made = pk(up(keys * SQUARES, f + 1)), pk(up(keys * (VECTOR + TAIL), f + 1))
        out += [
            ("keys join", CAPSULE, 0),
            ("keys deal", pk(blind * (3 * f + 1)), CAPSULE + both),
            ("keys state", (1 + DIGEST) * d, 0),
            ("keys spread", 0, squares),
            ("keys gather", DIGEST + squares, 0),
            ("keys decide", DIGEST, 0),
            ("keys reveal", 32, 0),
            ("keys digits", pk(keys * DIGITS), 0),
            ("keys spread keys", 0, made),
            ("keys gather keys", made, 0),
        ]
    return out


def run(blind):
    plans = [(1, 0), (1, 1), (7, 3), (1000, 0), (1000, 33), (2**20 + 960, 0), (2**20 + 960, 2**14)]
    room, most, cases = {}, 0, 0
    for n in range(4, 129):
        f = (n - 1) // 3
        for rows, keys in plans:
            head_bound, part_bound = bounds(n, f, rows, keys)
            for d in range(n - f, n + 1):
                for step, body, part in honest(n, f, rows, keys, d, blind):
                    head = 4 + 2 + (DIGEST * n if part else 0) + body + 4 + (SIG65 if step == "join" else SIG87)
                    spare = (head_bound(step) - head, part_bound(step) - part)
                    old = room.get(step, spare)
                    room[step] = (min(old[0], spare[0]), min(old[1], spare[1]))
                    most = max(most, head_bound(step), f * (4 + part_bound(step)) * ("deal" in step or step == "keys spread"))
                    cases += 1
    return room, most, cases


room, most, cases = run(ROWS)
print(f"{cases:,} cases; least spare bytes in the head and in a part")
for step, (head, part) in room.items():
    print(f"{step:<18} {head:>6} {part:>4}")
assert all(head >= 0 and part >= 0 for head, part in room.values())
assert most < 2**32
print(f"largest bound on a head or a bundle: {most:,} bytes, under 2^32")
control = run(BLIND + 1)[0]
assert control["deal"][1] < 0 and control["keys deal"][1] < 0
print(f"control: {BLIND + 1} blinding values exceed the bound of a part")
