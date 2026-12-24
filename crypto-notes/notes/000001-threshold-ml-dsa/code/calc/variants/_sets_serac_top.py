"""Sums modulo 11 on shared bits, for the rounding on 44 cells (proofs/other-sets-serac.md).

A bit of weight 2^i lies in column i mod 5, since 2^5 = -1 modulo 11 and a negative weight is a complement. A full adder takes three bits of a
column and a half adder two. Each is one Show, keeps one bit in the column and puts one into the next. A table ends a sum: four to six Shows
turn the last five or six bits into a code of four bits for the residue. The tables stand in _sets_serac_top.json, and sets_serac_top.py checks
each on all inputs and in all five turns of the columns. No table is claimed to be the shortest.
"""
import json
from functools import lru_cache
from heapq import heapify, heappop, heappush
from pathlib import Path

TABLES = {tuple(v["counts"]): v for v in json.loads((Path(__file__).resolve().parent / "_sets_serac_top.json").read_text()).values()}


def turn(c):
    """The rotation r of the columns that gives the listed form of these counts, and this form."""
    return max(((r, c[r:] + c[:r]) for r in range(5)), key=lambda x: x[1])


def step(c, i, n):
    c = list(c)
    c[i] -= n - 1
    c[(i + 1) % 5] += 1
    return tuple(c)


@lru_cache(None)
def small(c, goal, halves=3):
    """The least Shows from the counts c, and the moves. goal: 0 ends with a table, and else the largest number of bits that may stay."""
    if goal:
        best = (0 if sum(c) <= goal else 9999, ())
    else:
        best = (len(TABLES[turn(c)[1]]["shows"]) if turn(c)[1] in TABLES else 9999, ())
    for i in range(5):
        for k in (3, 2):
            if c[i] >= k and (k == 3 or halves):
                x, moves = small(step(c, i, k), goal, halves - (k == 2))
                if x + 1 < best[0]:
                    best = (x + 1, ((i, k),) + moves)
    return best


@lru_cache(None)
def plan(c, goal=0):
    """Shows, moves and the counts that are left."""
    layer = {tuple(c): ()}
    while sum(next(iter(layer))) > 12:
        new = {}
        for s, moves in layer.items():
            for i in range(5):
                if s[i] >= 3:
                    new.setdefault(step(s, i, 3), moves + ((i, 3),))
        layer = dict(sorted(new.items(), key=lambda kv: (max(kv[0]) - min(kv[0]), kv[0]))[:150])
    shows, moves = min((len(m) + small(s, goal)[0], m + small(s, goal)[1]) for s, m in layer.items())
    left = tuple(c)
    for i, k in moves:
        left = step(left, i, k)
    return shows, moves, left


def products(c):
    """Products in the Shows of a whole sum."""
    shows, moves, left = plan(c)
    return len(moves) + sum(len(x["products"]) for x in TABLES[turn(left)[1]]["shows"])


def columns(*words):
    """words: (shift, digits, count). The counts in the five columns."""
    c = [0] * 5
    for shift, digits, count in words:
        for i in range(digits):
            c[(shift + i) % 5] += count
    return tuple(c)


def rounds(ready, moves, table=True):
    """ready: for each column the rounds after which its bits stand. The same for the sum, taking the moves in order and the earliest bits first."""
    cols = [list(x) for x in ready]
    for h in cols:
        heapify(h)
    for i, k in moves:
        t = max(heappop(cols[i]) for _ in range(k))
        heappush(cols[i], t)
        heappush(cols[(i + 1) % 5], t + 1)
    return max(map(max, filter(None, cols))) + TABLES[turn(tuple(map(len, cols)))[1]]["rounds"] if table else [sorted(h) for h in cols]


def add(cols, const, moves):
    """Runs the moves on bits (arrays of 0 and 1). The value is const plus the bits times 2^column, modulo 11."""
    cols = [list(x) for x in cols]
    for i, k in moves:
        x = [cols[i].pop(0) for _ in range(k)]
        carry = x[0] & x[1] if k == 2 else (x[0] ^ x[2]) & (x[1] ^ x[2]) ^ x[2]
        cols[i].append(x[0] ^ x[1] ^ (x[2] if k == 3 else 0))
        if i == 4:
            carry, const = carry ^ 1, const - 1      # 32 c = (1 - c) - 1
        cols[(i + 1) % 5].append(carry)
    return cols, const % 11


def table(cols, const):
    """The four bits of the code, and the residue that each word of four bits stands for (None if it is no code word)."""
    r, form = turn(tuple(map(len, cols)))
    wires = [1]
    for i in range(5):
        for x in cols[(i + r) % 5]:      # past the last column the weight is -2^r 2^i
            wires.append(x ^ (i + r > 4))
            const += (i + r > 4) << (i + r) % 5
    lin = lambda m: _xor(w for n, w in enumerate(wires) if m >> n & 1)
    for s in TABLES[form]["shows"]:
        wires.append(_xor([lin(s["linear"])] + [lin(a) & lin(b) for a, b in s["products"]]))
    read = [None] * 16
    for v, word in enumerate(TABLES[form]["code"]):
        read[word] = (v * 2 ** r + const) % 11
    return wires[-4:], read


def _xor(xs):
    out = 0
    for x in xs:
        out = out ^ x
    return out
