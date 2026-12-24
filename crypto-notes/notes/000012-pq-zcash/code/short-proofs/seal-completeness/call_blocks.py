"""call_blocks.py CIRCUIT: the check of Lemma W on a seal's circuit file.

A circuit has 32 sparse matrices over GF(2^192), whose entries are three words of GF(2^64). Matrices 0 to 2 give the
rows a b = c, matrix 3 the linear rows, and matrices 8, 16 to 23 and 24 to 31 the rows c = sum of a_i b_i. Column
256 u + j is word j of block u, and word 168 of block 0 is the constant 1.
A block is shown to be a call block by a linear constraint that sets its word 167 to a constant with bit 56 set, plus
multiples of values that a constraint forces to be 0 or 1, by words with bit 56 clear.
"""

import sys
import numpy as np

ONE, CONTROL, BIT = 168, 167, 1 << 56


def load(path):
    w = np.fromfile(path, dtype="<u8")
    assert w[4] == 0 and w[1] == 0, "a seal has no copies and no zone"
    at, lists = 8, []
    for _ in range(64):
        rows, n = int(w[at]), int(w[at + 1])
        ends = [0] + [int(x) for x in w[at + 2 : at + 2 + rows]]
        e = w[at + 2 + rows : at + 2 + rows + 4 * n].reshape(n, 4).tolist()
        lists.append([e[ends[y] : ends[y + 1]] for y in range(rows)])
        at += 2 + rows + 4 * n
    assert at == len(w) and not any(lists[:32])
    return int(w[0]), int(w[2]), lists[32:]


def mul(a, b):
    r = 0
    while b:
        r ^= a * (b & 1)
        a, b = a << 1, b >> 1
        if a >> 64:
            a ^= 1 << 64 | 0x1B
    return r


def inv(a):
    r = 1
    for _ in range(63):
        a = mul(a, a)
        r = mul(r, a)
    return r


def part(m, y, j):
    """Coordinate j of row y, as a linear form over GF(2^64)."""
    return {c[0]: c[1 + j] for c in (m[y] if y < len(m) else []) if c[1 + j]}


def bits(m):
    """The linear forms f for which some constraint says f f = f."""
    out = []
    for c, pairs in [(2, [(0, 1)]), (8, [(16 + i, 24 + i) for i in range(8)])]:
        for y in range(len(m[c])):
            if any(part(m[b], y, 1) or part(m[b], y, 2) for _, b in pairs):
                continue  # with right factors over GF(2^64), each coordinate is a constraint of its own
            for j in range(3):
                live = [(a, b) for a, b in pairs if part(m[a], y, j) and part(m[b], y, 0)]
                f = part(m[c], y, j)
                if len(live) == 1 and f and f == part(m[live[0][0]], y, j) == part(m[live[0][1]], y, 0):
                    out.append(f)
    return out


def call_blocks(m):
    by_column = {}
    for f in bits(m):
        for c in f:
            if c != ONE:
                by_column.setdefault(c, []).append(f)
    found = set()
    for y in range(len(m[3])):
        for j in range(3):
            row = part(m[3], y, j)
            for c in [c for c in row if c % 256 == CONTROL]:
                s = inv(row[c]) if row[c] != 1 else 1
                rest, ok = {k: mul(v, s) for k, v in row.items() if k != c}, True
                while ok and set(rest) - {ONE}:
                    k = min(set(rest) - {ONE})
                    fits = [f for f in by_column.get(k, []) if set(f) - {ONE} <= set(rest)]
                    if not fits:
                        ok = False
                        break
                    f = max(fits, key=len)
                    t = mul(rest[k], inv(f[k]) if f[k] != 1 else 1)
                    ok = not t & BIT
                    for x, v in f.items():
                        rest[x] = rest.get(x, 0) ^ mul(t, v)
                        if not rest[x]:
                            del rest[x]
                if ok and rest.get(ONE, 0) & BIT:
                    found.add(c // 256)
    return found


ident, committed, m = load(sys.argv[1])
read = {e[0] for a in m for row in a for e in row}
calls = call_blocks(m)
outside = sorted({c // 256 for c in read if c % 256 < 188 and c // 256 not in calls and not 168 <= c <= 175})
print(f"circuit {ident}: last block read {max(read) // 256}, of {committed} committed")
print("reads only words 166 to 207:", all(166 <= c % 256 <= 207 for c in read))
print(f"call blocks: {len(calls)}; block 0 is one: {0 in calls}")
print("other blocks in which it reads words 166 to 187, apart from 168 to 175 of block 0:", outside)

# control: bit 56 cleared in the constant of the constraint on the last call block
u = max(calls)
for row in m[3]:
    for j in [j for e in row for j in (1, 2, 3) if e[0] == 256 * u + CONTROL and e[j]]:
        for e in row:
            if e[0] == ONE:
                e[j] ^= BIT
print(f"control, with the call of block {u} switched off: it is a call block: {u in call_blocks(m)}")
