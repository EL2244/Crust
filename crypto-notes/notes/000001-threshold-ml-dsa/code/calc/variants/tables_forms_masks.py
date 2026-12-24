"""Masks of sketches in robust Frazil (proofs/tables-forms-steps.md, section 2): the rank of the map from pieces to the mask and the named points.

Run:  python3 tables_forms_masks.py          (some seconds)

A mask of an honest pair {j, l} has one piece for each set U of f holders without j and l, and is read at 0, at j and at l. For each form f points are named, on a set that holds the corrupt set C.
Mask and points outside C are uniform and independent exactly if the map to them from the pieces of the sets over C is onto.
Points lie in GF(256) and modulo P. From f = 5 on only the sets inside C and g + 3 further holders are taken, for g = f - |C|, which can only lower the rank.
"""
import random
from itertools import combinations

P = 60392640 * 8380417 + 1


class Prime:
    name = "modulo P"
    def point(F, j): return j + 1
    def sub(F, a, b): return (a - b) % P
    def mul(F, a, b): return a * b % P
    def inv(F, a): return pow(a, -1, P)


class Binary:
    name = "in GF(256)"
    def __init__(F):
        F.exp, x = [], 1
        for _ in range(255):
            F.exp.append(x)
            x ^= x << 1 ^ (0x11b if x & 128 else 0)
        F.log = {x: i for i, x in enumerate(F.exp)}
    def point(F, j): return j + 1
    def sub(F, a, b): return a ^ b
    def mul(F, a, b): return a and b and F.exp[(F.log[a] + F.log[b]) % 255]
    def inv(F, a): return F.exp[-F.log[a] % 255]


def factor(F, U, a, x):
    """phi_U(x) / phi_U(a)."""
    out = 1
    for u in U:
        out = F.mul(out, F.mul(F.sub(F.point(u), x), F.inv(F.sub(F.point(u), a))))
    return out


def rank(F, rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        t = F.inv(rows[r][c])
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                s = F.mul(rows[i][c], t)
                rows[i] = [F.sub(x, F.mul(s, y)) for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows): break
    return r


def onto(F, f, c, rng):
    """c corrupt holders and an honest pair. Tells whether the map is onto."""
    N = 3 * f + 1
    C = rng.sample(range(N), c)
    j, l = rng.sample([x for x in range(N) if x not in C], 2)
    over = lambda out: C + rng.sample([x for x in range(N) if x not in C and x not in out], f - c)
    named = [(0, over([]))] + [(F.point(e), over([e])) for e in (j, l)]
    Y, g = [x for x in range(N) if x not in (j, l) and x not in C], f - c
    sets = [C + list(W) for W in combinations(Y if f <= 4 or g == 0 else rng.sample(Y, g + 3), g)]
    rows = [[1] * len(sets)] + [[factor(F, U, a, F.point(x)) for U in sets] for a, A in named for x in A if x not in C]
    return rank(F, rows) == len(rows)


rng, bad = random.Random(1), 0
for F in (Binary(), Prime()):
    for f in range(1, 9):
        n = 12 if f <= 4 else 3
        got = [sum(onto(F, f, c, rng) for _ in range(n)) for c in range(f + 1)]
        ok = got == ([n] * (f + 1) if f > 1 else [0, n])
        bad += not ok
        print("%s %s, f = %d: of %d cases for each number of corrupt holders from 0 to f, onto in %s" % ("ok  " if ok else "FAIL", F.name, f, n, ", ".join(map(str, got))))
raise SystemExit(bad)
