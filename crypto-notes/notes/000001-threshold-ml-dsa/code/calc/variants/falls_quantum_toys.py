"""Small exact tests for proofs/seed-engine-falls-quantum.md, each with a control that fails.
The first four illustrate a rule, and only their controls tell rules apart. The fifth can fail on the rule that it tests.

Run: python3 code/calc/variants/falls_quantum_toys.py
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from functools import cache
from itertools import combinations, product
from math import sqrt

import numpy as np

bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


def distance(a, b):
    na, nb = sum(a.values()), sum(b.values())
    return sum(abs(Fr(a[k], na) - Fr(b[k], nb)) for k in set(a) | set(b)) / 2


print("1. A step that gives cells, or a write, and a later showing, on state vectors")


def gap(M, early):
    """One phase query, then a cell w gets a fresh value, then w shows and the same register is queried again.
    The event is that the register has left its first state. early: w is known before the first query."""
    rs, total = np.random.RandomState(M), 0.0
    for w in range(M):
        T = rs.randint(2, size=M)
        if early:
            start = np.zeros(M)
            start[w], start[(w + 1) % M] = sqrt(0.5), sqrt(0.5)
        else:
            start = np.ones(M) / sqrt(M)
        for fresh in (0, 1):
            late = T.copy()
            late[w] = fresh
            end = start * (-1.0) ** T * (-1.0) ** late
            total += (1 - np.dot(start, end) ** 2) / (2 * M)
    return total      # the real game has 0


for M in (16, 256, 4096):
    p = gap(M, False)
    check("%d cells: the root is %.4f, under the term %.4f of Lemma 2 for the one query before it, and under the pair of Lemma 3 for a write, %.4f" % (M, sqrt(p), sqrt(2 / M), 2 / sqrt(M)), 0.9 * sqrt(2 / M) < sqrt(p) <= sqrt(2 / M))
check("control: with no such term the bound is 0, and the chance is %.4f at 256 cells" % gap(256, False), gap(256, False) > 0)
check("control: a cell that is known before the query (cells for a value that has shown, or a write at a known point) has %.2f" % gap(256, True), gap(256, True) > 0.49)

print("2. Values drawn ahead: chains of keys modulo 3, a parent with a next key and a pad, a child with a pad")
K = range(3)


def real_chain(named):
    out = Counter()
    cells = [(0, k, "next") for k in K] + [(0, k, "pad") for k in K] + ([(1, k, "pad") for k in K] if named else [])
    for vals in product(K, repeat=len(cells)):
        O = dict(zip(cells, vals))
        for g0 in K:
            g1 = O[0, g0, "next"]
            out[vals, g0, g1, O[0, g0, "pad"], O[1 if named else 0, g1, "pad"]] += 1
    return out


def drawn_chain(named, show):
    """show names the nodes whose entries the oracle shows. The view holds the oracle, the child's key and both pads."""
    full, seen = Counter(), Counter()
    cells = [(0, k, "next") for k in K] + [(0, k, "pad") for k in K] + ([(1, k, "pad") for k in K] if named else [])
    for vals in product(K, repeat=len(cells)):
        for g0, g1, p0, p1 in product(K, repeat=4):
            O = dict(zip(cells, vals))
            if 1 in show:
                O[1 if named else 0, g1, "pad"] = p1
            if 0 in show:
                O[0, g0, "next"], O[0, g0, "pad"] = g1, p0
            o = tuple(O[c] for c in cells)
            full[o, g0, g1, p0, p1] += 1
            seen[(o, g1, p0, p1), g0] += 1
    best = Counter()
    for (v, g0), c in seen.items():
        best[v] = max(best[v], c)
    return full, Fr(sum(best.values()), sum(seen.values()))


full, named_all = drawn_chain(True, (0, 1))
check("the drawn tree gives the real oracle, keys and pads: distance %s" % distance(real_chain(True), full), distance(real_chain(True), full) == 0)
late = drawn_chain(True, (1,))[1]
check("after a fall that shows the child only, the parent's key is named with chance %s" % late, late == Fr(1, 3))
check("control: if the oracle shows the parent's entries the chance is %.3f" % named_all, named_all > Fr(1, 3))
d = distance(real_chain(False), drawn_chain(False, (0, 1))[0])
check("control: calls that name no place give distance %.3f, the chance of equal keys and unequal pads" % d, d == Fr(2, 9))

print("3. Which points stay shut. A secret bit lies under a value of the oracle; distance of the views for both bits")


def fields(rule):
    """A key that hashes one field from each of two garblers, values modulo 3. Garbler 1 has fallen and garbler 2 has not."""
    views = [Counter(), Counter()]
    for r2 in K:
        for row in product((0, 1), repeat=3):      # the oracle on the shown field of garbler 1 and each string in field 2
            for private in (0, 1):      # the entry under both symbols
                key = private if rule == "each field" else row[r2]
                for secret in (0, 1):
                    views[secret][row, key ^ secret] += 1
    return distance(*views)


check("each shut field keeps the point shut: %s" % fields("each field"), fields("each field") == 0)
check("control: the field of one fixed garbler, which falls: %.3f" % fields("one field"), fields("one field") > 0)
hit = 1 - Fr(4, 5) ** 3
check("three fields modulo 5: one input holds a shut value with chance %s, under 3/5 and over 1/5" % hit, Fr(1, 5) < hit <= Fr(3, 5))


def step(rule):
    """A keeper's step reads a shut chain value and a key that has shown. The next chain value covers the secret."""
    views = [Counter(), Counter()]
    for ch in K:
        for g in product(K, repeat=3):
            for plain in product((0, 1), repeat=3):      # the table at each chain value beside the shown key
                for nxt in (0, 1):
                    row = list(plain)
                    if rule == "key":
                        row[ch] = nxt
                    for secret in (0, 1):
                        views[secret][g[ch], tuple(row), nxt ^ secret] += 1
    return distance(*views)


check("the point stays shut until chain value and key are open: %s" % step("both"), step("both") == 0)
check("control: it opens with the key alone: %.3f" % step("key"), step("key") > 0)

print("4. Known errors: eight pieces with errors of one half, and the marked one is left out")
for t in (Fr(5, 2), Fr(7, 2)):
    rows = list(product((Fr(-1, 2), Fr(1, 2)), repeat=8))
    one = Fr(sum(abs(sum(r[1:])) >= t for r in rows), len(rows))
    pick = Fr(sum(any(abs(sum(r) - x) >= t for x in r) for r in rows), len(rows))
    check("margin %s: a fixed mark %s, a mark that is picked after all pieces are read %s, the union %s; control: over the fixed one" % (t, one, pick, 8 * one), one < pick <= 8 * one)

print("5. A swap beside covers that are set late: four holders, one fall, two slots, points in GF(8)")


@cache
def mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1:
            r ^= a << i
    for i in (4, 3):
        if r >> i & 1:
            r ^= 0b1011 << (i - 3)
    return r


INV = {a: b for a in range(1, 8) for b in range(1, 8) if mul(a, b) == 1}
PT, SL, H = {1: 2, 2: 3, 3: 4, 4: 5}, (0, 1), (1, 2, 3, 4)
BS = ((1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4))      # the anchors {1, 2} and {3, 4}, each with one more holder
phi = cache(lambda U, s, j: mul(PT[j] ^ PT[U], INV[SL[s] ^ PT[U]]))
point = lambda x, s, j: xor(mul(x[U], phi(U, s, j)) for U in x if U != j)
sel = cache(lambda s, j: mul(PT[j] ^ SL[1 - s], INV[SL[s] ^ SL[1 - s]]))


def xor(it):
    r = 0
    for x in it:
        r ^= x
    return r


@cache
def word(B, j):
    r = mul(PT[j] ^ SL[0], PT[j] ^ SL[1])
    for l in H:
        if l not in B:
            r = mul(r, PT[j] ^ PT[l])
    return r


def bare(t, j):
    return xor(mul(sel(s, j), mul(point(t["u"][s], s, j), point(t["a"], s, j)) ^ point(t["m"][s], s, j)) for s in (0, 1))


def message(t, j):
    return bare(t, j) ^ xor(mul(t["w"][B], word(B, j)) for B in BS if j in B)


def run(bits, own, lin, sent, mode):
    """Signers 1 and 2 know a bit each. A sum of both bits shows, some holders send the bundle, holder 1 falls, the others send."""
    t = {"u": [dict(zip((2, 3, 4), bits[:3])), dict(zip((1, 3, 4), bits[3:6]))], "a": dict(zip(H, bits[6:])),
         "m": [dict(zip(H, lin[:4])), dict(zip(H, lin[4:8]))], "w": {B: lin[8 + 3 * i] | lin[9 + 3 * i] << 1 | lin[10 + 3 * i] << 2 for i, B in enumerate(BS)}}
    u1, u2, a = xor(t["u"][0].values()), xor(t["u"][1].values()), xor(t["a"].values())
    total = (u1 if mode == "real" else own) + u2
    msg = {j: message(t, j) for j in sent}
    if mode not in ("real", "no swap"):
        old = {j: bare(t, j) for j in msg}
        t["u"][0][3] ^= u1 ^ u2
        t["u"][1][1] ^= u1 ^ u2
        if len(sent) >= (4 if mode == "late repair" else 3) and mode != "no masks":
            for s in (0,) if mode == "one slot" else (0, 1):
                t["m"][s][1] ^= (u1 ^ u2) & a
        if mode != "plain covers":
            want = {j: old[j] ^ bare(t, j) for j in msg}
            key = (sent, tuple(want.values()))
            if key not in SOLVE:
                SOLVE[key] = next((d for d in product(range(8), repeat=4) if all(
                    xor(mul(x, word(B, j)) for x, B in zip(d, BS) if j in B) == want[j] for j in msg)), None)
            move = SOLVE[key]
            if move is None:
                return None
            for x, B in zip(move, BS):
                t["w"][B] ^= x
    for j in H:
        if j != 1 and j not in sent:
            msg[j] = message(t, j)
    shown = [x[U] for x in (*t["u"], t["a"], *t["m"]) for U in x if U != 1] + [t["w"][B] for B in BS if 1 in B]
    v = 0
    for x in [msg[j] for j in sorted(msg)] + shown:
        v = v << 3 | x
    return total, v


SOLVE = {}


def views(sent, mode):
    zero, basis = [0] * 20, []
    base = run([0] * 10, 0, zero, sent, "real")[1]
    for i in range(20):
        v = run([0] * 10, 0, [int(i == k) for k in range(20)], sent, "real")[1] ^ base
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    out = Counter()
    for bits in product((0, 1), repeat=10):
        for own in (0, 1):
            r = run(list(bits), own, zero, sent, mode)
            if r is None:
                out["stuck"] += 1
                continue
            v = r[1]
            for b in basis:
                v = min(v, v ^ b)
            out[r[0], v] += 1
    return out


SETS = [S for k in range(5) for S in combinations(H, k)]
real = {S: views(S, "real") for S in SETS}
d = [distance(real[S], views(S, "swap")) for S in SETS]
check("the fall comes after each of the 16 sets of senders, by rising size: distances %s" % " ".join(map(str, d)), not any(d))
# Each control runs on all 16 sets and names the sizes of the sets on which it must be off. A case in which no move of covers restores the messages counts as a view of its own.
for mode, sizes in (("no swap", (0, 1, 2, 3, 4)), ("plain covers", (1, 2, 3, 4)), ("no masks", (3, 4)), ("late repair", (3,)), ("one slot", (3, 4))):
    seen = [views(S, mode) for S in SETS]
    d = [distance(real[S], v) for S, v in zip(SETS, seen)]
    stuck = max(Fr(v["stuck"], sum(v.values())) for v in seen)
    check("control, %s: %s; no move of covers in up to %s of the cases" % (mode, " ".join("%.2f" % x if x else "0" for x in d), stuck), all(bool(x) == (len(S) in sizes) for S, x in zip(SETS, d)))
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
