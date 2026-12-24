#!/usr/bin/env python3
"""Varve beside committees that the adversary holds: a toy and the counts of proofs/second-committees.md.

Command: python3 calc/security/second-committees-varve.py   (from code/)
"""
from hashlib import shake_256
from itertools import product
from math import log2, ceil, comb
p = 3329
H = lambda label, *x: shake_256(repr((label, x)).encode()).digest(32)
val = lambda b: int.from_bytes(b, "big") % p
key = lambda sid, j, h, K: H("key", sid, j, h, K)                  # the short key at an address of the one row
pad = lambda sid, j, h, k: val(H("pad", sid, j, h, k))

def at(points, x):                                                   # the value at x of the polynomial through the points
    s = 0
    for i, y in points.items():
        w = 1
        for m in points:
            if m != i: w = w * (x - m) * pow(i - m, -1, p) % p
        s = (s + w * y) % p
    return s

def play(N, late, asked, test):
    """Session A is fit, parties 1 to f are corrupt and the set late did not deal. asked gives each honest party a table
    under which it must show a field. The result is the set of points of A's row that the adversary then holds."""
    f = (N - 1) // 3; T = N - f; own = {j: H("own", j) for j in range(1, N + 1)}
    name = {"A": H("session", "A"), "B": H("session", "B")}; joins = {"A": "joins of A", "B": "joins of B"}
    sid = {c: H("run", name[c], joins[c]) for c in name}
    D = [j for j in own if j not in late]; x = {j: pad(sid["A"], j, 0, key(sid["A"], j, 0, own[j])) for j in D}
    base = {i: x[i] for i in D[:T]}; P = {j: at(base, j) for j in range(N + 1)}
    helpers = D[:2 * f + 1]; K = {(j, h): H("capsule", j, h) for j in late for h in helpers}    # what j decapsulates
    line = {j: {**{0: P[j]}, **{-c: val(H("line", j, c)) for c in range(1, f + 1)}} for j in late}
    off = {(j, 0): (P[j] - x[j]) % p for j in D}
    off.update({(j, h): (at(line[j], h) - pad(sid["A"], j, h, key(sid["A"], j, h, K[j, h]))) % p for j, h in K})
    heads = {"true": ("A", sid["A"], joins["A"]), "false table, same name": ("A", sid["A"], joins["A"]),
             "stranger": ("B", sid["B"], joins["B"]), "stranger, copied run": ("B", sid["A"], joins["A"])}
    held = {j: P[j] for j in range(1, f + 1)}
    for j, table in asked.items():
        if table is None: continue
        chain, run, shown = heads[table]
        if test and H("run", name[chain], shown) != run: continue    # step 10: the party's own name must give the run
        if j in D: y = (pad(sid["A"], j, 0, key(run, j, 0, own[j])) + off[j, 0]) % p
        else: y = at({h: (pad(sid["A"], j, h, key(run, j, h, K[j, h])) + off[j, h]) % p for h in helpers[:f + 1]}, 0)
        if y == P[j]: held[j] = y
    if len(held) >= T: assert at(dict(list(held.items())[:T]), 0) == P[0]
    return set(held)

tables = [None, "true", "false table, same name", "stranger", "stranger, copied run"]
for N in (4, 7):
    f = (N - 1) // 3; T = N - f; honest = range(f + 1, N + 1); runs = 0; bad = {}
    for late in (set(), set(range(N - f + 1, N + 1))):
        for choice in product(tables, repeat=N - f):
            asked = dict(zip(honest, choice)); runs += 1
            counted = lambda kinds: f + sum(t in kinds for t in choice)
            for label, test, kinds in (("rule", True, tables[1:3]), ("control: no test of the run", False, tables[1:3]),
                                       ("control: votes on the true table alone count", True, tables[1:2])):
                if counted(kinds) < T <= len(play(N, late, asked, test)): bad[label] = bad.get(label, 0) + 1
    print("N =", N, ":", runs, "schedules; closed rows that open:", {k: bad.get(k, 0) for k in
          ("rule", "control: no test of the run", "control: votes on the true table alone count")})

up = lambda v: ceil(10 * v) / 10
print("log2 N_ct at 2^20 sessions: made | caps at birth, one committee | caps, any of 1,024 lasting keys | the same three with f + 1 batches")
for N in (25, 100):
    f = (N - 1) // 3
    row = lambda b: [up(20 + log2(v)) for v in (b * N * N + N * f, (N - 1) * b * N + N * N, (N - 1) * b * N + N * 1024)]
    print(N, row(1), row(f + 2))
print("log2 of the root term on uniform keys at Q = D = 2^64, N = 100, 2^20 sessions with 3 seeds each")
for label, stand in (("one committee", 0), ("1,024 lasting keys at any place", 1024), ("a bundle for each epoch, at its own place", 2 ** 20),
                     ("a bundle for each epoch, at any place", 100 * 2 ** 20)):
    print(label, up(log2(9) + (128 + log2(3 * 2 ** 20 + stand + 2) - 256) / 2))
print("log2 of the root term on shared keys at Q = D = 2^64, N = 100, 2^20 sessions:",
      [up(1 + (128 + 2 + 20 + log2(v) - 256) / 2) for v in (100 * 100 + 100 * 33, 99 * 100 + 100 * 100, 99 * 100 + 100 * 1024)], "(made, one committee, 1,024 keys)")
F = lambda N: (N - 1) // 3
print("part 2: bits from N + 2 to N f + 2:", {N: up(log2((N * F(N) + 2) / (N + 2))) for N in (10, 25, 100)})
fits = lambda N, r, c, top: (r + 2) + (r + N + 1) + c * r <= top * (r + 2)
sizes = [(N, r) for N in range(4, 129) for r in (1, 3, 2 ** 20)]
print("  the sum fits under (N f + 2)(N_r + 2):", all(fits(N, r, N * F(N), N * F(N) + 2) for N, r in sizes),
      "; control, under (N + 2)(N_r + 2):", all(fits(N, r, N * F(N), N + 2) for N, r in sizes))
def union(top, keys):                                                # sets of receivers over all degrees that a join list of L admits
    one = lambda n, f: comb(n, f + 2) + (comb(n, 2 * f + 1) if keys else 0)
    worst = max(sum(one(L, f) for f in {F(N) for N in range(max(L, 4), top + 1) if N - F(N) <= L}) for L in range(3, top + 1))
    return log2(worst / max(one(N, F(N)) for N in range(4, top + 1)))
for keys in (False, True):
    print("bits that the union over degrees adds, largest size 4 to 128,", "with" if keys else "without", "the keys' sets:", up(max(union(t, keys) for t in range(4, 129))))
print("  control, against the count at the largest size less one:", up(max(union(t, True) + log2(comb(t, F(t) + 2) / comb(t - 1, F(t) + 2)) for t in range(5, 129))))
