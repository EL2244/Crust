#!/usr/bin/env python3
# Checks the linear part of proofs/adaptive-moulin-majority-ahead.md on a small prime: two resharings by rows from one
# sharing, repairs, and later openings that read the new shares. All values are linear forms in the coins and the key.
# (1) Secrecy: a change of the key is absorbed by the coins, for each pair of final corrupt sets.
# (2) Falls: given the view, the history of one more party is independent of all secrets.
# It also prints the terms of Theorem 7. Each check has controls that must fail.
# Run: python3 code/calc/security/adaptive-ahead-rows.py
# Expected output: adaptive-ahead-rows.out
import random
from itertools import combinations
from math import comb, log2

p = 10007
KEY = 2  # coordinates of the key vector; coordinate KEY is the blinding value


def rank(rows):
    rows, r, pivots = [dict(x) for x in rows], 0, {}
    for row in rows:
        while row:
            c = min(row)
            if c not in pivots:
                inv = pow(row[c], -1, p)
                pivots[c] = {k: v * inv % p for k, v in row.items()}
                r += 1
                break
            k, base = row[c], pivots[c]
            for j, v in base.items():
                x = (row.get(j, 0) - k * v) % p
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
    return r


def lin(*terms):
    out = {}
    for a, form in terms:
        for k, v in form.items():
            out[k] = (out.get(k, 0) + a * v) % p
    return {k: v for k, v in out.items() if v}


class World:
    """Old committee of n parties at degree f, new committee of n2 at degree f2 (the same committee if same)."""

    def __init__(self, n, f, S, n2, f2, S2, mode=""):
        self.count, self.rng = 0, random.Random(5)
        self.f, self.f2, self.public, self.secrets = f, f2, [], []
        self.old = {i: [] for i in range(1, n + 1)}
        self.new = {j: [] for j in range(1, n2 + 1)}
        self.key = [self.fresh() for _ in range(KEY)]
        self.key_vars = [min(x) for x in self.key]
        shared = [self.poly(k, f) for k in self.key]
        for i in self.old:
            self.old[i] += [self.at(c, i) for c in shared]
        masks = None
        for run in range(2):
            M, m = self.reshare(S, S2, shared, masks if mode == "mask twice" and run else None, mode)
            masks = (M, m)
            share = lambda j, l: lin((1, self.cell(M[l], j, 0)), (1, self.key[l]), (-1, self.cell(M[l], 0, 0)))
            for l in range(KEY):  # a later batch opens key less mask, with a dealt mask as its pivot
                pivot = self.poly(self.fresh(), f2)
                self.secrets.append(pivot[0])
                for j in self.new:
                    self.new[j].append(self.at(pivot, j))
                    self.public.append(lin((1, share(j, l)), (-1, self.at(pivot, j))))
        self.M = M

    def fresh(self):
        self.count += 1
        return {self.count: 1}

    def poly(self, secret, d):
        return [secret] + [self.fresh() for _ in range(d)]

    def at(self, c, x):
        return lin(*[(pow(x, k, p), v) for k, v in enumerate(c)])

    def cell(self, B, x, y):
        return lin(*[(pow(x, k, p) * pow(y, l, p), B[min(k, l), max(k, l)])
                     for k in range(self.f2 + 1) for l in range(self.f2 + 1)])

    def reshare(self, S, S2, shared, reuse, mode):
        f, f2, wd = self.f, self.f2, len(S) - self.f
        places = [(k, l) for l in range(f2 + 1) for k in range(l + 1)]
        if reuse:
            M, m = reuse
        else:
            M, m = [], []
            for dealing in range(-(-(KEY + 1) // wd)):
                B = {i: {x: self.fresh() for x in places} for i in S}
                b = {i: self.poly(B[i][0, 0], f) for i in S}
                for i in S:
                    self.old[i] += list(B[i].values()) + b[i]
                    for k in S:
                        self.old[k].append(self.at(b[i], k))
                    for j in self.new:  # a fallen party gets each dealer's row, present or not
                        self.new[j] += [self.cell(B[i], j, y) for y in range(f2 + 1)]
                for h in range(wd):
                    M.append({x: lin(*[(pow(i, h, p), B[i][x]) for i in S]) for x in places})
                    m.append([lin(*[(pow(i, h, p), b[i][k]) for i in S]) for k in range(f + 1)])
        gamma = self.rng.randrange(2, p)
        w = [pow(gamma, l + 1, p) for l in range(KEY)] + [1]
        for i in S:
            self.public.append(lin(*[(w[l], self.at(m[l], i)) for l in range(KEY + 1)]))
            self.public += [lin((1, self.at(shared[l], i)), (-1, self.at(m[l], i))) for l in range(KEY)]
            if mode == "blind opened":
                self.public.append(self.at(m[KEY], i))
        for j in S2:
            self.public += [lin(*[(w[l], self.cell(M[l], j, y)) for l in range(KEY + 1)]) for y in range(f2 + 1)]
        self.secrets += [self.cell(x, 0, 0) for x in M]
        return M, m

    def view(self, C, C2, extra=()):
        return self.public + sum((self.old[i] for i in C), []) + sum((self.new[j] for j in C2), []) + list(extra)

    def hides(self, view):
        without = [{k: v for k, v in x.items() if k not in self.key_vars} for x in view]
        return rank(view) == rank(without)

    def free(self, view, history):
        known = self.key + self.secrets
        return rank(view + known + history) - rank(view + known) == rank(view + history) - rank(view)


shapes = [("4 to 4, all take part", 4, 1, (1, 2, 3, 4), 4, 1, (1, 2, 3, 4), False),
          ("4 to 7, late parties on both sides", 4, 1, (1, 2, 4), 7, 2, (1, 2, 3, 5, 7), False),
          ("7 to 4", 7, 2, (1, 2, 3, 4, 6), 4, 1, (2, 3, 4), False),
          ("7 to itself", 7, 2, (1, 2, 3, 4, 5, 6), 7, 2, (2, 3, 4, 6, 7), True)]
wanted = lambda bad: "fails, as wanted" if bad else "DID NOT FAIL"
for name, n, f, S, n2, f2, S2, same in shapes:
    w = World(n, f, S, n2, f2, S2)
    if same:
        finals = [(C, C) for C in combinations(w.old, f)]
        steps = [(C, C, j, j) for s in range(f) for C in combinations(w.old, s) for j in w.old if j not in C]
    else:
        finals = [(C, C2) for C in combinations(w.old, f) for C2 in combinations(w.new, f2)]
        steps = [(C, C2, j, None) for C in combinations(w.old, f - 1) for C2 in list(combinations(w.new, f2))[:3]
                 for j in w.old if j not in C]
        steps += [(C, C2, None, j) for C in list(combinations(w.old, f))[:3] for s in range(f2)
                  for C2 in list(combinations(w.new, s))[:4] for j in w.new if j not in C2]
    a = all(w.hides(w.view(C, C2)) for C, C2 in finals)
    b = all(w.free(w.view(C, C2), (w.old[i] if i else []) + (w.new[j] if j else [])) for C, C2, i, j in steps)
    print("%s: secrecy on %d final sets: %s; %d falls: %s" % (name, len(finals), "pass" if a else "FAIL", len(steps), "pass" if b else "FAIL"))
    C, C2 = finals[0]
    u, v = [j for j in w.new if j not in C2][:2]
    print("    control, one cell between two honest parties:", wanted(not w.hides(w.view(C, C2, [w.cell(w.M[0], u, v)]))))
    print("    control, one row too many:", wanted(not w.free(w.view(C, C2), w.new[u])))
    print("    control, one old party too many:", wanted(not w.free(w.view(C, C2), w.old[[i for i in S if i not in C][0]])))
    x = World(n, f, S, n2, f2, S2, "blind opened")
    print("    control, blinding value opened:", wanted(not x.hides(x.view(C, C2))))
    x = World(n, f, S, n2, f2, S2, "mask twice")
    print("    control, one mask in two runs, on other coins, with the same blinding value:", wanted(not x.hides(x.view(C, C2))))

q = 8380417
P = 240 * q * 2**13 + 1
add = lambda *b: max(b) + log2(sum(2.0 ** (x - max(b)) for x in b))
sets = lambda m, f: log2(sum(comb(m, j) for j in range(f + 1)))
e1 = log2(2944 / P**16 + 1280 / q**32)
print("log2 of eps_row = n(N, f) n(N', f') N'^2 eps_1, at equal sizes; eps_1 = %.1f" % e1)
for N in (4, 10, 25, 100, 128):
    f = (N - (N - 1) // 3 - 1) // 2
    print("    N = %3d, f = %2d: check %.1f, rows and repairs %.1f" % (N, f, sets(N, f) - 329, 2 * sets(N, f) + 2 * log2(N) - 690))
ell = 22 + log2(43) + 14
for Q in (128, 180):
    print("log2 of Leaf at Q = 2^%d, l = 2^%.1f: classical %.1f, quantum %.1f"
          % (Q, ell, add(2 * Q, Q + ell) - 640, add(4 + ell + add(Q, ell) + 0.5 - 320, log2(40 * 7.389057) + 3 * add(Q, ell) - 640)))
Q, D, c = 128, 32, 11.26
print("log2 of the ML-KEM term at Q = 2^128, D = 2^32, with 4 D Q / 2^256 for each slot")
for name, places in (("25 parties, one committee, 2^41 runs", log2(600) + 41), ("key runs", 52),
                     ("the static cap", 71), ("kept, two slots for each ordered pair of places that may meet in 2^13 committees of 100",
                                                log2(2 * 2 * 100 * 100 * (2**13 * (2**13 - 1) // 2 + 2**13))),
                     ("the same, if 2^13 lists may show one key", log2(2 * 2 * 100 * 100 * (2**13 * (2**13 - 1) // 2 + 2**13)) + 13),
                     ("kept, on a count that the rules do not give", 32),
                     ("kept, the ciphertexts made if the network holds erasure back", log2(2 * 100 * 100 * (2**13 * (2**13 - 1) // 2) + 100 * 100 * 2**13))):
    kem, search = places + 2 + D + Q - 256, D + Q - 256
    whole = log2((c * 2 ** (kem / 2) + 6 * 2 ** (search / 2)) ** 2 + 2**kem + 9 * 2**search)
    print("    %s (2^%.1f slots): Kem %.1f, in Theorem 2 %.1f" % (name, places, kem, whole))
