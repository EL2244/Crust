#!/usr/bin/env python3
"""The one inequality behind Lemma 1 of proofs/quantum-three-tables.md, on whole operators of small size.
Run: python3 three_tables_toy.py   (from code/calc/variants; needs numpy; under two minutes)

For s cells, w tables of M entries and values in Z_y it forms the map iota P and the error J iota P - iota P J0 of a turn on k cells,
on all states of the run with uniform addresses, and compares the largest squared norm with k A1 + k^2 A2 at the exact chances p_c.
Controls: with no cut to good databases iota is no isometry, and one table passes the bound of three.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb

import numpy as np


def stopping(cells):
    return all(v > 1 for v in Counter((r, a) for u in cells for r, a in enumerate(u)).values())


def good(cells):
    return not any(stopping(c) for j in range(2, len(cells) + 1) for c in combinations(cells, j))


def chance(c, m, w):
    one = sum(all(v > 1 for v in Counter(b).values()) for b in product(range(m), repeat=c)) / m**c
    return one**w


def bound(s, k, m, w):
    a1 = sum(c * comb(s - 1, c - 1) * chance(c, m, w) for c in range(2, s + 1))
    a2 = sum(comb(s - 1, c - 2) * chance(c, m, w) for c in range(2, s + 2))
    return k * a1 + k * k * a2


def run(s, m, w, y, cut=True):
    """Returns the largest deviation of iota* iota from a projection-like diagonal, and the squared norms of the error for k = 1..s."""
    addresses = list(product(range(m), repeat=w))
    tables = np.array(list(product(range(y), repeat=w * m)), dtype=np.int8)
    value = {u: sum(tables[:, r * m + a].astype(int) for r, a in enumerate(u)) % y for u in addresses}
    basis = list(product([None] + list(range(y)), repeat=s))  # a cell is empty, or holds a value beside uniform addresses
    index = {b: i for i, b in enumerate(basis)}
    nu, nt = len(addresses), len(tables)

    @lru_cache(None)
    def iota(phi):
        """Rows: tables. Columns: the basis. The part of iota P on the database of addresses phi."""
        full = [x for x in range(s) if phi[x] is not None]
        out = np.zeros((nt, len(basis)))
        if cut and not good([phi[x] for x in full]):
            return out
        code = np.zeros(nt, dtype=int)
        for x in range(s):
            code = code * (y + 1) + (0 if phi[x] is None else value[phi[x]] + 1)
        out[np.arange(nt), code] = (y / nu) ** (len(full) / 2) / nt**0.5
        return out

    def ideal(cells):
        j = np.zeros((len(basis), len(basis)))
        for b, i in index.items():
            for x in cells:
                if b[x] is None:
                    for z in range(y):
                        j[index[b[:x] + (z,) + b[x + 1:]], i] -= y**-0.5
                else:
                    j[index[b[:x] + (None,) + b[x + 1:]], i] += y**-0.5
        return j

    turns = [ideal(range(k)) for k in range(1, s + 1)]
    grams, same = [np.zeros_like(t) for t in turns], 0.0
    for phi in product([None] + addresses, repeat=s):
        here, real = iota(phi), np.zeros((nt, len(basis)))
        g = here.T @ here
        full = sum(u is not None for u in phi)
        cols = [i for b, i in index.items() if all((b[x] is None) == (phi[x] is None) for x in range(s))]
        d = np.diag(g)[cols] * nu**full
        same = max(same, float(np.abs(d - 1).max()) if d.any() else 0.0)
        for k in range(1, s + 1):
            x = k - 1
            if phi[x] is None:
                real = real + sum(iota(phi[:x] + (u,) + phi[x + 1:]) for u in addresses) * nu**-0.5
            else:
                real = real - iota(phi[:x] + (None,) + phi[x + 1:]) * nu**-0.5
            e = real - here @ turns[k - 1]
            grams[k - 1] += e.T @ e
        if iota.cache_info().currsize > 3000:
            iota.cache_clear()
    return same, [float(np.linalg.eigvalsh(g)[-1]) for g in grams]


if __name__ == "__main__":
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    for s, m, y in ((2, 2, 2), (3, 2, 2), (3, 2, 3), (4, 2, 2), (2, 3, 2), (3, 3, 2)):
        same, norms = run(s, m, 3, y)
        bounds = [bound(s, k, m, 3) for k in range(1, s + 1)]
        check(same < 1e-9 and all(a <= b + 1e-9 for a, b in zip(norms, bounds)),
              "s = %d, M = %d, y = %d: iota keeps norms on good databases; error; bound for k = 1.. : %s" % (s, m, y, ", ".join("%.4f; %.4f" % p for p in zip(norms, bounds))))
    check(run(3, 2, 3, 2, cut=False)[0] > 0.5, "control: with no cut iota changes a norm by %.2f" % run(3, 2, 3, 2, cut=False)[0])
    one = run(3, 3, 1, 2)[1]
    check(one[0] > bound(3, 1, 3, 3) and one[0] <= bound(3, 1, 3, 1), "control: one table at s = 3, M = 3 gives %.4f, over the %.4f of three tables and under its own %.4f" % (one[0], bound(3, 1, 3, 3), bound(3, 1, 3, 1)))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
