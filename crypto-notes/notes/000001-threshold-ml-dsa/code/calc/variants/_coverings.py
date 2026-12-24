"""Families of sets for proofs/seed-engine-coverings.md. A set of holders is a mask of 25 bits.

_coverings.txt lists base sets. A family is the union of their orbits under a group: PSL(2, 23) on the projective line with one holder fixed ('line'),
the semilinear maps of GF(25) ('field'), and two groups on a grid of five by five ('grid', 'even'). coverings_sets.py tests each family on all sets of 8.
"""
from itertools import combinations
from pathlib import Path

import numpy as np

N, F, Q, P = 25, 8, 8380417, 1021


def close(gens):
    seen, todo = {tuple(range(N))}, [tuple(range(N))]
    while todo:
        x = todo.pop()
        for g in gens:
            y = tuple(g[i] for i in x)
            if y not in seen:
                seen.add(y); todo.append(y)
    return np.array(sorted(seen))


def group(name):
    if name == "line":
        def move(a, b, c, d):
            frac = [(a * x + b, (c * x + d) % 23) for x in range(23)] + [(a, c)]
            return [n * pow(m, -1, 23) % 23 if m else 23 for n, m in frac] + [24]
        return close([move(1, 1, 0, 1), move(2, 0, 0, 1), move(0, 22, 1, 0)])
    if name == "field":      # a + 5 b names a + b x, with x^2 = 2
        times = lambda u, v: (u[0] * v[0] + 2 * u[1] * v[1]) % 5 + 5 * ((u[0] * v[1] + u[1] * v[0]) % 5)
        el = [(i % 5, i // 5) for i in range(25)]
        return close([[(a + 1) % 5 + 5 * b for a, b in el], [a + 5 * (-b % 5) for a, b in el]] + [[times(u, v) for v in el] for u in el[1:]])
    both = lambda a, b: [5 * a[x] + b[y] for x in range(5) for y in range(5)]
    same, turn, twice, three = range(5), [1, 2, 3, 4, 0], [0, 2, 4, 1, 3], [1, 2, 0, 3, 4]
    if name == "grid":
        return close([both(turn, same), both(twice, same), [5 * y + x for x in range(5) for y in range(5)]])
    return close([both(turn, same), both(three, same), both(same, turn), both(same, twice)])


def family(line):
    d, name, *base = (Path(__file__).resolve().parent / "_coverings.txt").read_text().splitlines()[line].split()
    G = group(name)
    return np.unique(np.concatenate([(1 << G[:, [i for i in range(N) if int(b, 16) >> i & 1]]).sum(1) for b in base]))


members = lambda U: (U[:, None] >> np.arange(N) & 1).astype(bool)
places = lambda U, d: np.nonzero(members(U))[1].reshape(len(U), d)
mask = lambda js: sum(1 << int(j) for j in js)


def all_sets(n, k):
    out = np.zeros(1, np.int64)
    for step in range(k):      # add one more member above the highest one
        top = np.where(out > 0, np.log2(np.maximum(out, 1)).astype(int), -1)
        out = np.concatenate([out[top < j] | 1 << j for j in range(step, n - k + step + 1)])
    return out


def inside(U, d, f=F):
    """All sets of f inside each member, and the member that holds each."""
    pos = places(U, d)
    return np.concatenate([U ^ (1 << pos[:, list(c)]).sum(1) for c in combinations(range(d), d - f)]), np.tile(U, len(list(combinations(range(d), d - f))))


def missed(U, d, every, f=F):
    seen = np.zeros(1 << N, bool)
    seen[inside(U, d, f)[0]] = True
    return every[~seen[every]]


def full_rank(A, p):
    """Whether each matrix of a stack has full row rank modulo p."""
    A, ok, rows = A.astype(np.int64) % p, np.ones(len(A), bool), np.arange(len(A))
    for r in range(A.shape[1]):
        col = (A[:, r] != 0).argmax(1)
        piv = A[rows, r, col]
        ok &= piv != 0
        A[:, r + 1:] = (A[:, r + 1:] * np.maximum(piv, 1)[:, None, None] - A[rows, r + 1:, col][:, :, None] * A[:, r][:, None, :]) % p
    return ok


def supports(cols, p, most):
    """Least sets of dealers, of at most 'most', that hold the support of a nonzero sum of rows. cols: one column for each dealer."""
    E = np.array(cols).T      # small integers, so that the minors below are exact
    k = len(E)
    kinds = sorted({tuple(c) for c in E.T})
    if p == 2:
        words = [np.array([u >> i & 1 for i in range(k)]) @ E % 2 for u in range(1, 1 << k)]
    else:      # a least support vanishes on k - 1 independent columns
        words = []
        for c in combinations(kinds, k - 1):
            M = np.array(c, float).T
            a = [round(np.linalg.det(np.delete(M, i, 0))) * (-1) ** i for i in range(k)] if k > 1 else [1]
            if any(x % p for x in a):
                words.append(np.array(a) @ E % p)
    return {mask(np.nonzero(w)[0]) for w in words if np.count_nonzero(w) <= most}


turns = lambda sets: sorted({(s << r | s >> N - r) & (1 << N) - 1 for s in sets for r in range(N)})


def patch(left, d, good):
    """Good sets that cover what is left, greedily and in a fixed order."""
    todo, out, drop = np.zeros(1 << N, bool), [], list(combinations(range(d), d - F))
    todo[left] = True
    for C in map(int, left):
        if todo[C]:
            more = np.array([C | mask(x) for x in combinations([j for j in range(N) if not C >> j & 1], d - F)])
            order = np.argsort(-todo[inside(more, d)[0]].reshape(len(drop), -1).sum(0), kind="stable")
            U = next(U for at in range(0, len(more), 8) for part in [more[order[at:at + 8]]] for U in part[good(part)])
            out.append(U)
            todo[inside(np.array([U]), d)[0]] = False
    return np.array(out, np.int64)


def second(T, low, n=N, f=F):
    """The second family for the signers 0 .. T - 1: each set of f signers with low - f helpers that a fixed mix of its mask names, and a few sets with all helpers."""
    H, w, need = n - T, low - (n - T), 2 * f - low - 1      # a set of f with more than low - f helpers has at most 'need' signers
    outs = np.array([mask(o) for o in combinations(range(T, n), H - (low - f))])
    A = all_sets(T, f)
    mix = (A * 0x9E3779B1 >> 11 ^ A * 0x85EBCA77 >> 17) * 0xC2B2AE35 % (2 ** 31 - 1)
    left, extra = set(combinations(range(T), need)), []
    while left:
        pick = list(min(left))
        while len(pick) < w:
            pick.append(max((j for j in range(T) if j not in pick), key=lambda j: sum(c in left for c in combinations(sorted(pick + [j]), need))))
        left -= set(combinations(sorted(pick), need))
        extra.append(mask(range(T, n)) | mask(pick))
    V, seven = A | ((1 << n) - (1 << T)) ^ outs[mix % len(outs)], all_sets(T, f - 1)
    for h in range(T, n):      # f - 1 signers and one helper that the mix has missed take a set of their own
        got = np.zeros(1 << T, bool)
        for j in range(T):
            got[A[(V >> h & 1 == 1) & (A >> j & 1 == 1)] ^ 1 << j] = True
        extra += [int(c) | 1 << next(j for j in range(T) if not c >> j & 1) | mask(T + (h - T + i) % H for i in range(low - f)) for c in seven[~got[seven]]]
    return np.concatenate([V, np.array(extra, np.int64)])
