"""The least largest variance of a part in sharings on three blocks (proofs/glaze-block-keys.md, under Table 1).

Run: python3 block_keys_three.py   (about two minutes)
A part reads the signers of its own block and the counts in the others, or also the signers of the next block in a cycle. The program is that of Theorem 1
with free shares between the blocks. An upper value comes from a feasible Gram matrix and feasible shares. For a lower value, fix weights on parts and types
and a Gram matrix G, take the shares y that minimise the weighted sum Q of the forms, and put z = y / G. Any feasible pair has y' / G' y' >= 2 s z y' - s^2 z G' z,
the weighted sum of z y' is Q for all shares, and that of z G' z is at most an eigenvalue rho, so Q^2 / rho is a lower value.
Checks: two blocks return the values of block_keys_bound.py, small cases agree with a solve on whole matrices that uses no symmetry, and that solve returns
the optimum over all sharings. Control: the comparison fails when the two classes are swapped.
"""
from itertools import combinations, product
from math import comb

import numpy as np

from _block_keys import optimum as two_blocks


def solve(tasks, classes, size, orbit, present, tol, turns=400):
    """A task lists the type of each free share and, for each representation, the class, a first value and the moves of each vector."""
    mu, lam, low, high = np.ones(classes) / classes, np.ones(len(orbit)) / len(orbit), 0, np.inf
    now = [[y0 for _, _, y0, _ in rows] for _, rows in tasks]
    for turn in range(turns):
        d = np.sqrt(size[:, None] * lam / orbit)
        scale, p, dual = d[:, :, None] * d[:, None, :], np.zeros((len(size), len(orbit), len(orbit))), np.zeros((len(size), len(orbit), len(orbit)))
        for (_, rows), ys in zip(tasks, now):
            for (key, cls, _, _), y in zip(rows, ys):
                p[key] += (y * mu[cls, None]).T @ y
        w, v = np.linalg.eigh(scale * p)
        root = np.sqrt(np.clip(w, 0, None) + max(1e-9, 1e-6 * 0.95 ** turn) * w.max())
        inverse = scale * ((v / root[:, None, :]) @ v.transpose(0, 2, 1))
        diagonal, each = ((v ** 2 * root[:, None, :]).sum(2) * present).sum(0) / lam, np.zeros(classes)
        for (where, rows), ys in zip(tasks, now):
            h = sum(inverse[key][np.ix_(where, where)] * ((move * mu[cls, None]).T @ move) for key, cls, _, move in rows)
            g = sum(((y0 @ inverse[key])[:, where] * move * mu[cls, None]).sum(0) for key, cls, y0, move in rows)
            s = np.sqrt(np.diag(h))
            f, slope = -np.linalg.solve(h / np.outer(s, s), g / s) / s, 0
            for x, (key, cls, y0, move) in enumerate(rows):
                y = y0 + (move * f) @ np.eye(len(orbit))[where]
                z = y @ inverse[key]
                each += np.bincount(cls, (y * z).sum(1), classes)
                dual[key] += (z * mu[cls, None]).T @ z
                slope = slope + (z[:, where] * move * mu[cls, None]).sum(0)
                ys[x] = ys[x] + 1.8 * (y - ys[x])
            assert not len(where) or np.abs(slope / s).max() < 1e-9  # the shares are the least ones
        low, high = max(low, (mu @ each) ** 2 / np.linalg.eigvalsh(dual / scale).max()), min(high, each.max() * diagonal.max())
        if high < low * (1 + tol):
            break
        mu, lam = (np.maximum(x * (y / y.max()) ** 0.7, 1e-6 * x.max()) for x, y in ((mu, each), (lam, diagonal)))
        mu, lam = mu / mu.sum(), lam / lam.sum()
    return low, high


def solutions(a):
    """One solution of a x = 1, and a basis of the differences."""
    one = np.linalg.lstsq(a, np.ones(len(a)), rcond=None)[0]
    assert np.abs(a @ one - 1).max() < 1e-9
    _, s, vt = np.linalg.svd(a)
    return one, vt[int((s > 1e-9).sum()):].T


def basis(n, k, marked):
    """For a set S of k in a block of n: out[j, m, u] holds the parts, in the representation (n - m, m), of the function on j-subsets J that is 1 where
    |S - J| = u. With a marked member i of S it is 1 / u where also i is not in J. The raising operator carries the basis from size to size."""
    space = lambda j: [(a, b, j - a - b) for a in range(k - marked + 1) for b in range(1 + marked) if 0 <= j - a - b <= n - k]
    count = lambda t: comb(k - marked, t[0]) * comb(n - k, t[2])

    def raising(j):
        low, high = space(j), space(j + 1)
        out = np.zeros((len(high), len(low)))
        for r, (a, b, c) in enumerate(high):
            for t, times in (((a - 1, b, c), a), ((a, b - 1, c), b), ((a, b, c - 1), c)):
                if times:
                    out[r, low.index(t)] += times * np.sqrt(count((a, b, c)) / count(t))
        return out

    up, out = [raising(j) for j in range(n)], np.zeros((n + 1, n // 2 + 1, n + 1, 1 + marked))
    for m in range(n // 2 + 1):
        now = np.eye(1)
        if m:
            _, s, vt = np.linalg.svd(up[m - 1].T)
            now = vt[int((s > 1e-9 * max(1, s.max())).sum()):].T
        for j in range(m, n - m + 1):
            if j > m:
                now = up[j - 1] @ now
                now = now / np.sqrt((now ** 2).sum(0))
            for row, t in zip(now, space(j)):
                if not t[1]:
                    out[j, m, k - t[0], :len(row)] = row * np.sqrt(count(t)) / (k - t[0] if marked else 1)
    return out


def optimum(n, t, cycle, tol):
    """For a level and a type, the parts of block b sum to a share X_b(u_b, u_next) of the key, where u counts the signers outside the coalition.
    The shares vanish at u_b = 0 and sum to 1. With no cycle a share does not read u_next."""
    grid = lambda s: [x for x in product(*(range(a + 1) for a in n)) if sum(x) == s]
    types, keys, tasks, classes, seen = grid(t - 1), {}, [], 0, {}
    for k in grid(t):
        each = []
        for j in types:
            ranges = tuple(range(max(0, k[b] - j[b]), min(k[b], n[b] - j[b]) + 1) for b in range(3))
            if ranges not in seen:
                named = [{(b, u[b], u[(b + 1) % 3] * cycle) for b in range(3) if u[b]} for u in product(*ranges)]
                names = sorted(set().union(*named))
                seen[ranges] = (names, *solutions(np.array([[x in row for x in names] for row in named], float)))
            each.append(seen[ranges])
        where, rows = np.repeat(np.arange(len(types)), [x[2].shape[1] for x in each]), []
        for b in (b for b in range(3) if k[b]):
            c, d = (b + 1) % 3, (b + 2) % 3
            own, after = basis(n[b], k[b], 1), basis(n[c], k[c], 0)
            for m, l in product(range(n[b] // 2 + 1), range(n[c] // 2 + 1 if cycle else 1)):
                a = [np.array([(x == b) * own[j[b], m, u * (x == b)] * (after[j[c], l, v * (x == b), 0] if cycle else np.sqrt(comb(n[c], j[c])))
                               for x, u, v in names]).T * np.sqrt(comb(n[d], j[d])) for j, (names, _, _) in zip(types, each)]
                y0, move = np.array([x @ e[1] for x, e in zip(a, each)]).T, np.hstack([x @ e[2] for x, e in zip(a, each)])
                if np.abs(np.hstack([y0, move])).max() > 1e-12:
                    key = tuple(m if x == b else l if x == c else 0 for x in range(3))
                    rows.append((keys.setdefault(key, len(keys)), np.full(2, classes), y0, move))
            classes += 1
        tasks.append((where, rows))
    size = np.array([np.prod([comb(n[b], m) - (comb(n[b], m - 1) if m else 0) for b, m in enumerate(key)]) for key in keys], float)
    orbit = np.array([np.prod([float(comb(n[b], j[b])) for b in range(3)]) for j in types])
    present = np.array([[all(key[b] <= min(j[b], n[b] - j[b]) for b in range(3)) for j in types] for key in keys])
    return solve(tasks, classes, size, orbit, present, tol)


def views(n, t, reads):
    """The parts of each signer set. A part is named by its party, the signers in the first blocks from its own on, and all counts."""
    block = [b for b in range(3) for _ in range(n[b])]
    return [[(i, tuple(x for x in s if (block[x] - block[i]) % 3 < reads), tuple(sum(block[x] == b for x in s) for b in range(3))) for i in s]
            for s in combinations(range(sum(n)), t)]


def whole(n, t, reads, tol):
    """The same program with one row for each coalition and one vector for each part."""
    sets = views(n, t, reads)
    parts, coalitions = sorted({x for s in sets for x in s}), list(combinations(range(sum(n)), t - 1))
    y0, move, where = np.zeros((len(parts), len(coalitions))), [], []
    for x, j in enumerate(coalitions):
        free = [p for p, part in enumerate(parts) if part[0] not in j]
        y0[free, x], null = solutions(np.array([[parts[p] in s for p in free] for s in sets], float))
        move.append(np.zeros((len(parts), null.shape[1])))
        move[-1][free] = null
        where += [x] * null.shape[1]
    task = (np.array(where, int), [(0, np.arange(len(parts)), y0, np.hstack(move))])
    return solve([task], len(parts), np.ones(1), np.ones(len(coalitions)), np.ones((1, len(coalitions))), tol, 2000)


def parts(n, t, cycle):
    """The parts of a party in each block."""
    levels = [k for k in product(*(range(a + 1) for a in n)) if sum(k) == t]
    return [sum(comb(n[b] - 1, k[b] - 1) * (comb(n[(b + 1) % 3], k[(b + 1) % 3]) if cycle else 1) for k in levels if k[b]) for b in range(3)]


meet = lambda a, b: a[0] <= b[1] and b[0] <= a[1]
ok = True
for n, t in (((5, 5, 0), 7), ((12, 13, 0), 17)):
    known = two_blocks(n[:2], t)
    same = meet(optimum(n, t, 0, 2e-3), known)
    ok = ok and same
    print("check, two blocks of %d and %d at %d of %d return %.2f: %s" % (*n[:2], t, sum(n), known[0], same))
for n, t in (((1, 2, 2), 3), ((2, 2, 3), 4), ((2, 2, 3), 5)):
    counts, cycle, free = (whole(n, t, reads, 2e-3) for reads in (1, 2, 3))
    ours = [optimum(n, t, c, 2e-3) for c in (0, 1)]
    same = meet(counts, ours[0]) and meet(cycle, ours[1]) and meet(free, two_blocks((0, sum(n)), t))
    same = same and all(max(sum(x[0] == i for x in {x for s in views(n, t, 1 + c) for x in s}) for i in range(sum(n))) == max(parts(n, t, c)) for c in (0, 1))
    swapped = meet(counts, ours[1]) or meet(cycle, ours[0])
    ok = ok and same and not swapped
    print("check, %d of %d on blocks of %d, %d, %d, whole matrices: counts %.2f, cycle %.2f, all signers %.2f; values and parts agree: %s; control, classes swapped: %s"
          % (t, sum(n), *n, counts[1], cycle[1], free[1], same, swapped))
print("T of N; blocks; a part reads | the least value lies between, and lower and upper values are within 0.3% | parts in each block")
for n, t, cycle, claim in (((3, 3, 4), 7, 1, (2.52, 2.54)), ((6, 6, 7), 13, 1, (4.12, 4.15)), ((8, 8, 9), 17, 0, (5.40, 5.43)), ((8, 8, 9), 17, 1, (5.05, 5.07))):
    low, high = optimum(n, t, cycle, 3e-3)
    holds = claim[0] <= low <= high <= claim[1] and high < 1.003 * low
    ok = ok and holds
    print("%d of %d; %d, %d, %d; %s | %.2f and %.2f: %s | %s" % (t, sum(n), *n, "the next block too" if cycle else "counts", *claim, holds,
                                                              ", ".join(f"{x:,}" for x in parts(n, t, cycle))))
print("all checks and controls hold" if ok else "FAILED")
