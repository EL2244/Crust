"""Forests of sets for moves of keys on seeds. A set is a mask of n bits, and it names the parties that lack its key."""
from itertools import combinations
from math import comb

import numpy as np

from _coverings import all_sets

mix = lambda x, r: ((x ^ x >> 15) * 0x2C1B3C6D + r * 0x297A2D39 ^ x >> 7) % 2147483647
bits = lambda U, n: (U[:, None] >> np.arange(n) & 1).astype(bool)
size = lambda U, n: bits(U, n).sum(1)


def above(U, n, k=1):
    """All sets with k more members: a row for each set of U, whose sets have one size."""
    free = 1 << np.nonzero(~bits(U, n))[1].reshape(len(U), -1)
    return U[:, None] | np.stack([free[:, list(c)].sum(1) for c in combinations(range(free.shape[1]), k)], 1)


def join(items, n, D, cap):
    """Sets of D members that each lie over two or more of the items, taken greedily in rounds. Gives the parent of each item, or 0."""
    s, who, sup = size(items, n), [], []
    for d in np.unique(s):
        at = np.nonzero(s == d)[0]
        if len(at) * comb(n - d, D - d) <= cap:
            a = above(items[at], n, D - d)
            who.append(np.repeat(at, a.shape[1])); sup.append(a.ravel())
    par = np.zeros(len(items), np.int64)
    if not who:
        return par
    who, sup = np.concatenate(who), np.concatenate(sup)
    names, at, count = np.unique(sup, return_inverse=True, return_counts=True)
    r = 0
    while True:
        keep = (count[at] >= 2) & (par[who] == 0)
        who, at = who[keep], at[keep]
        if not len(who):
            return par
        count = np.bincount(at, minlength=len(names))
        top, r = count.max(), r + 1
        if top < 2:
            return par
        now = count[at] == top
        w, a = who[now], at[now]
        score = mix(names[a], r)
        best = np.zeros(len(items), np.int64)
        np.maximum.at(best, w, score)
        vote = score == best[w]
        won = np.bincount(a[vote], minlength=len(names)) == top
        par[w[won[a] & vote]] = names[a[won[a] & vote]]


def nearest(U, W, n):
    """For each set of U a set of W with one more member, chosen so that the added members share the load."""
    sup = above(U, n)
    ok, who = np.isin(sup, W), np.log2(sup ^ U[:, None]).round().astype(int)
    par, load = np.zeros(len(U), np.int64), np.zeros(n, np.int64)
    order, step = np.argsort(ok.sum(1) * 2 ** 31 + mix(U, 1), kind="stable"), max(1, len(U) // 400)
    for i in range(0, len(U), step):
        part = order[i:i + step]
        pick = np.where(ok[part], load[who[part]], 2 ** 60).argmin(1)
        par[part] = np.where(ok[part].any(1), sup[part, pick], 0)
        load += np.bincount(who[part, pick], minlength=n)
    return par


def forest(levels, n, f, cap=4e7):
    """levels: families, where a set of one family takes a parent in the next if it has one. The rest is joined upward, as far as a set keeps f + 2 holders.
    Gives all sets, the parent of each (0 at a top set), and for each top set its holders in order."""
    sets, par, spare = [], [], []
    for U, W in zip(levels, levels[1:]):
        p = nearest(U, W, n)
        sets.append(U[p > 0]); par.append(p[p > 0]); spare.append(U[p == 0])
    loose = np.concatenate(spare + [levels[-1]])
    for D in range(int(size(loose, n).min()) + 1, n - f - 1):
        low = size(loose, n) < D
        p = join(loose[low], n, D, cap)
        sets.append(loose[low][p > 0]); par.append(p[p > 0])
        loose = np.union1d(np.concatenate([loose[low][p == 0], loose[~low]]), p[p > 0])
    sets, par = np.concatenate(sets + [loose]), np.concatenate(par + [0 * loose])
    order = np.argsort(sets)
    sets, par = sets[order], par[order]
    top = roots(sets, par)
    weight = np.bincount(top, weights=np.where(par > 0, size(par ^ sets, n), n - 2 - size(sets, n)), minlength=len(sets))
    sent, holders = np.zeros(n), {}
    for t in sorted(np.nonzero(par == 0)[0], key=lambda t: -weight[t]):
        h = sorted((j for j in range(n) if not int(sets[t]) >> j & 1), key=lambda j: (sent[j], mix(int(sets[t]) + j, 3)))
        sent[h[:2]] += weight[t] / 2
        holders[int(sets[t])] = h
    return sets, par, holders


def roots(sets, par):
    up = np.where(par > 0, np.searchsorted(sets, par), np.arange(len(sets)))
    while (up != up[up]).any():
        up = up[up]
    return up


def tested(leaves, sets, par, holders, n, f):
    """Each wanted set stands once, each parent stands and is larger, and each top set lists its holders, f + 2 or more."""
    low = par > 0
    return bool(np.isin(leaves, sets).all() and len(np.unique(sets)) == len(sets) and np.isin(par[low], sets).all() and (par[low] & sets[low] == sets[low]).all() and (par[low] != sets[low]).all()
                and set(holders) == set(map(int, sets[~low])) and all(len(h) >= f + 2 and sum(1 << j for j in h) == (1 << n) - 1 - t for t, h in holders.items()))


def loads(sets, par, holders, n, out=()):
    """Keys that each party sends and receives if the parties in 'out' are absent, and the number of these keys that differ from those of a run with all parties."""
    top, gone = roots(sets, par), sum(1 << j for j in out)
    pair, new = np.zeros((len(sets), 2), int), np.zeros(len(sets), bool)
    to = par ^ sets
    for t in np.nonzero(par == 0)[0]:
        h = holders[int(sets[t])]
        pair[t] = [j for j in h if j not in out][:2]
        new[t] = list(pair[t]) != h[:2]
        to[t] = sum(1 << j for j in h) - sum(1 << int(j) for j in pair[t])
    X = bits(to & ~gone, n)
    k = X.sum(1)
    sent = sum(np.bincount(pair[top, s], weights=k, minlength=n) for s in (0, 1)) / 2
    return sent, X.sum(0), int(k[new[top]].sum())


def drops(sets, par, holders, n, order):
    """Keys that go again when the parties in 'order' drop out one after the other: their number, and all keys that each party sends."""
    tops = np.nonzero(par == 0)[0]
    at = np.searchsorted(tops, roots(sets, par))
    X = bits(np.where(par > 0, par ^ sets, 0), n)
    below = np.stack([np.bincount(at, weights=X[:, j], minlength=len(tops)) for j in range(n)], 1) + ~bits(sets[tops], n)
    lists = [holders[int(t)] for t in sets[tops]]
    out, last, again, sent = set(), None, 0, np.zeros(n)
    for p in [None, *order]:
        out |= {p}
        pair = np.array([[j for j in h if j not in out][:2] for h in lists])
        new = np.ones(len(tops), bool) if last is None else (pair != last).any(1)
        k = (below[:, [j for j in range(n) if j not in out]].sum(1) - 2) * new
        sent += sum(np.bincount(pair[:, s], weights=k, minlength=n) for s in (0, 1)) / 2
        again += k.sum() * (last is not None) * n / (n + 1 - len(out))      # against the places that are left
        last = pair
    return again, sent
