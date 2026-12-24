"""Coverings as unions of orbits, for up to 34 holders: groups, the search and the test on all sets (coverings_larger.py).

A set of holders is a mask of 64 bits. A covering is a family of sets of d holders such that each set of f holders lies inside a member.
The search lists the orbits of a group on sets of f (rows) and on sets of d (columns). A column costs the size of its orbit and covers the rows inside its least set.
It takes columns greedily, and then runs a local search with weights on rows: drop the column that loses least for its cost, add the best one over a row
that is left open, and raise the weights of open rows. It keeps the cheapest cover that it meets. This is the search with row weights of Gao, Yao, Weise and Li
(European Journal of Operational Research 246(3), 2015, doi 10.1016/j.ejor.2015.05.038), with costs added.
"""
from itertools import product
from math import comb

import numba
import numpy as np

U1 = np.uint64(1)


def close(gens):
    n = len(gens[0])
    seen, todo = {tuple(range(n))}, [tuple(range(n))]
    while todo:
        x = todo.pop()
        for g in gens:
            y = tuple(g[i] for i in x)
            if y not in seen:
                seen.add(y); todo.append(y)
    return np.array(sorted(seen), np.uint8)


def field(p, top):
    """Products in GF(p^k) with x^k = top[0] + top[1] x + ..., on lists of k digits."""
    def times(a, b):
        w = [sum(a[i] * b[n - i] for i in range(len(a)) if 0 <= n - i < len(b)) for n in range(2 * len(a) - 1)]
        while len(w) > len(a):
            high = w.pop()
            for i, t in enumerate(top):
                w[len(w) - len(a) + i] += high * t
        return tuple(x % p for x in w)
    return times


def line(p, top, el, g):
    """x + 1, g x, -1/x and x^p on the elements el, in their order, and a point at infinity."""
    times, at, q = field(p, top), {e: i for i, e in enumerate(el)}, len(el)
    one, zero = (1,) + (0,) * (len(top) - 1), (0,) * len(top)
    power = lambda e, n: times(e, power(e, n - 1)) if n else one
    return ([at[((e[0] + 1) % p,) + e[1:]] for e in el] + [q], [at[times(g, e)] for e in el] + [q],
            [at[tuple(-x % p for x in power(e, q - 2))] if e != zero else q for e in el] + [at[zero]], [at[power(e, p)] for e in el] + [q])


def group(name):
    bits = lambda k: [tuple(i >> j & 1 for j in range(k)) for i in range(1 << k)]
    if name == "line27":      # PSL(2, 27) on the projective line, order 9,828
        return close(line(3, (-1, 1, 0), list(product(range(3), repeat=3)), (0, 0, 1))[:3])
    if name == "line31":      # PSL(2, 31), order 14,880
        return close(line(31, (0,), [(i,) for i in range(31)], (9,))[:3])
    if name == "field32":     # the semilinear maps of GF(32), order 4,960
        a, b, _, c = line(2, (1, 0, 1, 0, 0), bits(5), (0, 1, 0, 0, 0))
        return close([a[:32], b[:32], c[:32]])
    a, b, c, s = line(2, (1, 1, 0, 0), bits(4), (0, 1, 0, 0))      # lines16: PSL(2, 16) on two projective lines, and the map that squares and swaps the lines, order 16,320
    return close([g + [17 + i for i in g] for g in (a, b, c)] + [[17 + i for i in s] + s])


@numba.njit(cache=True)
def ranks(N, k, C):
    """Tables for the place of a set of k in the rising order of masks, by its low 17 bits and the others."""
    low, high = np.zeros(1 << 17, np.uint32), np.zeros(1 << N - 17, np.uint32)
    for table, first, n in ((low, 0, 17), (high, 17, N - 17)):
        for m in range(1 << n):
            c = r = 0
            if first:
                c = k
                for j in range(n):
                    c -= m >> j & 1
            for j in range(n):
                if m >> j & 1:
                    c += 1
                    r += C[first + j, c] if 0 < c <= k else 0
            table[m] = r
    return low, high


def tables(N, k):
    C = np.array([[comb(n, r) for r in range(k + 1)] for n in range(N + 1)], np.int64)
    return (C, *ranks(N, k, C))


@numba.njit(cache=True)
def rank(x, low, high):
    return np.int64(low[x & np.uint64(0x1FFFF)]) + np.int64(high[x >> np.uint64(17)])


@numba.njit(cache=True)
def images(G, x, out):
    """The image of the set x under each element of the group, whose array is indexed by point and element."""
    out[:] = 0
    for j in range(len(G)):
        if x >> np.uint64(j) & U1:
            row = G[j]
            for g in range(len(out)):
                out[g] |= U1 << np.uint64(row[g])


@numba.njit(cache=True)
def orbits(G, k, C, low, high, name):
    """The least set and the size of each orbit on sets of k. If 'name' has a place for each set, it gets the number of the orbit."""
    total, out = C[len(G), k], np.zeros(G.shape[1], np.uint64)
    seen, least, size = np.zeros(total // 64 + 1, np.uint64), [np.uint64(0)] * 0, [0] * 0
    for word in range(len(seen)):
        while seen[word] != ~np.uint64(0):
            r = 64 * word
            while seen[word] >> np.uint64(r & 63) & U1:
                r += 1
            if r >= total:
                break
            x, n = np.uint64(0), len(G)
            for c in range(k, 0, -1):
                n -= 1
                while C[n, c] > r:
                    n -= 1
                r -= C[n, c]
                x |= U1 << np.uint64(n)
            images(G, x, out)
            fixed = 0
            for y in out:
                t = rank(y, low, high)
                seen[t >> 6] |= U1 << np.uint64(t & 63)
                fixed += y == x
                if len(name):
                    name[t] = len(least)
            least.append(x)
            size.append(len(out) // fixed)
    return np.array(least), np.array(size)


def drops(d, f):
    """All ways to leave out d - f of d members, in the rising order of masks."""
    return np.array([[j for j in range(d) if m >> j & 1] for m in range(1 << d) if m.bit_count() == d - f])


@numba.njit(cache=True)
def inside(x, N, drop, out):
    bit, c = np.zeros(N, np.uint64), 0
    for j in range(N):
        if x >> np.uint64(j) & U1:
            bit[c] = U1 << np.uint64(j)
            c += 1
    for i in range(len(drop)):
        y = x
        for j in drop[i]:
            y ^= bit[j]
        out[i] = y


@numba.njit(cache=True)
def matrix(least, N, drop, low, high, name, rows):
    """The rows of each column and the columns of each row."""
    start, el, last, sub, at = np.zeros(len(least) + 1, np.int64), np.zeros(len(least) * len(drop), np.uint16), np.full(rows, -1, np.int64), np.zeros(len(drop), np.uint64), 0
    first = np.zeros(rows + 1, np.int64)
    for k in range(len(least)):
        inside(least[k], N, drop, sub)
        for y in sub:
            r = name[rank(y, low, high)]
            if last[r] != k:
                last[r], el[at] = k, r
                first[r + 1] += 1
                at += 1
        start[k + 1] = at
    first = np.cumsum(first)
    over, fill = np.zeros(at, np.int32), first[:-1].copy()
    for k in range(len(least)):
        for r in el[start[k]:start[k + 1]]:
            over[fill[r]] = k
            fill[r] += 1
    return start, el, first, over


@numba.njit(cache=True)
def draw(state):
    s = state[0]
    s ^= s << np.uint64(13)
    s ^= s >> np.uint64(7)
    s ^= s << np.uint64(17)
    state[0] = s
    return s


@numba.njit(cache=True)
def flip(k, M, S, n):
    """Takes column k, or drops it. score: the weight that a column would cover, or less the weight that it alone covers. n: open rows, columns taken."""
    start, el, first, over = M
    score, weight, count, total, open_, place, taken, spot, free = S
    add = spot[k] < 0
    score[k] = -score[k]
    if add:
        spot[k], taken[n[1]] = n[1], k
        n[1] += 1
    else:
        n[1] -= 1
        taken[spot[k]], spot[taken[n[1]]] = taken[n[1]], spot[k]
        spot[k], free[k] = -1, 0
    for r in el[start[k]:start[k + 1]]:
        sign = 1 if add else -1
        count[r] += sign
        total[r] += sign * k      # the sum of the columns over a row names the column if there is one
        if count[r] == add:
            if add:
                n[0] -= 1
                open_[place[r]], place[open_[n[0]]] = open_[n[0]], place[r]
            else:
                place[r], open_[n[0]] = n[0], r
                n[0] += 1
            for j in over[first[r]:first[r + 1]]:
                if j != k:
                    score[j] -= sign * weight[r]
                    free[j] = 1
        elif count[r] == 1 + add:
            score[total[r] - add * k] += sign * weight[r]


@numba.njit(cache=True)
def cover(M, cost, order, sub, seed, steps):
    start, el, first, over = M
    K, R = len(cost), len(first) - 1
    score, weight, open_, taken, spot, free = start[1:] - start[:-1], np.ones(R, np.int64), np.arange(R), np.zeros(K, np.int64), np.full(K, -1), np.ones(K, np.int64)
    S, n = (score, weight, np.zeros(R, np.int64), np.zeros(R, np.int64), open_, np.arange(R), taken, spot, free), np.array([R, 0])
    state, when, spent, best, kept = np.array([np.uint64(seed) * np.uint64(0x9E3779B97F4A7C15) + U1]), np.zeros(K, np.int64), 0, 1 << 60, taken[:0].copy()
    while n[0]:      # greedy: passes with a falling bar on open rows for the cost
        shift = np.int64(draw(state) % np.uint64(K))
        for i in range(K):
            k = (i + shift) % K
            if n[0] and spot[k] < 0 and score[k] > 0 and score[k] / cost[k] >= sub / order - 1e-12:
                flip(k, M, S, n); spent += cost[k]
        sub = max(sub - 1, 1)
    for step in range(1, steps + 2):
        while not n[0]:
            for i in range(n[1] - 1, -1, -1):
                k = taken[i]
                if score[k] == 0:
                    flip(k, M, S, n); spent -= cost[k]
            if spent < best:
                best, kept = spent, taken[:n[1]].copy()
            b = taken[0]
            for k in taken[:n[1]]:
                if score[k] / cost[k] > score[b] / cost[b]:
                    b = k
            flip(b, M, S, n); spent -= cost[b]; when[b] = step
        if step > steps:
            break
        b = -1
        for i in range(min(n[1], 100)):
            k = taken[i] if n[1] < 100 else taken[np.int64(draw(state) % np.uint64(n[1]))]
            if (when[k] == 0 or when[k] + 3 <= step) and (b < 0 or score[k] / cost[k] > score[b] / cost[b] or score[k] / cost[k] == score[b] / cost[b] and when[k] < when[b]):
                b = k
        if b >= 0:
            flip(b, M, S, n); spent -= cost[b]; when[b] = step
        if n[0] and spent < best - 1:
            r, b = open_[np.int64(draw(state) % np.uint64(n[0]))], -1
            for k in over[first[r]:first[r + 1]]:
                if free[k] and spent + cost[k] < best and (b < 0 or score[k] / cost[k] > score[b] / cost[b] or score[k] / cost[k] == score[b] / cost[b] and when[k] < when[b]):
                    b = k
            if b >= 0:
                flip(b, M, S, n); spent += cost[b]; when[b] = step
        for r in open_[:n[0]]:
            weight[r] += 1
            for j in over[first[r]:first[r + 1]]:
                score[j] += 1
    return kept


def search(name, f, d, seed, steps):
    """Base sets of a covering."""
    G = np.ascontiguousarray(group(name).T)
    N = len(G)
    C, low, high = tables(N, f)
    names = np.zeros(comb(N, f), np.uint16)
    rows = len(orbits(G, f, C, low, high, names)[0])
    assert rows < 1 << 16
    least, cost = orbits(G, d, *tables(N, d), names[:0])
    M = matrix(least, N, drops(d, f), low, high, names, rows)
    del names
    return sorted(map(int, least[cover(M, cost, G.shape[1], comb(d, f), seed, steps)]))


def family(name, base):
    """The orbits of the base sets, one array for each."""
    G = np.ascontiguousarray(group(name).T)
    out = np.zeros(G.shape[1], np.uint64)
    return [images(G, np.uint64(x), out) or np.unique(out) for x in base]


@numba.njit(cache=True)
def mark(U, N, drop, low, high, seen):
    """Marks all sets of f inside the members, and gives the number of new marks."""
    sub, n = np.zeros(len(drop), np.uint64), 0
    for x in U:
        inside(x, N, drop, sub)
        for y in sub:
            t = rank(y, low, high)
            n += not seen[t >> 3] >> (t & 7) & 1
            seen[t >> 3] |= 1 << (t & 7)
    return n


def missed(parts, N, f, d):
    """The number of sets of f in no member, without the first part and with it. The test reads the members one by one, and no group."""
    seen, (_, low, high) = np.zeros(comb(N, f) // 8 + 1, np.uint8), tables(N, f)
    less = comb(N, f) - mark(np.concatenate(parts[1:]), N, drops(d, f), low, high, seen)
    return less, less - mark(parts[0], N, drops(d, f), low, high, seen)
