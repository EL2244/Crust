#!/usr/bin/env python3
"""Lower bounds on the bytes of a Merkle opening (proofs/merkle-openings.md).

Run: python3 merkle-openings.py   (about ten minutes of one core, shared by four workers)

A level has 2^lk message rows, 2^(lk + r) leaves and a binary tree with 32-byte digests. The queries of a level lie in any
fixed set of s leaves with chance at most 2^-B. The theorem's value depends on a choice of K, C and mu at each level. For each
shape of levels the script makes one choice and bounds this value from below, and opening_bound takes the least bound.

Recursion. Let T_i be the theorem's minimum over the levels from i on, and S_i the sum of their slacks sigma = mu (C - beta).
Then T_i = min(P_i - sigma_i - S_(i+1), v_i + T_(i+1)). For a message of 2^a symbols, rest[a] bounds T from below and slack[a]
bounds S from above over all shapes, and whole = P_i - slack - rest, so level_bound returns min(v_i, whole - sigma_i) and sigma_i.
Box. The least value over Q runs on counts of touched nodes in a box. A set outside it costs over 'reach', and mu stays so small
that reach - sigma is at least 'upper', which caps the value. Lift. K may keep whole subtrees below some height. Then only
nodes from this height up are charged, and each costs at least one path down to a leaf.
"""
import functools
import itertools
import math
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import linprog

BOX = 2048    # the most touched nodes at one height that the search counts one by one
HEIGHTS = 48
INF = math.inf


@njit(cache=False)
def digest(w, h):
    """Bytes that stand for a subtree of height h: its digest, or its leaves if they are shorter."""
    return min(32.0, w * 2.0**h / 8)


def matched(lk, r, johnson):
    """The leaves that a false message can match, or that a proof at the Johnson bound must allow it."""
    rows, leaves = 2**lk, 2 ** (lk + r)
    return float(math.isqrt((rows - 1) * leaves - 1) if johnson and rows > 1 else rows - 1)


@njit(cache=False)
def touched(depth, h, t):
    """The mean count of nodes at height h above t distinct uniform leaves."""
    nodes, n, z = 2.0 ** (depth - h), 2.0**depth, 2.0**h
    if nodes <= 1:
        return 1.0
    if n - z < t:
        return nodes
    s = 0.0
    for i in range(t):
        s += math.log1p(-z / (n - i))
    return -nodes * math.expm1(s)


@njit(cache=False)
def mean_bytes(depth, t, w):
    v = touched(depth, 0, t) * w / 8
    for h in range(depth):
        v += digest(w, h) * (2 * touched(depth, h + 1, t) - touched(depth, h, t))
    return v


@njit(cache=False)
def uniform(depth, w, bits, s):
    """The mean bytes and the count of distinct uniform queries that meet the bound: one choice, so an upper bound."""
    n, b, t = 2.0**depth, 0.0, 0
    while b < bits:
        if t >= s:
            t += 1
            break
        b += math.log2((n - t) / (s - t))
        t += 1
    if t > n or t > 100000:
        return INF, t
    return mean_bytes(depth, t, w), t


@njit(cache=False)
def least(depth, mu, c, const, psi, top, low, high, queue):
    """The least value of bytes - mu * charge over all counts of touched nodes in the box."""
    for m in range(1, top[0] + 1):
        low[m] = c[0] * m - mu * psi[0, m]
    for h in range(1, depth + 1):
        most = top[h] if h < depth else 1
        a, b, nx = 0, 0, 1
        for m in range(1, most + 1):  # m nodes have from m to 2m touched children
            while nx <= min(2 * m, top[h - 1]):
                while b > a and low[queue[b - 1]] >= low[nx]:
                    b -= 1
                queue[b] = nx
                b += 1
                nx += 1
            while b > a and queue[a] < m:
                a += 1
            if b > a:
                high[m] = low[queue[a]] + (c[h] * m - mu * psi[h, m] if h < depth else const)
            else:
                high[m] = INF
        for m in range(1, most + 1):
            low[m] = high[m]
    return low[1]


@njit(cache=False)
def one_cap(depth, w, bits, s, fine, over, lift, whole, plant, box):
    """The value v at the cap C = bits + over, with its slack. A run that rebuilds the level costs 'whole' and is charged C."""
    base = w / 8 - digest(w, 0)
    for h in range(1, depth + 1):  # the least bytes of any set of queries
        base = (2 * base if base < 0 else base) + 2 * digest(w, h - 1) - (digest(w, h) if h < depth else 0.0)
    base = min(base, whole)
    if s < 1 or bits <= 0:
        return base, 0.0
    upper, cap = uniform(depth, w, bits, s)[0], bits + over
    reach = upper * (1 + (max(over, 0.0) + 2) / bits) + 64
    if upper == INF or cap <= 0 or (over < 0 and whole > reach):
        return base, 0.0
    # Bytes are const + sum of c[h] times the count of touched nodes at height h.
    c, top = np.zeros(HEIGHTS), np.zeros(HEIGHTS, np.int64)
    c[0], const = w / 8 - digest(w, 0), 2 * digest(w, depth - 1)
    for h in range(1, depth):
        c[h] = 2 * digest(w, h - 1) - digest(w, h)
    e, e_low, h_low = 0.0, 0.0, -1
    for h in range(depth):  # the box: counts that a set of at most 'reach' bytes can have
        e = (2 * e if e < 0 else e) + c[h]
        nodes, most = 2.0 ** (depth - h), 1
        for m in range(1, int(min(nodes, box)) + 1):
            v, k = e * m + const, m
            for g in range(h + 1, depth):
                k = (k + 1) // 2
                v += c[g] * k
            if v <= reach:
                most = m
            elif e >= 0:
                break
        top[h] = most
        if e < 0 or (most >= box and nodes > box):
            h_low = -1
        elif h_low < 0:
            h_low, e_low = h, e
    for _ in range(lift):
        if 0 <= h_low < depth - 1:
            h_low += 1
            e_low += c[h_low]
    if h_low < 0 or s < 2.0**h_low:
        return base, 0.0
    if h_low > 0:  # below this height the drawn set keeps whole subtrees
        for h in range(h_low, depth):
            c[h - h_low], top[h - h_low] = c[h], top[h]
        c[0], depth, s = e_low, depth - h_low, math.floor(s / 2.0**h_low)
    psi = np.zeros((depth, BOX + 1))
    low, high, queue = np.zeros(2 * BOX + 2), np.zeros(2 * BOX + 2), np.zeros(2 * BOX + 2, np.int64)
    rate = math.log2(2.0**depth / s)
    guess = max(1.0, bits / rate)
    mean_charge = -math.log2(2.0**-bits + 2.0**-cap) + (1.5 if plant == 2 else 0.0)
    best, slack = base, 0.0
    starts, tops, leaves = (2.5, 1.5, 4.0, 1.0, 6.0, 10.0, 20.0), (1.0, 0.5, 1.5, 2.2), (1.0, 1.3, 0.75)
    for ia in range(-1, 7 if fine else 1):  # each choice of the counts K gives a bound, so the largest holds
        for it in range(4 if fine and ia >= 0 else 1):
            for il in range(3 if fine and ia >= 0 else 1):
                first = 0 if ia < 0 else int(math.floor(depth - math.log2(starts[ia] * guess)))
                first = min(max(first, 0), depth - 1)
                total, kept = c[0] * leaves[il], 2.0 ** (depth - first - 1)
                for h in range(1, first + 1):
                    total += c[h] + (32 * tops[it] if h == first else 0.0)
                psi[first + 1:, :] = 0.0
                for h in range(first, -1, -1):
                    pool = 2 * kept
                    if h > 0:
                        kept = math.floor(pool * 2.0 ** (-rate * (c[h] + (32 * tops[it] if h == first else 0.0)) / total))
                    else:
                        kept = min(s, pool)
                    kept = max(kept, 1.0)
                    for m in range(1, top[h] + 1):
                        i = 0 if plant == 1 else m - 1
                        psi[h, m] = cap if i >= kept else min(cap, psi[h, m - 1] + math.log2((pool - i) / (kept - i)))
                # Sets outside the box cost over 'reach', so this range of mu covers them up to 'upper'.
                lo, hi = 0.0, (reach - upper) / (cap - mean_charge) if cap > mean_charge else INF
                if over < 0:
                    hi = min(hi, 4 * upper / cap)
                gold = 0.6180339887
                x1, x2 = hi - gold * (hi - lo), lo + gold * (hi - lo)
                f1 = min(least(depth, x1, c, const, psi, top, low, high, queue), whole - x1 * cap) + x1 * mean_charge
                f2 = min(least(depth, x2, c, const, psi, top, low, high, queue), whole - x2 * cap) + x2 * mean_charge
                for _ in range(22 if fine else 12):
                    if f1 < f2:
                        lo, x1, f1 = x1, x2, f2
                        x2 = lo + gold * (hi - lo)
                        f2 = min(least(depth, x2, c, const, psi, top, low, high, queue), whole - x2 * cap) + x2 * mean_charge
                    else:
                        hi, x2, f2 = x2, x1, f1
                        x1 = hi - gold * (hi - lo)
                        f1 = min(least(depth, x1, c, const, psi, top, low, high, queue), whole - x1 * cap) + x1 * mean_charge
                f, mu = (f1, x1) if f1 > f2 else (f2, x2)
                if min(f, upper) > best:
                    best, slack = min(f, upper), max(mu * (cap - mean_charge), 0.0) * min(f, upper) / f
    return best, slack


def level_bound(depth, w, bits, s, fine, whole, plant=0, box=BOX):
    """Pairs (value, slack), the largest value first."""
    found = [one_cap(depth, w, bits, s, fine, 8.0, 0, whole, plant, box)]
    if fine:
        for lift in range(3):
            for over in (8.0, 8 / 3, -2.0, -8.0) if lift else (3.0, 1.0, -2.0, -8.0):
                found.append(one_cap(depth, w, bits, s, True, over, lift, whole, plant, box))
    return sorted(found, reverse=True)


def least_slack(found, need):
    """The value is concave in mu and not negative at mu = 0, so a smaller mu in proportion still gives 'need'."""
    return min(slack * max(need, 0.0) / value if value > 0 else 0.0 for value, slack in found if value >= need - 1e-9)


def best_rate(lk, w, symbol, bits, johnson, codeword, whole, deepest):
    """The least value over the rates that the cap on codewords admits, and the pairs of each rate. A leaf saves one symbol."""
    rates = [r for r in range(1, deepest + 1 - lk) if w / 8 * 2 ** (lk + r) <= codeword]
    rough = sorted((level_bound(lk + r, w - symbol, bits, matched(lk, r, johnson), False, whole), r) for r in rates)
    best, pairs = (INF, 0), []
    for found, r in rough:
        if found[0][0] < best[0]:
            found = sorted(found + level_bound(lk + r, w - symbol, bits, matched(lk, r, johnson), True, whole), reverse=True)
            best = min(best, (found[0][0], r))
        pairs.append(found)
    return best, pairs


def opening_bound(target, johnson, sizes, grinding=28, codeword=64e9, word=64, symbol=None, deepest=44):
    """For each count of words, the least bytes and the shape (fold, rate) that gives them. The theorem has symbol = B."""
    bits = float(target - grinding)
    symbol = symbol or bits
    top = int(math.log2(max(sizes)))
    rest, slack = [], []  # for a message of 2^a symbols: the least value over the shapes below it, and their largest slack
    for a in range(top):
        sent = (2**a - 1) * symbol / 8
        best, kept = (sent, f"send 2^{a}"), []
        for k in range(1, a + 1):
            w, whole = symbol * 2**k, sent - rest[a - k][0] - slack[a - k]
            assert whole >= 0
            leaf = min((w - symbol) / 8, whole)  # the value at mu = 0 is at least this
            if rest[a - k][0] + leaf >= best[0]:
                kept.append((k, [[(leaf, 0.0)]]))
                continue
            (v, r), pairs = best_rate(a - k, w, symbol, bits, johnson, codeword, whole, deepest)
            kept.append((k, pairs))
            if v + rest[a - k][0] < best[0]:
                best = (v + rest[a - k][0], f"({k}, {r}) {rest[a - k][1]}")
        rest.append(best)
        slack.append(max([0.0] + [slack[a - k] + least_slack(found, best[0] - rest[a - k][0]) for k, pairs in kept for found in pairs]))
    out = []
    for words in sizes:
        top = int(math.log2(words))
        assert word * words / 2**top < symbol  # more rows would make a leaf shorter than a symbol
        best = (INF, "")
        for a in range(top - 1, -1, -1):
            w, whole = word * words / 2**a, (word * words - symbol) / 8 - rest[a][0] - slack[a]
            if rest[a][0] + min((w - symbol) / 8, whole) < best[0]:
                (v, r), _ = best_rate(a, w, symbol, bits, johnson, codeword, whole, deepest)
                best = min(best, (v + rest[a][0], f"2^{a} rows of {w / word:.1f} words, rate 2^-{r}; {rest[a][1]}"))
        out.append(best)
    return out, rest, slack


def sent_bytes(depth, leaves, w):
    nodes, total = set(leaves), len(set(leaves)) * w / 8
    for h in range(depth):
        parents = {x >> 1 for x in nodes}
        total += digest(w, h) * (2 * len(parents) - len(nodes))
        nodes = parents
    return total


@functools.lru_cache(None)
def orbits(depth, k):
    """Sets of k leaves up to swaps of children."""
    if depth == 0:
        return [k] if k < 2 else []
    out = []
    for a in range(k // 2 + 1):
        pairs = itertools.product(enumerate(orbits(depth - 1, a)), enumerate(orbits(depth - 1, k - a)))
        out += [(x, y) for (i, x), (j, y) in pairs if a < k - a or i <= j]
    return out


@functools.lru_cache(None)
def inside(q, s):
    """The chance that q lies in s after uniform swaps."""
    if isinstance(q, int):
        return float(q <= s)
    return (inside(q[0], s[0]) * inside(q[1], s[1]) + inside(q[0], s[1]) * inside(q[1], s[0])) / 2


def places(q, depth):
    return [0] * q if depth == 0 else places(q[0], depth - 1) + [x + 2 ** (depth - 1) for x in places(q[1], depth - 1)]


@functools.lru_cache(None)
def one_tree(depth, s, w):
    """Sets of up to s + 1 leaves, their bytes, and the chance that each lies in each set of s leaves after uniform swaps."""
    queries = [q for k in range(1, s + 2) for q in orbits(depth, k)]
    chance = np.array([[inside(q, x) for q in queries] for x in orbits(depth, s)])
    return chance, np.array([sent_bytes(depth, places(q, depth), w) for q in queries])


def exact_least(price, rows, bits):
    return linprog(price, A_ub=rows * 2**bits, b_ub=np.ones(len(rows)), A_eq=np.ones((1, len(price))), b_eq=[1]).fun + 1e-3


def shapes(a, deepest):
    """All lists of later levels (log2 of the rows, log2 of the fold, depth) below a message of 2^a symbols."""
    yield []
    for k in range(1, a + 1):
        for depth in range(a - k + 1, deepest + 1):
            yield from ([(a - k, k, depth)] + more for more in shapes(a - k, deepest))


def exact_opening(words, word, symbol, bits, johnson, deepest):
    """The least mean, over all shapes and all joint distributions of queries, of the cost that Lemma 6 bounds."""
    best = INF
    for a in range(int(math.log2(words))):
        for depth, later in itertools.product(range(a + 1, deepest + 1), shapes(a, deepest)):
            levels = [(a, word * words / 2**a, depth)] + [(lk, symbol * 2**k, d) for lk, k, d in later]
            trees = [one_tree(d, int(matched(lk, d - lk, johnson)), w - symbol) for lk, w, d in levels]
            grid = np.indices([len(cost) for _, cost in trees]).reshape(len(trees), -1)
            paid, price = np.zeros(grid.shape[1]), np.full(grid.shape[1], (word * words - symbol) / 8)
            for (lk, _, _), (_, cost), at in zip(levels, trees, grid):
                paid = paid + cost[at]
                price = np.minimum(price, paid + (2**lk - 1) * symbol / 8)
            best = min(best, exact_least(price, np.vstack([chance[:, at] for (chance, _), at in zip(trees, grid)]), bits))
    return best


def controls():
    sets = list(itertools.combinations(range(16), 3))
    exact = sum(sent_bytes(4, q, 512.0) for q in sets) / len(sets)
    assert abs(exact - mean_bytes(4, 3, 512.0)) < 1e-6 and abs(exact - 3 * (64 + 32 * 4)) > 1
    print(f"three of 16 leaves: {exact:.2f} bytes by enumeration and by the formula; a path for each query misses")
    cases, above = 0, [0, 0, 0, 0, 0, 0]
    for depth, s in ((4, 2), (4, 3), (4, 5), (4, 7), (5, 2), (5, 3), (5, 4)):
        for w in (100.0, 320.0, 384.0, 1920.0):
            chance, cost = one_tree(depth, s, w)
            for bits in (2.0, 3.5, 5.0, 8.0, 10.0):
                whole = cost[-1] / 2
                plain, rebuilt = exact_least(cost, chance, bits), exact_least(np.minimum(cost, whole), chance, bits)
                bound = [level_bound(depth, w, bits, float(s), True, INF, plant)[0][0] for plant in (0, 1, 2)]
                cases += 1
                for i, over in enumerate((bound[0] > plain, level_bound(depth, w, bits, float(s), True, whole)[0][0] > rebuilt,
                                          level_bound(depth, w, bits, float(s), True, INF, 0, 3)[0][0] > plain,
                                          bound[1] > plain, bound[2] > plain, bound[0] > rebuilt)):
                    above[i] += over
    assert above[0] == above[1] == above[2] == 0 and min(above[3:]) > 0
    print(f"one level, a linear program over all distributions on 16 and 32 leaves: the bound lies under the least mean in all {cases}")
    print("cases, with and without a rebuilt level and with a box of 3 nodes; controls: two planted faults in the charge and the")
    print("bound with no regard to a rebuilt level each pass the least mean in some case")
    cases, above = 0, [0, 0]
    for (s1, w1), (s2, w2) in itertools.product(((1, 320.0), (3, 1920.0)), ((1, 1920.0), (2, 1920.0), (3, 3840.0))):
        (chance1, cost1), (chance2, cost2) = one_tree(4, s1, w1), one_tree(4, s2, w2)
        rows = np.vstack([np.repeat(chance1, len(cost2), axis=1), np.tile(chance2, len(cost1))])
        both = np.add.outer(cost1, cost2).ravel()
        for bits in (1.0, 2.0, 3.5, 5.0):
            lower = level_bound(4, w2, bits, float(s2), True, INF)
            value, slack = lower[0][0], least_slack(lower, lower[0][0])
            for share in (0.7, 0.85, 1.0, 1.15):
                sent = share * exact_least(both, rows, bits)  # the first level's message, which may be sent once all queries are known
                least_mean = exact_least(np.minimum(both, sent), rows, bits)
                cases += 1
                for i, less in enumerate((slack, 0.0)):
                    whole = sent - value - less
                    above[i] += value + (level_bound(4, w1, bits, float(s1), True, whole)[0][0] if whole > 0 else whole) > least_mean
    assert above[0] == 0 and above[1] > 0
    print(f"two levels, a linear program over all joint distributions: the bound lies under the least mean in all {cases} cases;")
    print(f"control: with no slack for the later level it passes the least mean in {above[1]}")
    cases, above = 0, [0, 0]
    for (word, symbol), bits, johnson in itertools.product(((320, 400.0), (900, 1000.0), (150, 200.0)), (1.0, 2.0, 3.5, 5.0), (False, True)):
        least_mean = exact_opening(8, word, symbol, bits, johnson, 4)
        cases += 1
        for i, more in enumerate((0.0, 2.0)):
            above[i] += opening_bound(bits + more, johnson, (8,), 0, INF, word, symbol, 4)[0][0][0] > least_mean
    assert above[0] == 0 and above[1] > 0
    print("whole openings of 8 words on trees of up to 16 leaves, all shapes and joint distributions: the bound lies under the")
    print(f"least mean in all {cases} cases; control: the bound for two more bits passes it in {above[1]}")


def main():
    controls()
    sizes = (786432, 707788)  # system 24, and a tenth fewer words
    small = (2**18, 2**15, 2**12, 2**10)
    cells = ((125.8, False), (142, False), (128, True), (142, True), (124.6, False))
    print("lower bounds on the mean kB of an opening, rounded down; 28 bits of grinding, codewords of 64 GB, fields of at most")
    print("2^256 elements; a later level is (log2 of the fold, log2 of the inverse rate)")
    with Pool(4) as pool:
        found = pool.starmap(opening_bound, [(target, johnson, sizes + small) for target, johnson in cells], chunksize=1)
    for (target, johnson), (row, rest, slack) in zip(cells, found):
        analysis, claim = "Johnson bound" if johnson else "any analysis", (256 - target + 28) / 8
        for words, (v, shape) in zip(sizes, row):
            print(f"{target} bits, {analysis}, {words:,} words: {math.floor((v - claim) / 10) / 100:.2f} kB at {shape}")
        print("  tables of 2^18, 2^15, 2^12 and 2^10 words:", " ".join(f"{math.floor((v - claim) / 10) / 100:.2f}" for v, _ in row[2:]), "kB")
        print("  messages of 2^6 to 2^15 symbols, value and slack in bytes:", " ".join(f"{rest[a][0]:.0f},{slack[a]:.0f}" for a in range(6, 16)))
    # System 24: words of paths with both roots, rows, table, samples and folds (spec-numbers.out), and the opening's nonces.
    built = 8 * (3012 + 2000 + 1024 + 220 + 146) + math.ceil((11 * 21 + 9 * 19 + 33 + 28 + 9 * 20) / 8)
    print(f"the built opening of {sizes[0]:,} words takes at most {built:,} bytes with both roots and its nonces,",
          f"{(built - found[3][0][0][0] + (256 - 114) / 8) / 1e3:.1f} kB above the bound at 142 bits on the Johnson bound")
    for lk, r, queries in ((14, 11, 21), (9, 15, 16)):  # the two levels of system 24
        bits = queries * math.log2(2 ** (lk + r) / matched(lk, r, True))
        print(f"its {queries} uniform queries on 2^{lk + r} leaves lie in a set of the Johnson size with chance 2^-{bits:.1f}")
    for target, price in ((125.8, 17.6), (124.6, 18.8)):
        print(f"0.72 x 2^{target} tries at 2^{price} gates cost 2^{math.log2(0.72) + target + price:.2f} gates and meet an event of chance",
              f"2^-{target} with chance {-math.expm1(-0.72):.3f}")
    print(f"loss on folds that do not span, 2^(28 - 63) times the bits of the table: {2.0 ** (28 - 63) * 64 * sizes[0]:.4f} bits")


if __name__ == "__main__":
    main()
