#!/usr/bin/env python3
"""Range keys under copies: the small terms, and how often one draw of Deal could serve if it left the request out.

Run: python3 resets-range-keys.py
Part 1 bounds the chance that the weights of t headers on one draw are dependent on the seeds of the kept lots, and
sets the largest t with a bound under 2^-128 beside the counts of dealings that show s1, which compare equations with unknowns.
Part 2 tests the count of dependent rank-one tensors over small fields, with each second factor nonzero. Control: the
bound divided by the size of the field falls below the measured rate. Part 3 tests the walk that places the holes. Control: one choice fewer fails at 6, 8 and 9 parties.
Part 4 takes the rank of all that several dealings on one draw show, on a short row with uniform weights. Control: f + 1 corrupt parties.
Part 5 tests the counts of part 1 on short lots, with weights of the specified form. The move at full size, with the specified draw as its
control, is in code/experiments/resets/tests/range_keys_copies.rs.
Part 6 takes the span of Varve's posts when copied helpers post further files under the same pads, at one value a pad, for random picks of
exposed parties, voters and counted dealers. Each opening shows its whole polynomial, and a voter shows the pads of all its helpers, which
is more than the protocol shows. Parts and degree checks are left out, since each lies under a stream or a blinding value of its own. Up to
six parties, each party lies outside one set of dealers only, so a pad carries two files from seven parties on.
Parts 4 to 6 are linear models: streams, pads and weights are ideal, and a value shows if it lies in the span of the view.
"""
import itertools
import random
from math import ceil, comb, log2

import numpy as np

Q, SEED, TESTS = 8380417, 17, 8
LQ = log2(Q)


def lsum(terms):
    top = max(terms)
    return top + log2(sum(2.0 ** (x - top) for x in terms))


def dependent(n, s, m, lq):
    """log2 of a bound on the chance that s tensors a (x) b, a in F^n and b in F^m, none with b = 0, have a relation with no zero coefficient."""
    return (s - 1) * lq + 1 + lsum([-lq * (n * r + (m - r) * (s - r)) for r in range(1, min(m, s) + 1)])


def largest(ny, nl, lqh, goal):
    """The largest t whose bound lies under 2^goal. One header needs no bound, since the masks hide its scores."""
    top = TESTS * 2 * ny
    fact = np.concatenate([[0], np.cumsum(np.log2(np.arange(1, top + 1)))])
    dep = np.array([0] + [dependent(ny, s, SEED, LQ) for s in range(1, top + 1)])
    total = lqh + 3 - SEED * LQ
    for calls in range(1, 2 * ny + 1):
        s, many = np.arange(calls, TESTS * calls + 1), TESTS * calls
        terms = lqh + 1 + log2(nl) + calls * lqh - fact[calls] + fact[many] - fact[s] - fact[many - s] + dep[s]
        total = lsum([total, terms.max() + log2(np.exp2(terms - terms.max()).sum())])
        if total >= goal:
            return max(calls - 1, 1)


def counts(ny, used, seed=SEED, value=1280, tests=TESTS):
    """The first header with an equation on s1, and the headers that fix s1. An unused nonce lot also hides its opening and its vector."""
    others = seed * (ny + 1) + tests + (0 if used else ny * (seed + value))
    return others // tests + 1, ceil((others + value) / tests)


print("N f L ny  largest t with a bound under 2^-128 at 2^128 calls; first dealing that leaks; dealings that give the key; these with no approved message")
for n, nonces in ((5, 1024), (8, 1024), (26, 1024), (38, 1024), (101, 423), (26, 64), (26, 16)):
    f = (n - 1) // 3
    ny = ceil(nonces * (f + 1) / n)
    print(n, f, nonces, ny, largest(ny, 1 + 15 + ny + 48, 128, -128), *counts(ny, True), counts(ny, False)[1])

rng = random.Random(1)


def rank(rows, p):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        at = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if at is not None:
            rows[r], rows[at] = rows[at], rows[r]
            inv = pow(rows[r][c], -1, p)
            for i in range(r + 1, len(rows)):
                k = rows[i][c] * inv % p
                rows[i] = [(x - k * y) % p for x, y in zip(rows[i], rows[r])]
            r += 1
    return r


print("p n m tensors  measured rate of dependence; bound; control")
for p, n, m, count in ((11, 3, 2, 4), (11, 3, 3, 7), (13, 4, 2, 7), (7, 4, 3, 9)):
    runs, bad = 20000, 0
    for _ in range(runs):
        draw = lambda k: [rng.randrange(p) for _ in range(k)]
        pairs = []
        while len(pairs) < count:
            b = draw(m)
            if any(b):
                pairs.append((draw(n), b))
        bad += rank([[x * y % p for x in a for y in b] for a, b in pairs], p) < count
    bound = (1 - p ** -m) ** -count * sum(comb(count, s) * 2 ** dependent(n, s, m, log2(p)) for s in range(1, count + 1))
    control = bound / p
    assert control < bad / runs < bound
    print(p, n, m, count, round(bad / runs, 4), round(bound, 4), round(control, 4))


def walk(p, f, corrupt, worn, g, steps):
    """Whether some guess among (g + 1) C(g + steps, steps) meets each window outside corrupt and worn places."""
    honest = lambda x: x % p not in corrupt
    for a0 in (a for a in range(p) if a not in corrupt and a not in worn):
        found = False
        for skips in itertools.product(range(g + 1), repeat=steps):
            holes, a = [a0], a0
            for skip in skips:
                ahead = [x for x in range(a + f + 1, a, -1) if honest(x)]
                if a + f + 1 >= a0 + p or skip >= len(ahead):
                    break
                a = ahead[skip]
                holes.append(a % p)
            met = all(any((s + x) % p in holes for x in range(f + 1)) for s in range(p))
            found = found or (sum(skips) <= g and met and not set(holes) & worn)
        if not found:
            return False
    return True


for n in (5, 6, 8, 9):
    f = (n - 1) // 3
    cases = [(p, set(c), set(r)) for p in range(f + 1, n + 1) for g in range(f + 1) for c in itertools.combinations(range(p), f - g)
             for r in itertools.combinations([x for x in range(p) if x not in c], g)]
    good, control = (all(walk(p, f, c, r, len(r), k) for p, c, r in cases) for k in (3, 2))
    assert good and control == (n == 5)
    print("N", n, "three steps suffice", good, "control with two", control)
print("late dealers g, log2 of the factor:", [(g, round(log2((g + 1) * comb(g + 3, 3)), 1)) for g in (0, 1, 2, 4, 8)])


def leak(n, corrupt, headers, width=9, tests=2):
    """Dimensions of a row's lot values that all items, points at corrupt places and scores of several dealings on one draw fix."""
    f, size, cells, rows = (n - 1) // 3, width + tests, {}, []
    base = [0] + list(range(2, f + 2))  # the dealer is party 1

    def weight(nodes, j, x):
        top = bottom = 1
        for k in nodes:
            if k != j:
                top, bottom = top * (x - k) % Q, bottom * (j - k) % Q
        return top * pow(bottom, -1, Q) % Q

    for _ in range(headers):
        absent = rng.sample(range(2, n + 1), rng.randrange(f + 1))
        name = {j: (j, "absent" if j in absent else rng.randrange(3)) for j in range(2, n + 1)}
        for j in name.values():
            cells.setdefault(j, len(cells) + 1)
        point = lambda x: {(0 if b == 0 else cells[name[b]]): weight(base, b, x) for b in base}
        w = [[rng.randrange(Q) for _ in range(width)] + [int(k == r) for k in range(tests)] for r in range(tests)]
        unit = [[int(k == r) for k in range(size)] for r in range(size)]
        seen = [(point(b), w) for b in base] + [({cells[name[c]]: 1}, unit) for c in corrupt]
        seen += [({**point(j), cells[name[j]]: Q - 1}, unit) for j in range(2, n + 1) if j not in base and j not in absent]
        rows += [(form, v) for form, vs in seen for v in vs]
    full = [[form.get(k, 0) * x % Q for k in range(len(cells) + 1) for x in v] for form, v in rows]
    return rank(full, Q) - rank([r[width:] for r in full], Q)


print("N, corrupt, headers on one draw: dimensions fixed, of 9, at two scores a header; control with one more corrupt party")
for n, headers in ((4, 1), (4, 3), (5, 4), (7, 1), (7, 2), (8, 4), (9, 6)):
    f = (n - 1) // 3
    got = {leak(n, rng.sample(range(2, n + 1), f), headers) for _ in range(5)}
    control = max(leak(n, range(2, f + 3), headers) for _ in range(5))
    assert got == {min(9, 2 * (headers - 1))} and control == 9
    print(n, f, headers, got.pop(), control)


def on_key(headers, ny, used, seed, value, tests):
    """Dimensions of s1 that the scores at 0 fix after each header. Lot 0 is the key lot, whose opening is known, and a used lot is z - c s1."""
    draw = lambda k: [rng.randrange(Q) for _ in range(k)]
    lot, times, rows, out = 2 * seed + value, [[draw(value) for _ in range(value)] for _ in range(ny)], [], []
    for _ in range(headers):  # columns: s1, the seed of the key lot, the masks, and what each nonce lot hides
        for r in range(tests):
            beta, alpha = draw(lot), draw(ny + 1)
            row = [alpha[0] * x for x in beta[2 * seed:] + beta[:seed]] + [int(k == r) for k in range(tests)]
            for a, c in zip(alpha[1:], times):
                if used:
                    row[:value] = [x - a * sum(b * line[k] for b, line in zip(beta[2 * seed:], c)) for k, x in enumerate(row[:value])]
                row += [a * x for x in (beta[:seed] if used else beta)]
            rows.append([x % Q for x in row])
        out.append(rank(rows, Q) - rank([r[value:] for r in rows], Q))
    return out


print("nonces, values in a seed and in s1, scores, nonces used: first header with an equation on s1, headers that fix s1, by rank; by the count")
for ny, seed, value, tests, used in ((3, 3, 5, 2, True), (3, 3, 5, 2, False), (4, 2, 7, 3, True), (4, 2, 7, 3, False)):
    want = counts(ny, used, seed, value, tests)
    got = on_key(want[1] + 1, ny, used, seed, value, tests)
    got = 1 + next(h for h, x in enumerate(got) if x), 1 + got.index(value)
    assert got == want
    print(ny, seed, value, tests, used, *got, *want)


P = 3329


def spans(rows, target):
    """Whether target lies in the span of rows, modulo P."""
    rows, target = np.unique(np.array(rows), axis=0), np.array(target)
    for c in range(rows.shape[1]):
        at = np.flatnonzero(rows[:, c])
        if len(at):
            pivot = rows[at[0]] * pow(int(rows[at[0], c]), -1, P) % P
            rows[at] = (rows[at] - np.outer(rows[at, c], pivot)) % P
            target = (target - target[c] * pivot) % P
    return not target.any()


def seed_shows(n, voters, twins, coins, short=0):
    """Whether Varve's value at 0 of one place lies in the span of the posts, f exposed parties and these voters."""
    f = (n - 1) // 3
    t, parties = n - f, list(range(1, n + 1))
    size = 2 * n * (f + 1) + 2 * n * n
    coef = lambda kind, i, k: (kind * n + i - 1) * (f + 1) + k
    pad = lambda kind, j, h: 2 * n * (f + 1) + (kind * n + j - 1) * n + h - 1
    corrupt = rng.sample(parties, f)
    voted = corrupt + rng.sample([j for j in parties if j not in corrupt], voters)

    def weight(base, i, x):
        top = bottom = 1
        for k in base:
            if k != i:
                top, bottom = top * (x - k) % P, bottom * (i - k) % P
        return top * pow(bottom, -1, P) % P

    def row(*terms):
        out = [0] * size
        for scale, form in terms:
            for at, x in form.items():
                out[at] = (out[at] + scale * x) % P
        return out

    column = lambda kind, base, j, k: {coef(kind, i, k): weight(base, i, j) for i in base}
    at = lambda kind, base, j, h: [(pow(h, k, P), column(kind, base, j, k)) for k in range(f + 1)]
    sets = [list(d) for k in range(t, n + 1) for d in itertools.combinations(parties, k)]
    counted = rng.choice(sets)
    base, view = counted[:t], []
    view += [row(*[(pow(c, k, P), {coef(kind, i, k): 1}) for k in range(f + 1)]) for kind in (0, 1) for i in parties for c in corrupt]
    view += [row((1, {coef(kind, c, k): 1})) for kind in (0, 1) for c in corrupt for k in range(f + 1)]
    view += [row((1, {coef(kind, j, 0): 1})) for kind in (0, 1) for j in voted if j in counted]
    view += [row((1, {pad(kind, j, h): 1})) for kind in (0, 1) for j in parties for h in parties if j in voted or h in corrupt]
    for dealers in sets if twins else [counted]:
        lowest = lambda j: dealers[:t if dealers == counted or j in voted else t - short]
        view += [row(*at(kind, lowest(j), j, h), (-1, {pad(kind, j, h): 1})) for kind in (0, 1) for j in parties if j not in dealers for h in parties]
    for coin in rng.sample(range(P), coins):
        view += [row((1, {coef(1, j, k): 1}), (coin, {coef(0, j, k): 1})) for j in counted for k in range(f + 1)]
        view += [row((1, column(1, base, j, k)), (coin, column(0, base, j, k))) for j in parties if j not in counted for k in range(f + 1)]
    view += [row((1, column(0, base, j, k)), (-1, {coef(0, j, k): 1})) for j in counted[t:] for k in range(f + 1)]
    return spans(view, row((1, column(0, base, 0, 0))))


print("N, other sets of T or more dealers, bases under one pad: runs of 12 in which a seed shows beside twin files of all helpers under all these sets;"
      " controls: one more voter, two coins, twin files under hidden pads on a base of T - 1")
for n in range(4, 10):
    f = (n - 1) // 3
    last, bases = n - 2 * f - 1, comb(n - 1, n - f)
    got = [sum(seed_shows(n, *case) for _ in range(12)) for case in ((last, True, 1), (last + 1, False, 1), (0, False, 2), (last, True, 1, 1))]
    assert got[:3] == [0, 12, 12] and (got[3] > 0) == (bases > 1)
    print(n, sum(comb(n, k) for k in range(n - f, n + 1)) - 1, bases, *got)

lqh, lqr, lj, n, u = 128, 64, 24.7, 26, 20
for nd in (1, 2 ** 10):
    terms = [log2(3 * nd) + lqh - 256, log2(n) + lqr - 256, log2(n) + lqh - 256, lj + log2(n * nd) - 174, u + log2(2 * nd) + lqh - SEED * LQ]
    variant = [log2(3 * nd) + lqh - 256, log2(n) + lqr - 256, lqh - 256, terms[3], terms[4]]
    print("dealings of one party in one session", nd, "small terms, log2: as specified", round(lsum(variant), 1), "request left out of the draw", round(lsum(terms), 1))
