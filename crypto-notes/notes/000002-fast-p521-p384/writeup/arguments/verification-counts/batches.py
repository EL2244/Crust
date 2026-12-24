#!/usr/bin/env python3
"""Additions, inversions and multiplications of five ways to sum a batch of m signatures under distinct keys.
A point is held as its discrete logarithm, so each method is run and its sum is checked. Roots and hashes, the same for all, are left out."""
import random
from itertools import groupby
from common import *
from counted import Code

PART = 130


class Run:
    def __init__(self, c, room=None):
        self.n, self.D, self.room = c.n, DOUBLING[c.name], room
        self.adds = self.chain = self.inv = self.mul = 0

    def level(self, sums=0, both=0, twice=0):
        """Independent affine operations; one inversion for each `room` results."""
        results = sums + 2 * both + twice
        self.adds += results
        self.mul += SUM * sums + BOTH * both + TWICE * twice
        self.inv += -(-results // self.room) if self.room else results > 0

    def trees(self, lists):
        """The sum of each list, None for an empty one, pair by pair."""
        while any(len(x) > 1 for x in lists):
            self.level(sums=sum(len(x) // 2 for x in lists))
            lists = [[a + b for a, b in zip(x[::2], x[1::2])] + x[len(x) & ~1:] for x in lists]
        return [x[0] if x else None for x in lists]

    def horner(self, terms):
        """The sum of 2^p P over the terms (p, P), on a chain."""
        terms = [t for t in terms if t[1] is not None]
        self.chain += len(terms) - 1
        self.mul += self.D * max(p for p, _ in terms) + CHAIN * (len(terms) - 1)
        return sum(P << p for p, P in terms) % self.n

    def total(self, inversion=INVERSION):
        return self.mul + inversion * self.inv


def batch(c, m, rnd):
    """Keys with odd coefficients, points R with odd 128-bit weights, and the odd coefficient of G = 1 that makes the sum vanish."""
    q, odd = c.bits // 128, lambda k, P: (k, P) if k & 1 else (c.n - k, -P)
    A = [odd(rnd.randrange(1, c.n), rnd.randrange(c.n)) for _ in range(m)]
    R = [(rnd.getrandbits(128) | 1, rnd.randrange(c.n)) for _ in range(m)]
    s = -(sum(k * P for k, P in A) + sum(k * P << PART * (j % q) for j, (k, P) in enumerate(R))) % c.n
    return A, R, odd(s, 1)


def odd_digits(k, w, count):
    return [d for _, d in at_places(k, list(range(0, w * count, w)))]


def signs(c, A, R, G):
    """Tables of up to eight points, an accumulator for each bit position, all at once, and weights side by side (proofs/NistP/Protocol/BatchApi.lean)."""
    q, m = c.bits // 128, len(A)
    columns = max(q * PART, c.bits)
    run, acc = Run(c, columns), [d * G[1] for d in odd_digits(G[0], 1, columns)]
    calls = -(-m // (8 * q))
    most = -(-(-(-m // q)) // calls) * q
    for at in range(0, m, most):
        a, r = A[at:at + most], R[at:at + most]
        groups, done = [], 0
        for left in range(-(-len(a) // 8), 0, -1):
            size = -(-(len(a) - done) // left)
            groups.append(a[done:done + size]); done += size
        sizes = [len(g) for g in groups] + [len(r[t::q]) for t in range(q)]
        for i in range(3):
            run.level(both=sum(1 << i for s in sizes for h in (0, 4) if h + i + 1 < min(s, h + 4)))
        run.level(both=sum(8 << s - 5 for s in sizes if s > 4))
        for g in groups:
            run.level(sums=columns)
            acc = [x + sum(d * P for d, (_, P) in zip(ds, g)) for x, ds in zip(acc, zip(*(odd_digits(k, 1, columns) for k, _ in g)))]
        run.level(sums=PART * min(q, len(r)))
        for j, (k, P) in enumerate(r):
            for i, d in enumerate(odd_digits(k, 1, PART)): acc[PART * (j % q) + i] += d * P
    assert run.horner(list(enumerate(acc))) == 0
    return run


def sevens(c, A, R, executed):
    """The plan of fastp_check_claims: tables of seven points, accumulators for a band of positions, groups of up to 83. The additions and
    inversions are counted here, and the inversions compared with those that the code executes; the multiplications are the code's."""
    side, band, places, run, at = c.bits // 128, 96 if c.bits == 384 else 88, 8 * c.size, Run(c), 0
    spare = lambda j: 1 << 41 * (j % 7 + 1)
    for left in range(-(-len(A) // 83), 0, -1):
        m = (len(A) - at) // left
        weights = [(2 * k + 1 - (1 << 2 * band), P) for k, P in R[at:at + m]] + [(1 - (1 << 2 * band), spare(j)) for j in range(m, m + -m % 7)]
        keys = A[at:at + m] + [(c.n, spare(j)) for j in range(m + 1, m + 1 + -(m + 1) % 7)]
        s = (1 - (2 << places) - sum(k * P for k, P in keys + weights)) % c.n  # from the start 2G to the end G
        keys, at = [(s if s & 1 else s - c.n, 1)] + keys, at + m
        for tables in range((len(keys) + len(weights)) // 7, 0, -side):
            run.adds, run.inv = run.adds + side * (14 + 6), run.inv + 1
            for done in range(0, 64 * min(tables, side), band): run.level(sums=min(64 * side - done, band))
        for _ in range((len(keys) // 7 - 1) * places // band + len(weights) // 7 * 2): run.level(sums=band)
        columns = [sum(x) for x in zip(*([d * P for d in odd_digits(k, 1, places)] for k, P in keys))]
        for k, P in weights:
            for i, d in enumerate(odd_digits(k, 1, 2 * band)): columns[i] += d * P
        run.chain += places
        assert (sum(x << i for i, x in enumerate(columns)) + (2 << places)) % c.n == 1
    assert run.inv == executed[2]
    run.mul = executed[1]
    return run


def reduced(a, s, b, t):
    """Lagrange's reduction; (b, t) is the shorter vector."""
    while True:
        q = (2 * (a * b + s * t) + b * b + t * t) // (2 * (b * b + t * t))
        a, s = a - q * b, s - q * t
        if a * a + s * s >= b * b + t * t: return a, s, b, t
        a, s, b, t = b, t, a, s


def joint_digits(c, m, rnd, together):
    """Weights w from the lattice of each challenge h, so that w and w h are short and odd; an accumulator for three bit positions, and for each
    signature the 32 points iA + jR with odd i, j up to 7 in size. A constant table of that kind for G and G' gives the first row."""
    columns = -(-((c.bits + 1) // 2 + 65) // 3)
    run, half, rows, total = Run(c), HALF_BITS[c.name], [], 0
    for step in [[(1,)], [(2,)], [(4, 1, "both")], [(4, 3)]]:
        run.level(*(2 * m * sum(len(s) == k for s in step) for k in (2, 3, 1)))
    run.level(both=16 * m)
    run.inv += m  # a reduction takes about the time of an inversion
    for _ in range(m):
        h, z, P, Q = rnd.randrange(1, c.n), rnd.getrandbits(128), rnd.randrange(c.n), rnd.randrange(c.n)
        a, s, b, t = reduced(*halfway(c, h))
        l = 64 + ((4 * (a * a + s * s) // (b * b + t * t)).bit_length() - 1) // 4
        x, y = 2 * (z % 2**l - 2**(l - 1)) + (a + s) % 2, 2 * ((z >> l) - 2**(127 - l)) + (b + t) % 2
        u, w = x * b + y * a, x * t + y * s
        digits = list(zip(odd_digits(u, 3, columns), odd_digits(w, 3, columns)))
        assert (u - w * h) % c.n == 0 and u & w & 1 and all(abs(i) <= 7 >= abs(j) for i, j in digits)
        rows.append([i * P + j * Q for i, j in digits])
        total += u * P + w * Q
    s = -total % c.n
    s = s if s & 1 else s - c.n
    low = s % (2 << half) - (1 << half)
    rows.insert(0, [i + (j << half) for i, j in zip(odd_digits(low, 3, columns), odd_digits(s - low >> half, 3, columns))])
    for at in range(together, len(rows), together): run.level(sums=columns * len(rows[at:at + together]))
    sums = run.trees([[sum(row[i] for row in rows[a::together]) for a in range(min(together, len(rows)))] for i in range(columns)])
    assert run.horner([(3 * i, x) for i, x in enumerate(sums)]) == 0
    return run


# The odd multiples up to 31 of a point, level by level: a doubling (a,), a sum (a, b), a sum and a difference (a, b, "both").
REPEATED = [[(1,)]] + [[(i, 2)] for i in range(1, 31, 2)]
CENTRES = [[(1,)], [(2,)], [(4,), (4, 1, "both")], [(8,), (8, 1, "both"), (8, 3), (8, 5)], [(16, 8), (16, 1, "both")],
           [(24, 1, "both"), (24, 3, "both"), (24, 5, "both"), (24, 7)]]
for plan in REPEATED, CENTRES:
    have = {1}
    for step in plan:
        assert all(set(s[:2]) <= have for s in step)
        have |= {x for s in step for x in ([2 * s[0]] if len(s) == 1 else [s[0] + s[1]] + [s[0] - s[1]] * (len(s) - 2))}
    assert set(range(1, 32, 2)) <= have


def five_bits(c, A, R, G, plan, together):
    """One accumulator for five bit positions, sixteen odd multiples of each point; `together` rows share an inversion."""
    q, keys = c.bits // 128, -(-c.bits // 5)
    columns = max(keys, q * PART // 5)
    run = Run(c, 5 * columns)
    for step in plan:
        run.level(*(2 * len(A) * sum(len(s) == k for s in step) for k in (2, 3, 1)))
    rows = [dict(enumerate(d * P for d in odd_digits(k, 5, count))) for count, (k, P) in [(columns, G)] + [(keys, x) for x in A]]
    for at in range(0, len(R), q):
        rows.append({PART // 5 * j + i: d * P for j, (k, P) in enumerate(R[at:at + q]) for i, d in enumerate(odd_digits(k, 5, PART // 5))})
    accs = [rows[0]] + [{} for _ in range(together - 1)]
    rest = rows[1:]
    for acc, row in zip(accs[1:], rest): acc.update(row)
    for at in range(together - 1, len(rest), together):
        run.level(sums=sum(i in acc for acc, row in zip(accs, rest[at:at + together]) for i in row))
        for acc, row in zip(accs, rest[at:at + together]):
            for i, x in row.items(): acc[i] = acc.get(i, 0) + x
    sums = run.trees([[acc[i] for acc in accs if i in acc] for i in range(columns)])
    assert run.horner([(5 * i, x) for i, x in enumerate(sums)]) == 0
    return run


def running(run, rows):
    """For each row B_1 .. B_N the sum of j B_j, by running sums; the rows go side by side."""
    S, T = [None] * len(rows), [None] * len(rows)
    for j in range(len(rows[0]), -1, -1):
        count = 0
        for i, row in enumerate(rows):
            if S[i] is not None:
                count += T[i] is not None
                T[i] = S[i] + (T[i] or 0)
            if j and row[j - 1] is not None:
                count += S[i] is not None
                S[i] = row[j - 1] + (S[i] or 0)
        run.level(sums=count)
    return T


def buckets(c, A, R, G, w, grid):
    """Signed windows of w bits and 2^(w-1) buckets a window, all in memory at once, filled by trees.
    The buckets are summed by running sums or, with grid = g, first along the rows and columns of a grid 2^g wide."""
    q, run, N = c.bits // 128, Run(c), 1 << w - 1
    windows = -(-(max(q * PART, c.bits) + 1) // w)
    lists = [[] for _ in range(windows * (N + 1))]
    for k, P in [G] + A + [(k << PART * (j % q), P) for j, (k, P) in enumerate(R)]:
        for i in range(windows):
            d = k & 2 * N - 1
            d -= 2 * N * (d > N)
            k = k - d >> w
            if d: lists[i * (N + 1) + abs(d)].append(P if d > 0 else -P)
    B = run.trees(lists)
    B = [B[i * (N + 1):(i + 1) * (N + 1)] for i in range(windows)]
    if not grid:
        terms = [(w * i, x) for i, x in enumerate(running(run, [b[1:] for b in B]))]
    else:
        wide, high = 1 << grid, N >> grid
        size = max(wide - 1, high)
        some = lambda xs: [x for x in xs if x is not None]
        lines = run.trees([some(b[r::wide]) if r < wide else [] for b in B for r in range(1, size + 1)] +
                          [some(b[a * wide:(a + 1) * wide]) for b in B for a in range(1, size + 1)])
        T = running(run, [lines[i * size:(i + 1) * size] for i in range(2 * windows)])
        terms = [(w * i, x) for i, x in enumerate(T[:windows])] + [(w * i + grid, x) for i, x in enumerate(T[windows:])]
    assert run.horner(terms) == 0
    run.shape = f"w = {w}" + (f", grid {1 << grid}" if grid else "")
    return run


PRICES = (60, INVERSION, 100, 200)
best = lambda runs, price=INVERSION: min(runs, key=lambda r: r.total(price))
show = lambda r, m: f"{r.adds / m:6.1f} {r.chain / m:5.1f} {r.inv / m:5.2f} {r.total() / m:6.0f}"


def ahead(what, runs):
    """runs: {m: (forms of one method, seven points, eight points)}; prints the m at which the method takes fewer multiplications."""
    for i, other in ((1, "seven"), (2, "eight")):
        text = []
        for price in PRICES:
            spans = [[m for m, _ in g] for wins, g in groupby(runs.items(), lambda r: best(r[1][0], price).total(price) < r[1][i].total(price)) if wins]
            text.append(f"{price}: " + " ".join(f"{g[0]}-{g[-1]}" if g[1:] else f"{g[0]}" for g in spans))
        print(f"{what} ahead of {other} points, by the price of an inversion:  " + ";  ".join(text))


print(f"Per signature: additions off the last chain, additions on it, inversions, multiplications with an inversion at {INVERSION}.")
for c in CURVES.values():
    rnd, code, other = random.Random(7), Code(c), random.Random(11)
    claims = [code.claim(*(other.randrange(1, c.n) for _ in "arh")) for _ in range(1024)]
    seven = lambda x, rnd=other: sevens(c, *x[:2], code.batch(claims[:len(x[0])], rnd))
    print(f"\n{c.name}: seven points (the code) | eight points | five bits, 1 | five bits, 5 rows to an inversion | joint digits, 1 | joint digits, 5")
    fives, joints = {1: {}, 5: {}}, {1: {}, 5: {}}
    for m in range(2, 49):
        x = batch(c, m, rnd)
        s, e = seven(x), signs(c, *x)
        for t in fives:
            fives[t][m] = [five_bits(c, *x, plan, t) for plan in (REPEATED, CENTRES)], s, e
            joints[t][m] = [joint_digits(c, m, other, t)], s, e
        if m in (2, 4, 6, 8, 12, 16, 20, 24, 32, 48):
            print(f"{m:5} " + " | ".join(show(r, m) for r in [s, e] + [best(d[t][m][0]) for d in (fives, joints) for t in d]))
    m = 8 * (c.bits // 128)
    x = batch(c, m, rnd)
    print(f"additions off the last chain per signature: seven points, a full group of 83: {seven(batch(c, 83, other)).adds / 83:.1f}; eight points, a full call of {m}: "
          f"{signs(c, *x).adds / m:.1f}; five bits with tables by repeated addition, at {m}: {five_bits(c, *x, REPEATED, 1).adds / m:.1f}")
    for t in fives: ahead(f"five bits, {t} to an inversion,", fives[t])
    for t in joints: ahead(f"joint digits, {t} to an inversion,", joints[t])
    print(f"\n{c.name}: seven points (the code) | eight points | buckets, the cheapest width")
    runs = {}
    for m in (32, 64, 96, 128, 160, 192, 256, 384, 512, 1024):
        x = batch(c, m, rnd)
        runs[m] = [buckets(c, *x, w, g) for w in range(4, 12) if 2 * m >= 1 << w - 1 >= m // 16 for g in (0, (w - 1) // 2, w // 2)], seven(x), signs(c, *x)
        print(f"{m:5} {show(runs[m][1], m)} | {show(runs[m][2], m)} | {show(best(runs[m][0]), m)}   {best(runs[m][0]).shape}")
    ahead("buckets, at these sizes,", runs)
    runs, third = {}, random.Random(13)
    for m in range(2, 65):
        x = batch(c, m, third)
        runs[m] = [buckets(c, *x, w, g) for w in range(2, 9) if 8 * m >= 1 << w >= m // 4 for g in {0, (w - 1) // 2, w // 2}], seven(x, third), signs(c, *x)
    ahead("buckets, at all sizes from 2 to 64,", runs)
