"""The lower bounds of Appendix E: Phi, Out and N*, for classes A and L.

A price is in bits for the layer that is sent, and in calls for a hidden one. The numbers a and d
of Lemmas E3 and E4 are rounded down to a grid, which can only lower a bound.
"""
from functools import lru_cache
from math import ceil, comb, e as euler, inf, log, log2
from multiprocessing import Pool

import numpy as np
from scipy.special import gammaln

TARGET, DIGEST, CLAIM, RATE, MAX_Q = 132, 256, 128, 1344, 64
MAX_COST = {2: 190, 5: 110, 6: 110}  # siblings in a binary tree, nodes in a wider one
GRID = np.array(sorted({int(1.04**i) for i in range(18, 270)}))
OMEGAS = np.arange(16, 57)
L_GRID, L_MAX_Q = GRID[GRID < 6000], 24  # class L is tabulated this far, and bounded beyond


def lg_binomial(n, k):
    return (gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)) / log(2)


# Schedules, as pairs (committed bits of a call, rank of each layer of gates)


def keccak_schedules(rounds, input_bits):
    """For each depth, the fewest inner states, each run backward and forward. One more run may
    start at the call's input, which then adds input_bits to the table."""
    found = []
    for depth in range(1, 2 * rounds // 3 + 1):
        for from_input in (0, 1):
            states = max(1, ceil((rounds - from_input * depth) / (depth + depth // 2)))
            runs = [[depth, 0] for _ in range(from_input)] + [[depth, depth // 2] for _ in range(states)]
            spare = sum(map(sum, runs)) - rounds
            for run in runs:  # drop spare rounds, the dearer backward ones first
                cut = min(spare, run[1])
                run[1], spare = run[1] - cut, spare - cut
            runs[-1][0] -= spare
            # A round forward has rank 2 on five bits. A round back has 2, and then 1.
            ranks = [320 * sum(2 * (d < forward) + (1 if d % 2 else 2) * (d < 2 * back)
                               for forward, back in runs) for d in range(depth)]
            found.append((1600 * states + from_input * input_bits, tuple(ranks)))
    return found


def blake3_schedules():
    """Commit to the carries at the multiples of a period, and to the bits that a rotation moves
    too early. The call's inputs are not counted."""
    found = []
    for period in (1, 2, 4, 8, 16, 32):
        early = lambda r: sum((i + r) % period > i % period for i in range(32))
        carries = 336 * (32 // period - 1)
        rotated = 56 * (early(16) + early(12) + early(8)) + 52 * early(7)
        ranks = [336 * 32 // period] * (period - 1) + [carries] * (carries > 0)
        found.append((carries + rotated, tuple(ranks)))
    return found


# Rounds (Lemma E5)


def round_bits(calls, ranks, kappa):
    def elements(s):
        return sum(min(ceil(log2(t)) + 2 * log2(min(calls * n, 2**25) / t) for t in range(1, s + 1))
                   - 0.34 for n in ranks)
    return min(s * elements(s) for s in range(kappa, 129))


@lru_cache(None)
def round_calls(rank, kappa, rate):
    """Each round is a message. One of j values divides the rank by at most j + 1."""
    best = ceil(rank * kappa / rate)  # the tail
    for blocks in range(1, min(best, 4)):
        best = min(best, blocks + round_calls(ceil(rank / (blocks * rate // kappa + 1)), kappa, rate))
    return best


# Paths (Lemmas E1, E3 and E4)


@lru_cache(None)
def ways(arity, nodes):
    """[c]: the ways to pick c children of these nodes, at least one under each."""
    one = np.array([0] + [float(comb(arity, i)) for i in range(1, arity + 1)])
    return one if nodes == 1 else np.convolve(one, ways(arity, nodes - 1))


def agreement(nu, q, d, omega):
    """The largest a' that Lemma E4 allows among nu leaves, or 0."""
    def allowed(a):
        slack = 2 * np.sqrt(a * nu * 2.0**-omega) * log2(euler)
        return lg_binomial(nu - q, a - q) >= 1 + (a - d) * omega + slack
    possible = (d <= nu) & (d >= q)
    nu = np.where(possible, nu, d + q)
    low, high = d, np.minimum(nu, 64 * d) + 1
    possible &= allowed(np.maximum(d, q))
    while (high - low > 1).any():
        middle = (low + high) // 2
        good = allowed(np.maximum(middle, q))
        low, high = np.where(good, middle, low), np.where(good, high, middle)
    return np.where(possible, low, 0)


def least_costs(kind, arity, kappa, leaves, q):
    """[height][shape]: the least D of Lemma E3, or one more than the greatest cost tabulated.
    A shape is a value of a in class A, and a pair (d, omega) in class L."""
    if kind == "A":
        a = GRID.astype(float)
    else:
        d, omega = (x.ravel().astype(float) for x in np.meshgrid(L_GRID, OMEGAS, indexing="ij"))
        a = np.floor(0.9 * d)  # room for p, which class L can have at no cost
        leaves = np.minimum(leaves, 2.0**omega + d - 1)
    top, heights = MAX_COST[arity], ceil(31 / log2(arity))
    threshold = 2.0**kappa * (1 - 2.0**-20) / (2 if arity == 2 else 1)
    table = np.zeros((q + 1, top + 1, len(a)))
    table[q] = 1
    need = np.full((heights + 1, len(a)), top + 1, dtype=np.int16)
    for h in range(1, heights + 1):
        above = np.zeros_like(table)
        for e in range(1, q + 1):
            for c in range(e, min(q, arity * e) + 1):
                cost = 2 * e - c if arity == 2 else e
                above[e, cost:] += ways(arity, e)[c] * table[c, : top + 1 - cost]
            nu = np.maximum(q, np.minimum(float(e * arity**h), leaves))
            beta = np.maximum(0, lg_binomial(nu, q) - lg_binomial(np.maximum(a, q), q))
            if kind == "L":
                agree = agreement(nu + 0 * d, q, d, omega)
                beta = np.where(agree, np.minimum(beta, 1 + lg_binomial(nu, q)
                                                  - lg_binomial(np.maximum(agree, q), q)), beta)
            np.minimum(above[e], 2.0 ** np.minimum(beta, 900), out=above[e])
        table = above
        need[h] = (table[1] < threshold).sum(axis=0)
    return need if kind == "A" else need.reshape(heights + 1, len(L_GRID), len(OMEGAS))


@lru_cache(None)
def cost_tables(kind, arity, kappa, leaves):
    most = MAX_Q if kind == "A" else L_MAX_Q
    with Pool() as pool:
        jobs = [(kind, arity, kappa, leaves, q) for q in range(most, 0, -1)]
        return [None] + pool.starmap(least_costs, jobs, 1)[::-1]


@lru_cache(None)
def sibling_bits(q, blocks, budget):
    """[height][D]: Lemma E1, with the siblings low in the tree and the spare calls spent there."""
    bits = np.full((32, MAX_COST[2] + 2), inf)
    for height in range(1, 32):
        for d in range(min(q * height, MAX_COST[2]) + 1):
            share = [min(q, d - j) for j in range(0, d, q)]
            calls = 2**budget - (blocks - 1) * 2**height - (2 ** (height - len(share) + 1) - 1)
            saved = 0
            for j, p in enumerate(share):  # a level takes its share of the calls left, or its nodes
                n = max(2 ** (height - j), calls * p / sum(share[j:]))
                saved, calls = saved + p * log2(n), calls - n
            if 2**height * (blocks + 1) - 1 <= 2**budget:
                bits[height, d] = DIGEST * d - saved
    return bits


@lru_cache(None)
class Layer:
    def __init__(self, kind, budget, hidden, rate):
        self.kind, self.budget, self.hidden, self.rate = kind, budget, hidden, rate
        self.kappa, self.arity = TARGET - budget, rate // DIGEST if hidden else 2

    def rounds(self, calls, ranks):
        bits = round_bits(calls, ranks, self.kappa)
        if not self.hidden:
            return bits
        return max(ceil(bits / self.rate),
                   sum(round_calls(min(calls * n, 2**25), self.kappa, self.rate) for n in ranks))

    def paths(self, kind, q, b):
        """[height][shape]: the price of the paths, for leaves of b bits or more."""
        return self.block_paths(kind, q, min(8, -(-int(b) // self.rate)))

    @lru_cache(None)
    def block_paths(self, kind, q, blocks):
        if not self.hidden:
            need = cost_tables(kind, 2, self.kappa, 2.0**31)[q]
            heights = np.arange(32).reshape(-1, *[1] * (need.ndim - 1))
            return sibling_bits(q, blocks, self.budget)[heights, need], need
        leaves = (2.0**self.budget + 1) // (min(blocks, 4) + 1 / (self.arity - 1))
        need = cost_tables(kind, self.arity, self.kappa, leaves)[q]
        return np.where(need <= MAX_COST[self.arity], need, inf), need

    def columns(self, q, b):
        return q * -(-b // self.rate) if self.hidden else q * b

    def rows(self, w, c, least_p, last_row=0):
        """Lemma E2, at the best p from least_p on: one more p is worth trying, which lowers t."""
        each = (self.kappa - 1) * (1 - 2.0**-19) if self.hidden else (self.kappa - 2) * (1 - 2.0**-18)
        t = (w - least_p - 1) // c
        bits = np.minimum(least_p + t * each, w - t * c + (t - 1) * each) - each * (not self.hidden)
        if self.hidden:
            return np.ceil(np.maximum(bits - CLAIM, last_row) / self.rate)
        return np.maximum(bits, last_row) - CLAIM


def cells(w):
    """The cells of the grid, from the last, which has no upper end."""
    return reversed(list(zip(range(len(GRID)), GRID, [*GRID[1:], w])))


def opening_a(layer, w):
    """Class A: the least price of paths, columns and rows for a table of w bits."""
    best = (inf,)
    for q in range(1, MAX_Q + 1):
        for i, a, above in cells(w):  # a <= (w - p - 1) / b < above
            if above <= q or layer.columns(q, (w - 1) // above) >= best[0]:
                break
            b = np.arange(max(1, (w - 1) // above), (w - 1) // a + 1)
            paths, need = layer.paths("A", q, b[0])
            h = int(paths[:, i].argmin())
            rest = layer.columns(q, b) + layer.rows(w, q * b, np.maximum(0, w - above * b))
            j = int(rest.argmin())
            best = min(best, (paths[h, i] + rest[j], f"q={q} B={b[j]} H={h} D={need[h, i]}"))
    return best


def opening_l(layer, w):
    """Class L: the same, with a last row of dimension d on symbols of omega bits."""
    best, beyond = (inf,), inf
    for q in sorted(range(1, MAX_Q + 1), key=lambda q: abs(q - 8)):
        d = np.arange(max(2, q), min(w // 32, GRID[-1]))
        b = -(-w // (d + 1))
        columns = layer.columns(q, b)
        for i, low, above in cells(w):
            cell = slice(max(0, low - d[0]), max(0, above - d[0]))
            if not len(d[cell]):
                continue
            row = d[cell, None] if layer.hidden else d[cell, None] - q
            rest = columns[cell, None] + layer.rows(w, q * b[cell, None], 0, row * OMEGAS)
            j, least_b = rest.argmin(axis=0), b[cell][-1]
            rest = rest.min(axis=0)
            if rest[0] >= best[0]:
                continue
            if q > L_MAX_Q or i >= len(L_GRID):  # the paths of class A bound those of class L
                paths, _ = layer.paths("A", q, least_b)
                beyond = min(beyond, beyond_table(layer, paths[:, max(0, i - 3)], rest))
                continue
            paths, need = layer.paths("L", q, least_b)
            paths = paths[:, i].copy()
            if not layer.hidden:  # the code has length 2^H
                heights = np.arange(32)[:, None]
                paths[2.0**heights - d[cell][-1] + 1 > 2.0**OMEGAS] = inf
            beyond = min(beyond, layer.paths("A", q, least_b)[0][:, max(0, i - 3)].min() + rest[-1])
            h, k = np.unravel_index((paths + rest).argmin(), paths.shape)
            best = min(best, (paths[h, k] + rest[k], f"q={q} d={d[cell][j[k]]} omega={OMEGAS[k]}"
                                                     f" H={h} D={need[h, i, k]}"))
    assert best[0] <= beyond, "a shape outside the tables could be cheaper"
    return best


def beyond_table(layer, paths, rest):
    """A code with symbols of omega bits has about 2^omega leaves at most."""
    reach = np.minimum(len(paths) - 1, np.ceil((OMEGAS + 1) / log2(layer.arity)).astype(int))
    return (np.minimum.accumulate(paths)[reach] + rest).min()


def least_price(kind, calls, schedules, budget, hidden=False, rate=RATE):
    layer, best = Layer(kind, budget, hidden, rate), (inf,)
    for bits, ranks in sorted(schedules, key=lambda s: abs(len(s[1]) - (2 if hidden else 5))):
        rounds, w = layer.rounds(calls, ranks), calls * bits
        view = 2 * (w * (layer.kappa - 2)) ** 0.5 - 4 * layer.kappa
        if rounds + view / (rate if hidden else 1) < best[0]:
            price, shape = (opening_a if kind == "A" else opening_l)(layer, w)
            assert hidden or price < w - MAX_Q  # so a < q, with no paths to count, is dearer
            best = min(best, (price + rounds, f"{bits} bits a call, depth {len(ranks)}, {shape}"))
    return best


def show(name, price):
    print(f"  {name:46}{price[0] / 8000:6.2f} kB  {price[1]}", flush=True)


def tower(name, kind, budget, rounds=24, input_bits=0, rate=RATE, first=150):
    """N* is the largest number of calls up to the first layer's with Out(N*) >= N*."""
    schedules, calls = keccak_schedules(rounds, input_bits), first
    while (handed := least_price(kind, calls, schedules, budget, True, rate))[0] < calls:
        calls = int(handed[0])
    show(f"class {kind}, {name}, N* = {calls}", least_price(kind, calls, schedules, budget, False, rate))
    print(f"  {'':46}  hidden   {handed[1]}")


if __name__ == "__main__":
    print("One layer")
    for kind in "AL":
        show(f"class {kind}, 1,530 BLAKE3 calls, budget 2^24", least_price(kind, 1530, blake3_schedules(), 24))
    for kind in "AL":
        show(f"class {kind}, 550 Keccak calls, budget 2^30", least_price(kind, 550, keccak_schedules(24, 0), 30))
    print("Towers on SHAKE128")
    for budget in (27, 30, 31):
        for kind in "AL":
            tower(f"budget 2^{budget}", kind, budget)
    print("Towers at budget 2^30, with one change")
    for kind in "AL":
        tower("twelve rounds", kind, 30, rounds=12)
    for kind in "AL":
        tower("inputs counted as 1,280 bits", kind, 30, input_bits=1280)
