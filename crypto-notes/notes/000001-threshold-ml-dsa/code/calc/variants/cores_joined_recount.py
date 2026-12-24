"""A second count, by roles, of the signers on cores on all seeds and on slots (proofs/cores-joined.md, Tables 3 and 4).

Run:  python3 cores_joined_recount.py   (about a minute on four cores)

Each entry is kB sent by the busiest party / kB received for a later signature, in batches of 32 attempts. The count follows the steps of the proof files
and gives each byte to a signer, an approver or a helper. It imports nothing from cores_joined_costs.py, the scripts under it or the crate, and it is
independent of them in part only. It reads the same file of matrices, and it takes the same rule for shared sums and the same formulas for Shows, products,
links, the split of top bits and the windows of part 2. So it tests who sends and receives each byte, and not the number of gates. Part 1 searches all
matrices on the grid of precisions of that script, and measures the hint test on drawn c t0. Part 2 takes the settings that the search of that script chose.
Helpers deal the share that is best. Even roles: links and panels are spread evenly, and approvers deal as much as signers.
Best roles: a link follows what its party deals, approvers deal before signers, and helpers may fill panels first.
"""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, erfc, exp, log2, pi, prod, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import poisson

Q, BETA, G1, G2, SIZE = 8380417, 196, 2**19, 261888, 32
MATRICES = [json.loads(line) for line in (Path(__file__).resolve().parent / "_cores_matrices.txt").read_text().splitlines()]
check = lambda name, holds: print(("ok   " if holds else "FAIL ") + name)


def columns(h):
    """Shows and products that add columns of h[i] bits modulo 2^n. The carry into the top column is one Show."""
    carry = shows = products = 0
    for i in range(len(h) - 1):
        t = h[i] + carry
        carry = (t > 1) * 1 if i == len(h) - 2 else t // 2
        shows, products = shows + carry, products + (max(t - 1, 0) if i == len(h) - 2 else carry)
    return shows, products


def chain(m):
    """Equal columns are summed first, and then shared pairs, greedily. Gives the shifts of the operands of inner adders and of lines."""
    inner = [[0] * c for _, c in m["cols"] if c > 1]
    rows = [{i: v[r] for i, (v, _) in enumerate(m["cols"]) if v[r]} for r in range(m["k"])]
    new = len(m["cols"])
    while True:
        seen = Counter()
        for row in rows:
            for a, b in combinations(sorted(row), 2):
                x, y = row[a], row[b]
                g = (2 if abs(x) == abs(y) == 2 else 1) * (1 if x > 0 else -1)
                seen[a, b, x // g, y // g] += 1
        if not seen or max(seen.values()) < 2:
            return inner, [[abs(v) - 1 for v in r.values()] for r in rows]
        (a, b, x, y), _ = max(seen.items(), key=lambda kv: (kv[1], kv[0]))
        for row in rows:
            if a in row and b in row and row[a] * y == row[b] * x:
                row[new] = row.pop(a) // x
                del row[b]
        inner.append([abs(x) - 1, abs(y) - 1])
        new += 1


class Matrix:
    """k lines from D dealers. With no matrix, f dealers and one public part give one line."""

    def __init__(s, m, f):
        s.k, s.D = (m["k"], m["dealers"]) if m else (1, f)
        s.inner, s.rows = chain(m) if m else ([], [[0] * (f + 1)])
        s.weights = [sum(abs(v[r]) * c for v, c in m["cols"]) for r in range(s.k)] if m else [f + 1]
        s.known = {}

    def gates(s, n, extra=0):
        """Shows and products for one output of n bits, with extra bits in each of the top three columns of a line."""
        if (n, extra) not in s.known:
            col = lambda ops, e: [sum(i >= x for x in ops) + e * (i >= n - 3) for i in range(n)]
            t = [columns(col(o, 0)) for o in s.inner] + [columns(col(o, extra)) for o in s.rows]
            s.known[n, extra] = sum(x[0] for x in t) / s.k, sum(x[1] for x in t) / s.k
        return s.known[n, extra]

    def lost(s, b, more):
        return [w * 2 ** (23 - b) + w - Q / 2**b + 1 + more for w in s.weights]


def draws(n, rng=np.random.default_rng(5)):
    out = np.zeros((n, 6, 256))
    for i in range(n):
        t0 = rng.integers(-4095, 4097, (6, 256))
        for place, sign in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)):
            moved = np.roll(t0, place, 1)
            moved[:, :place] *= -1
            out[i] += sign * moved
    return out.reshape(n, -1)


CT0 = draws(400)


@lru_cache(None)
def hints(deviation, reps=60):
    """The chance that the early count of hints passes, and that the true count passes too."""
    rng, early, both = np.random.default_rng(11), 0, 0
    for _ in range(reps):
        low, error = rng.uniform(-(G2 - 210), G2 - 210, CT0.shape), rng.normal(0, deviation, CT0.shape)
        a, b = ((np.abs(x) > G2).sum(1) <= 55 for x in (low + CT0, low + CT0 + error))
        early, both = early + a.sum(), both + (a & b).sum()
    return early / (reps * len(CT0)), both / (reps * len(CT0))


fewest = lambda n: next(l for l in range(1, 40) if 8**l > n)


def fold_cost(n, levels=0):
    """The least sum of 2b - 2 over falling block counts b up to 8 whose product passes n, on the given number of levels or on the fewest."""
    levels = max(levels, fewest(n))

    def go(i, p, top):
        if i == levels:
            return 0 if p > n else None
        found = [2 * b - 2 + x for b in range(2, top + 1) if p * b ** (levels - i) > n and (x := go(i + 1, p * b, b)) is not None]
        return min(found, default=None)
    return go(0, 1, 8)


def slip(T):
    """The chance that a sum of T unsent parts leaves three deviations (Irwin-Hall)."""
    x = T / 2 - 3 * sqrt(T / 12)
    return 0 if x <= 0 else 2 * sum((-1) ** k * comb(T, k) * (x - k) ** T for k in range(int(x) + 1)) / prod(range(1, T + 1))


def split(T, lost, first, last):
    """Least bits for a place that opens first times and is finished last times."""
    width = lambda r: min(1, (min(T, 6 * sqrt(T / 12)) * 2 ** (23 - r) + lost) / Q)
    return min(first * (r + width(r) * (23 - r)) + last * (1 - width(r)) * (23 - r) for r in range(2, 23))


link = lambda depth, element: depth * (depth + 1) * element + 89 * 9 / 8
GROUPS = {5: [(1,) * 5, (2, 2, 1), (3, 2)], 6: [(1,) * 6, (2, 2, 2), (3, 3)], 7: [(1,) * 7, (2, 2, 2, 1), (3, 2, 2), (4, 3)]}


def nunatak(M, f, slots, among, m, bp, b, r, r2, groups, stages, tops_first, even):
    T, flat = f + 1, slots > 1
    el = 32 if flat else 32.5
    low, high = m.lost(bp, 16 + 32 * BETA), m.lost(b, 16 * BETA)
    pw, pz = prod((1 - x / Q) ** (1536 / m.k) for x in low), prod((1 - x / Q) ** (1280 / m.k) for x in high)
    early, both = hints(round(((Q - 1) >> r) * sqrt((T + 4 ** (r - r2) - 1) / 12) / 250) * 250)
    A, stage, void, releases = 1 / (pw * both * pz), pw ** (1 / stages), T * 1536 / Q, early / both
    if tops_first:
        go = stage + (1 - stage) * slip(T)      # a failing block may slip through its band
        blocks, nonces = A * sum(go**i for i in range(stages)), A * go**stages
        last = nonces * (pz + (1 - pz) * slip(T))
        after = 192 * split(T, sum(low) / len(low), blocks / stages, last) + 160 * split(T, sum(high) / len(high), nonces, last)
    else:
        blocks, nonces = A * sum(stage**i for i in range(stages)), A * pw * early
        last, after = nonces, 192 * 23 * blocks / stages + 160 * 23 * nonces
    made = (A + 1) / (1 - void)
    cores, per = blocks / stages + made * void, made / SIZE
    after += 768 * (A + 1) + last * (T - 1) * (el + 32) + releases * 160 * ceil(log2(72 * T))
    after_in = 768 * (A + 1) + 192 * 23 * blocks / stages + 160 * 23 * nonces + last * (el + 32)
    keep, D = sum(2**g - 1 - g for g in groups), m.D / m.k
    (gc, pc), (gn, pn), (ga, pa) = m.gates(bp + 4), m.gates(b + 3, T), columns([f + 3] + [f + 2] * 3)
    kept = 192 * cores * (gc + keep) + 160 * nonces * gn + 192 * made * (ga + len(groups) - 1)      # one bit a gate
    opened = 160 * 3 * nonces
    cap = (192 * cores * 26 + 160 * nonces * 25) / m.k                                              # the most that one dealer deals
    deal = cap * m.D
    leaves = (1536 * cores + 1280 * nonces) * 23 * D / per
    products = (1536 * cores * (pc + keep + 3 * D) + 1280 * nonces * (pn + 2 * D) + 1536 * made * (pa + len(groups) - 1)) / per
    fixed = 64 + 32 * (M - 1) + (M - 1) * (el + 32)
    fold = 0 if flat else fold_cost(int(products + 20 * M)) * el
    tags = made * T * (el + 32)                 # from each member of a panel of 2f + 1
    Ts = among or T
    H, P, share = M - Ts, Ts - T, T / Ts        # helpers, approvers that do not sign in a batch, a party's share of turns
    own_steps = 192 * r * made + after
    approval = 32 * T * (1 + (A - 1) / SIZE) if among else 0
    common = (kept + opened) / slots + per * fixed if flat else kept * (2 * f + 1) / M + per * (fixed + fold * (2 * f + 1) / M)
    small = per * (2 if flat else 3) * el + (0 if flat else opened)      # from each member of a panel of f + 1
    filled = lambda n: (min(1, n / H) if H else 0, min(1, max(n - H, 0) / P) if P else 0, max(n - H - P, 0) / T)
    spread = lambda n: (n / M,) * 3
    tree = lambda part: link(ceil(log2(leaves * part + 594)), el)
    links = (lambda d, n: tree(1 / M) if n else 0) if even else (lambda d, n: tree(d / n / deal) if n and d > 1e-9 and d / n / deal >= 1e-9 else 0)
    found = []
    for i in range(21):
        dh = min(deal, H * cap) * (1 - i / 20)
        rest = deal - dh
        if rest > Ts * cap + 1e-9:
            continue
        dp = rest * P / Ts if even else min(rest, P * cap)
        ds = rest - dp
        for panel in (spread,) if even else (filled, spread):
            wide, narrow = panel(2 * f + 1), panel(f + 1)
            load = lambda j, d, n: common + d / n + per * links(d, n) + tags * wide[j] + small * narrow[j]
            helper = load(0, dh, H) if H else 0
            signer = share * (load(2, ds, T) + own_steps) + ((1 - share) * (load(1, dp, P) + approval) if P else 0)
            all_links = H * links(dh, H) + P * links(dp, P) + T * links(ds, T)
            own = share * (ds / T + per * links(ds, T)) + ((1 - share) * (dp / P + per * links(dp, P)) if P else 0)
            down = (kept + opened + deal - own + 192 * r2 * made + share * (after_in + made * (el + 32))
                    + per * (64 * (M - 1) + 32 + all_links + fold + 4 * el + 32))
            found.append((max(signer, helper) / 1e3, down / 1e3))
    return min(found, key=lambda x: x[0])


def search(job):
    (M, f, slots, among), even = job
    matrices = [Matrix(None, f)] + [Matrix(m, f) for m in MATRICES if m["f"] == f and m["dealers"] <= M]
    grid = [(m, bp, b, r, r2, g) for m in matrices for bp in range(16, 20) for b in range(18, 21)
            for r, r2 in ((10, 9), (10, 10), (11, 9), (11, 10), (11, 11)) if r > 10 or f + 1 <= 8 for g in GROUPS[r2 - 4]]
    return [min((nunatak(M, f, slots, among, *x, stages, tops, even) for x in grid), key=lambda v: v[0]) for stages, tops in ((1, 0), (3, 0), (6, 0), (3, 1))]


def plain_rates(T, m, b, bp, b2, W, I, W2, I2):
    R, R2 = T * (W - 1) + W * (I - 1), T * (W2 - 1) + W2 * (I2 - 1)
    cut = lambda w, bits: w * (2 ** (23 - bits) + 1) - Q / 2**bits + 2
    grid, mask, n, s = Q / 2**b2, 16 * R2 + 15 * T + 8, 400, 16550      # s: the deviation of c t0
    over = lambda e: s * (exp(-e * e / 2 / s / s) / sqrt(2 * pi) - e / s * erfc(e / s / sqrt(2)) / 2)
    low = high = mean = 0.0
    for w in m.weights:
        lost = [(max(cut(w, bp) / 2 + x * grid, mask / 2), max(cut(w, bp) / 2 - x * grid, mask / 2)) for x in ((i + .5) / n - .5 for i in range(n))]
        low += sum(32 * BETA + a + z for a, z in lost) / n / m.k
        mean += sum(1536 * 16 * (over(BETA + (a - mask / 2) / 16) + over(BETA + (z - mask / 2) / 16)) / (Q - 32 * BETA - a - z) for a, z in lost[::20]) / m.k / (n // 20)
        high += max(16 * BETA + cut(w, b), Q - 16 * (G1 - BETA - 1) + 8 * R + 7 * T + 6) / m.k
    return (1 - low / Q) ** 1536, poisson.cdf(55, mean), (1 - high / Q) ** 1280


def joint(I):
    """Values sent modulo q for a joint part on 2^a 3^b values: one for each bit and two for each trit."""
    return next(a + 2 * b for a in range(9) for b in range(9) if 2**a * 3**b == I)


def plain(M, f, slots, among, b, bp, b2, shape, W, I, W2, I2, tops_first):
    """The form with the hash left alone, in three stages, with digits in groups of two."""
    T, flat = f + 1, slots > 1
    m = Matrix(next((x for x in MATRICES if (x["f"], x["k"], x["dealers"], x["weight"]) == (f, *shape)), None) if shape else None, f)
    D, el = m.D / m.k, 32 if flat else 32.5
    pre, low = b2 // 2, (b2 + 1) // 2 - 1
    (sc, pc), (sn, pn), (st, pt) = m.gates(bp + 4), m.gates(b + 3, T), columns([T + 2] + [T + 1] * 3)
    pw, ph, pz = plain_rates(T, m, b, bp, b2, W, I, W2, I2)
    A = 1 / (pw * ph * pz)
    made, cores, nonces, release = A + 1, A * sum(pw ** (i / 3) for i in range(3)) / 3, 1 / pz, 160 * (23 if I > 1 else ceil(log2(8 * T * W)))
    after = made * 768 + cores * 4416 + nonces * 3680 + nonces * (el + 32) * (T - 1) + release
    if tops_first:
        go = pw ** (1 / 3) + (1 - pw ** (1 / 3)) * slip(T)
        cores, nonces = A * sum(go**i for i in range(3)) / 3, A * go**3
        last = nonces * (pz + (1 - pz) * slip(T))
        after = (made * 768 + 192 * split(T, Q * (1 - pw ** (1 / 1536)) + Q / 2**b2, cores, last) + 160 * split(T, Q * (1 - pz ** (1 / 1280)), nonces, last)
                 + last * (el + 32) * (T - 1) + release)
    per, Ts = made / SIZE, among or T
    twos = lambda w: (w & -w).bit_length() - 1
    odd = lambda w: ceil(log2(w >> twos(w)))      # bits of a mask that the signer inputs; the others are random bits
    panel, line = (1 / slots, 1 / slots) if flat else ((2 * f + 1) / M, (f + 1) / M)
    shows, opened = cores * 1536 * (sc + pre) + made * 1536 * (low + st) + nonces * 1280 * sn, nonces * 1280 * 3
    residues = made * (1280 * joint(I) + 1536 * joint(I2))
    deal, masks, difference = D * (cores * 1536 * 26 + nonces * 1280 * 25) / 8, made * (1280 * odd(W) + 1536 * odd(W2)) / 8, made * 1536 * 23 / 8
    own_steps = (masks + difference + after) * T / Ts + (32 * T * (1 + (A - 1) / SIZE) * (1 - T / Ts) if among else 0)
    H = M - Ts
    helper = min(deal / m.D, deal / H, (deal + Ts * own_steps) / M) if H else 0      # helpers deal what distinct columns allow, unless they become the busiest
    signer = (deal - H * helper) / Ts
    leaves = lambda part: 23 * D * (cores * 1536 + nonces * 1280) / per * part / deal
    depth = lambda n: ceil(log2(n + 594))
    dS = depth(SIZE * (1280 * (odd(W) + twos(W) + 3) + 1536 * (odd(W2) + twos(W2) + 4)) + leaves(signer))
    dA, dH = depth(leaves(signer)) if signer else 0, depth(leaves(helper)) if helper else 0
    lS, lA, lH = link(dS, el), link(dA, el) * (dA > 0), link(dH, el) * (dH > 0)
    my_link, all_links = lS * T / Ts + lA * (1 - T / Ts), T * lS + (Ts - T) * lA + H * lH
    fold = last_value = 0
    if not flat:
        products = (cores * 1536 * (pc + pre + 3 + 3 * D) + made * 1536 * (low + pt) + nonces * 1280 * (pn + 2 * D)) / per
        main = int(products) + T * dS + (M - T) * dH
        fold = el * fold_cost(main) + (32 * fold_cost(int(residues / per), fewest(main)) if residues else 0)      # both folds run on the same levels
        last_value = el + 32 * bool(residues)
    fixed = 64 + 32 * (M - 1) + my_link + (2 * el + last_value) * (f + 1) / M + fold * (2 * f + 1) / M + (el + 32) * (M - 1)
    sent = (shows * panel + opened * line + residues * 23 * panel) / 8 + own_steps + signer + made * T * (el + 32) * (2 * f + 1) / M + fixed * per
    if flat:      # bundles that are not full
        empty = lambda n: ceil(ceil(n / m.k) / slots) * slots * m.k / n - 1
        sent += ((cores * (sc + pre) + made * (low + st)) * 1536 * empty(1536) + nonces * 1280 * (sn + 3) * empty(1280)) * panel / 8
    down = ((shows + opened + residues * 23) / 8 + deal - signer + masks * (T - T / Ts) + difference + made * (el + 32) * T / Ts
            + (made * 768 + cores * 4416 + nonces * 3680 + nonces * (el + 32) + (32 * (Ts - T) * made if among else 0)) * T / Ts
            + per * (64 * (M - 1) + 32 + all_links - my_link + 3 * el + fold + last_value + 32))
    return sent / 1e3, down / 1e3


name = lambda M, f, slots, among: f"   {f} corrupt among {M}, {f'{slots} slots' if slots > 1 else 'all seeds'}, {'turns' if among else 'fixed'}"
show = lambda xs: " | ".join(["%.1f/%.0f" % x for x in xs[:-1]] + ["%.1f" % xs[-1][0]])      # bytes received are not counted again for top bits first
ROWS = [(2 * f + 1, f, 1, None) for f in (2, 4, 6, 8, 12)] + [(M, f, k, a) for M, f, k in ((7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9)) for a in (None, 2 * f + 1)]
PLAIN = (  # b, b', b'', the matrix (lines, dealers, weight), and widths and joint parts of the two masks
    (19, 15, 14, None, 288, 1, 18, 1), (20, 15, 13, (3, 9, 5), 180, 1, 27, 1), (20, 15, 13, (4, 13, 7), 126, 1, 18, 2), (20, 16, 14, (4, 17, 9), 72, 4, 9, 2),
    (20, 16, 14, (5, 25, 14), 63, 2, 9, 4), (20, 15, 14, (2, 4, 3), 288, 1, 18, 1), (19, 15, 14, None, 288, 1, 18, 1), (20, 15, 14, (2, 6, 4), 144, 2, 18, 1),
    (20, 15, 13, None, 180, 1, 27, 1), (20, 16, 14, (3, 9, 5), 144, 2, 9, 2), (20, 15, 14, None, 144, 2, 18, 1), (20, 18, 16, (6, 21, 12), 72, 4, 2, 9),
    (20, 18, 15, (6, 21, 12), 72, 4, 3, 6))

if __name__ == "__main__":
    check("three numbers of four bits take 1 + 2 + 1 Shows and 1 + 2 + 4 products", columns([3] * 4) == (4, 7))
    check("control: a ripple for each addition takes more Shows", 2 * columns([2] * 4)[0] > columns([3] * 4)[0])
    check("500 products fold in three blocks of eight, at 42 elements, and 600 in four blocks of five, at 32", (fold_cost(500), fold_cost(600)) == (3 * 14, 4 * 8))
    print("1. Nunatak on cores: one stage | three stages | six stages | three stages with top bits first")
    jobs = [(row, even) for row in ROWS for even in (True, False)]
    with Pool() as pool:
        for (row, even), got in zip(jobs, pool.map(search, jobs, 1)):
            print(f"{name(*row)}, {'even' if even else 'best'} roles | {show(got)}")
    print("2. The hash left alone: three stages | three stages with top bits first")
    for row, setting in zip(ROWS, PLAIN):
        print(f"{name(*row)} | {show([plain(*row, *setting, tops) for tops in (0, 1)])}")
