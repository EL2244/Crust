#!/usr/bin/env python3
# search.py: short shapes for a terminal, under prices for the prover's and the verifier's time.
#
# usage: search.py calls words rows products [name=value ..]
#   calls, words, rows, products   the program, as its compiler prints them (words are its hints)
#   hidden=pp   one letter for each hidden layer: p for plain one-block calls, f for the framed sponge, s for seeds.
#               A hidden Keccak layer has constant tags if the layer below it is plain
#   rounds=24   rounds of Keccak, 24 or 12
#   bits=132    bits asked of every round
#   P=100       bytes that one second of the prover's time is worth; a list gives one search for each value
#   V=10        bytes that one millisecond of the verifier's time is worth
#   mask=1      mask the program layer; without a mask it takes the staggered test
#   jb=4        positional heights at the bottom of the sorted tree
#   exports=0   bytes sent beside the layers
#   top=28      log2 of the largest number of columns in the last layer
#   search=14   log2 of the longest search for an unsent nonce that the verifier may be given (the shape's V)
#   beam=3      choices followed up in each layer
#   out=PATH    write the shape (PATH.i for a list of prices)
#
# The search minimizes bytes + P * (prover's seconds) + V * (verifier's milliseconds), from the last layer down.
# For each layer it tabulates the least cost as a function of the number of Keccak calls that it proves. Sample
# lengths come from a table of exact values, interpolated in k. The chosen layers are then fixed one by one with
# exact sample lengths, and model.py gives the result. bounds/round_errors.py and the loader certify it.
import functools
import itertools
import math
import os
import pickle
import subprocess
import sys
from collections import Counter
from math import ceil, gcd, log2

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../shared/terminal-common'))
import model
from list_test import irr
from model import blocks, nonce, threshold

model.TRIALS = 3000
model.load_costs(os.path.join(HERE, 'costs.txt'))
C = model.COST
SPARE = log2(16 / 15) + 1e-3  # every round is held to 15/16 of its target
PIN = 17  # bits ground at the sample and at the first projection
RATIOS = [1.22 + .03 * i for i in range(20)] + [1.85, 1.95, 2.1, 2.3]
QUANTILES = (.98, .8, .6, .4, .25, .15, .08, .04)
BIG = 1e18


# ---- sample lengths
class Samples:
    def __init__(self):
        self.path = os.environ.get('CACHE', os.path.join(HERE, '../bin/samples.cache'))
        self.tool = os.path.join(HERE, '../bin/sample-length')
        self.known = pickle.load(open(self.path, 'rb')) if os.path.exists(self.path) else {}

    def ask(self, queries):
        new = sorted({q for q in queries if q not in self.known}, key=lambda q: -q[0] * q[2])
        if new:
            text = '\n'.join(' '.join(map(str, q)) for q in new)
            out = subprocess.run([self.tool], input=text, text=True, capture_output=True, check=True).stdout
            for q, line in zip(new, out.splitlines(), strict=True):
                t, t0, l0, l2 = line.split()
                self.known[q] = (int(t), int(t0), l0, l2)
            if os.path.exists(self.path):  # several searches may share the file
                self.known = {**pickle.load(open(self.path, 'rb')), **self.known}
            pickle.dump(self.known, open(f'{self.path}.{os.getpid()}', 'wb'))
            os.replace(f'{self.path}.{os.getpid()}', self.path)
        return [self.known[q] for q in queries]


SAMPLES = Samples()


def gamma_bits(lam, sp, n, L, D):
    "Bits ground at the last projection."
    return max(PIN, round(lam + SPARE - L * D + n / 2**L / math.log(2) + 1, 2)) if sp else PIN


def query(lam, sp, n, k, a, L, D, kappa, step=1):
    return (sp, n, k, a, L, D, kappa, round(lam + SPARE - PIN, 4),
            round(lam + SPARE - gamma_bits(lam, sp, n, L, D), 4), step)


def grid_queries(lam, sp, n, L, D, grid):
    "The table is made for 132 bits, and serves as the estimate for 128 too. Ratios out of use map to a = k."
    use = lambda k, x: not sp or k < 700 or 1.3 < x < 1.66
    bits = 132 if L * D >= 113 else lam
    return [query(bits, sp, n, k, round(k * x) if use(k, x) else k, L, D, max(2, round(math.sqrt(2 * k / D))),
                  1 + k // 200) for k in grid for x in RATIOS]


def sample_table(lam, sp, n, L, D, grid, ks):
    "Estimated t for each k in ks and each ratio a / k; infinite where a neighbour on the grid has no sample."
    t = np.array([x[0] or np.inf for x in SAMPLES.ask(grid_queries(lam, sp, n, L, D, grid))]).reshape(len(grid), -1)
    grid = np.array(grid)
    i = np.clip(np.searchsorted(grid, ks) - 1, 0, len(grid) - 2)
    w = ((ks - grid[i]) / (grid[i + 1] - grid[i]))[:, None]
    with np.errstate(invalid='ignore'):
        return np.nan_to_num((1 - w) * t[i] + w * t[i + 1], nan=np.inf, posinf=np.inf)


@functools.lru_cache(None)
def modulus(degree):
    "Taps of an irreducible trinomial or pentanomial over GF(2)."
    for a in range(1, min(40, (degree + 1) // 2)):
        if irr(degree, [a]):
            return str(a)
    for a in range(3, degree // 2):
        for b in range(2, a):
            for c in range(1, b):
                if irr(degree, [a, b, c]):
                    return f'{a},{b},{c}'


def query_error(n, a, q):
    return sum(np.log2((a - 1. - j) / (n - j)) for j in range(q))


def runs(xs):
    return ','.join(f'{a}x{n}' if n > 1 else str(a) for a, n in ((a, len(list(g))) for a, g in itertools.groupby(xs)))


def np_blocks(bits, chained, sponge):
    by = np.ceil(bits / 8)
    return (by + 173 + 32 * chained) // 167 if sponge else np.maximum(1, np.ceil((by - (0 if chained else 32)) / 128))


class Search:
    def __init__(self, program, o):
        self.calls, self.words, self.rows, self.products = program
        self.o, self.lam, self.R, self.nl = o, o['bits'], o['rounds'], len(o['hidden']) + 1
        self.mp = 8 * o['P'] + 1e-9  # bits for a second of the prover
        self.mv = 8000 * o['V'] + self.mp  # the prover also verifies
        self.keccak = C['P.keccak'] * self.R / 24
        self.kgrind = C['P.kgrind'] * self.R / 24
        self.V = min(range(9, o['search'] + 1), key=lambda v: self.mv * C['V.grind'] * 2 ** (v - 1) - v)
        self.dz = min(range(8, 19), key=lambda z: self.mp * self.kgrind * 2**z - z)
        self.vg = min(range(8, 25), key=lambda z: self.mp * self.kgrind * 2**z - z)

    def mode(self, i):
        "Framed sponge, seeds, constant tags of layer i, and the nonce bits that its messages carry."
        h = self.o['hidden'] + '-'
        tags = lambda j: 0 < j < self.nl - 1 and h[j - 1] == 'p'
        return h[i] == 'f', h[i] == 's', tags(i), 24 * tags(i + 1)

    @functools.lru_cache(None)
    def round(self, field, bad):
        b, p, v = nonce(threshold(self.lam, field, bad), self.V)
        return b + self.mp * C['P.grind'] * p + self.mv * C['V.grind'] * v

    def ground(self, g, p_ok=1.):
        "Cost of a round ground by g bits whose nonce must also meet a cap."
        b = np.maximum(0, g - np.log2(p_ok) - self.V + 1.5)
        return b + self.mp * C['P.grind'] * 2.0**g / p_ok + self.mv * C['V.grind'] * np.minimum(2.0**g, 2 ** (self.V - 1))

    def digest(self):
        return 256 - self.dz + self.mp * self.kgrind * 2**self.dz

    def message(self, i, price, count, field, roots, bad, clear=False):
        "Cost and Keccak calls of a message of count elements and of the challenge after it."
        sponge, seeds, _, hn = self.mode(i)
        if seeds:
            total = self.lam + (roots - 1).bit_length()
            sg = min(field, total - self.vg)
            if total - sg > 28:
                return BIG, 0
            n = blocks(count * field, True, False)
            return sg + clear * count * field + self.mp * self.kgrind * 2.0 ** (total - sg) + price * n, n
        if i == self.nl - 1 or clear or count <= 3:
            return count * field + self.round(field, bad), 0
        n = blocks(count * field + hn, False, sponge)
        return self.digest() + self.round(field, bad) + price * n, n

    @functools.lru_cache(None)
    def frobenius(self, i, price, field):
        "The cheapest arities for the rounds S on a field."
        best = {1: (0, 0, [])}
        for T in range(2, field + 1):
            options = []
            for a in range(2, T + 1):
                h = ceil(T / a)
                if ceil(T / h) == a:
                    c, n = self.message(i, price, a - 1, field, a - 1, 1)
                    options.append((c + best[h][0], n + best[h][1], [a] + best[h][2]))
            best[T] = min(options)
        return best[field]

    @functools.lru_cache(None)
    def folds(self, i, price, s, tail, top=1 << 15):
        "For every length m: the cost and calls of the cheapest rounds H and T, and the first arity."
        arities = (2, 3, 4) if i == self.nl - 1 else range(2, 33)
        cost, calls, first = np.zeros(top), np.zeros(top), np.zeros(top, int)
        for m in range(1, tail + 1):
            cost[m], calls[m] = self.message(i, price, m, s, m, 1, True)
        price_of = {a: self.message(i, price, 2 * a - 2, s, 2 * a - 2, 2 * a - 2) for a in range(2, 33)}
        lo = tail + 1
        while lo < top:  # all lengths up to 2 lo - 2 fold to lengths below lo
            m = np.arange(lo, min(top, 2 * lo - 1))
            c = np.full(len(m), BIG)
            for a in arities:
                h = -(-m // a)
                b = -(-m // h)
                x = np.array([price_of[y][0] for y in range(2, 33)])[b - 2] + cost[h]
                better = x < c
                c[better] = x[better]
                calls[m[better]] = (np.array([price_of[y][1] for y in range(2, 33)])[b - 2] + calls[h])[better]
                first[m[better]] = a
            cost[m] = c
            lo = m[-1] + 1
        return cost, calls, first

    def schedules(self, i):
        if i == self.nl - 1:
            return {24: ['4,8,4,8', '3,5,3,5,3,5', '2,4,2,4,2,4,2,4'], 12: ['2,4,2,4', '4,8', '1,3,1,3,1,3']}[self.R]
        return [','.join(['1,2'] * (self.R // 3))]

    def unit_choices(self, i):
        if i == self.nl - 1:
            return [(1,), (2,), (3,), (2, 2), (3, 2), (2, 2, 2), (3, 3), (3, 2, 2), (2, 2, 2, 2)]
        return [(1,), (2,), (3,), (4,), (6,), (8,), (12,), (16,), (4, 4), (6, 4), (8, 4)]

    def keccak_fronts(self, i, price, N, s, kap):
        "For each schedule and choice of units: cost, calls, committed symbols and the shape's fields."
        out = []
        frob = self.frobenius(i, price, s)
        for sch in self.schedules(i):
            for ua in self.unit_choices(i):
                units = math.prod(ua)
                ups = {1} | {u for u in itertools.accumulate(ua, lambda x, y: x * y) if kap // u >= 8}
                per = ceil(N / units)
                p = {'sch': sch, 's': s, 'ua': runs(ua), 'up': 1}
                base = np.array(model.keccak_table(N, p, kap)[3])
                depth = len(base)
                lanes = np.array(model.keccak_table(N, {**p, 's': 8}, kap)[3])  # eight times the lanes
                step = np.array(model.keccak_table(N, {**p, 's': 8, 'm31': 1}, kap)[3]) - lanes
                m31 = np.arange(per + 1)
                ns = 8 * -(-((lanes[None, :] + m31[:, None] * step[None, :]) // 8) // (s // 8))
                if ns.max() >= 1 << 15:
                    continue
                cost = calls = 0
                for a in ua:
                    for e, times in ((2, 1), (3, depth)):
                        if a > 1:
                            c, n = self.message(i, price, e * (a - 1), s, e * (a - 1), e * (a - 1))
                            cost, calls = cost + times * c, calls + times * n
                cost, calls = cost + depth * frob[0] + self.round(s, 2), calls + depth * frob[1]
                best = None
                for tail in range(1, 7):
                    c, n, first = self.folds(i, price, s, tail)
                    total = c[ns].sum(axis=1)
                    j = int(total.argmin())
                    if best is None or total[j] < best[0]:
                        best = total[j], n[ns[j]].sum(), tail, j, first
                c, n, tail, j, first = best
                gates = ns[j].sum() * units
                cost += c + self.mp * gates * (C['P.gates'] + C['P.units'] * sum(a - 1 for a in ua))
                cost += self.mv * (C['V.gates'] * ns[j].sum() + C['V.calls'] * N)
                parts = []
                for m in ns[j]:
                    x = []
                    while m > tail:
                        x.append(int(first[m]))
                        m = -(-m // first[m])
                    parts.append(runs(x or [2]))
                period = next(w for w in range(1, depth + 1) if all(parts[d] == parts[d % w] for d in range(depth)))
                for up in ups:
                    f = {'sch': sch, 'ua': runs(ua), 'up': up, 's': s, 'fa': runs(frob[2]),
                         'pa': '/'.join(parts[:period]), 'tail': tail, 'm31': j}
                    W = model.keccak_table(N, f, kap)[0]
                    v = self.mv * C['V.symbols'] * per * (sch.count(',') + 1) // 2 * units // up
                    if len(f['pa']) < 100:
                        out.append((cost + v, calls + n, W // kap, f))
        return out

    def program_fronts(self, price, kap):
        "The cheapest grids of the program layer, with cost, calls, committed symbols and the shape's fields."
        def digit(a):
            if self.mode(0)[1]:
                return self.message(0, price, 3 * a - 3, 128, 3 * a - 3, 3 * a - 3)
            return self.message(0, price, max(4, 3 * a - 3), 128, 3 * a - 3, 3 * a - 3)
        of = {a: digit(a) for a in range(2, 61)}
        zk, best = self.o['mask'], {}
        blocks_ = [x for n in (2, 3, 4, 5) for x in itertools.combinations_with_replacement(range(2, 61 if n < 3 else 20), n)
                   if self.calls <= math.prod(x) <= 1.12 * self.calls]
        places = [x for n in (2, 3, 4) for x in itertools.combinations_with_replacement(range(2, 40 if n < 3 else 17), n)
                  if 448 < math.prod(x) < 640]
        cost_b = sorted((sum(of[a][0] for a in x), x) for x in blocks_)[:60]
        for ai in places:
            ca = sum(of[a][0] for a in ai) + self.mp * C['P.grid'] * math.prod(ai) * self.calls * ai[0]
            for cb, ab in cost_b:
                if (math.prod(ai) - 448) * math.prod(ab) > self.products:
                    pads = zk * (64 + sum(3 * a - 3 for a in ai + ab))
                    nw = 124 + 2 * ceil((self.words + pads) / self.calls)
                    if nw not in best or ca + cb < best[nw][0]:
                        best[nw] = ca + cb, ai, ab
        ring = self.frobenius(0, price, kap)
        out = []
        for nw, (c, ai, ab) in best.items():
            deg = 3 * math.prod(ab) + self.rows + 128
            c62, n62 = self.message(0, price, 62, 128, 93, 93)
            c2, n2 = self.message(0, price, 2, 128, 3 << (128 - kap), 2, True)
            c += c62 + c2 + self.round(128, deg) + (0 if self.mode(0)[1] else self.round(kap, 2) - self.round(128, 2))
            n = n62 + n2 + sum(of[a][1] for a in ai + ab)
            symbols = self.calls * ceil(64 * nw / kap) + zk * sum(a - 1 for a in ring[2])
            out.append((c, n, symbols, {'nw': nw, 'ai': runs(ai), 'ab': runs(ab), 'deg': deg}))
        return out

    # ---- commitments
    def codes(self, i):
        "The fields and lengths (L, D, trees, height) to try, and the grid of dimensions."
        if i == self.nl - 1:
            grid = [100, 125, 155, 190, 235, 290, 360, 450, 560]
            sizes = [(m, h) for h in range(18, self.o['top'] - 1) for m in (4, 6) if m << h <= 1 << self.o['top']]
            fields = [(23, 5), (24, 5), (25, 5), (26, 4), (27, 4), (28, 4), (29, 4), (30, 4), (31, 4)]
            return grid, [(L, D, m, h) for m, h in sizes for L, D in fields
                          if 2 ** (L - 5) < m << h <= 2**L and L * D >= self.lam - 27]
        grid = [1000, 1400, 2000, 2800] if i == 0 else [280, 380, 520, 700, 1000, 1400]
        sizes = [(5, 7), (8, 7), (2, 8), (3, 8), (5, 8), (8, 8), (2, 9), (3, 9), (5, 9), (8, 9)]
        fields = [(19, 6), (20, 6), (21, 6), (23, 5), (24, 5)]
        return grid, [(L, D, m, h) for m, h in sizes for L, D in fields
                      if 2 ** (L - 3.5) < m * 5**h <= 2**L and L * D >= self.lam - 19]

    def staggered(self, i):
        return int(i > 0 or not self.o['mask'])

    def prepare(self):
        qs = []
        for i in range(self.nl):
            grid, codes = self.codes(i)
            for L, D, m, h in codes:
                qs += grid_queries(self.lam, self.staggered(i), m * (2 if i == self.nl - 1 else 5) ** h, L, D, grid)
        SAMPLES.ask(qs)

    @functools.lru_cache(None)
    def tree(self, m, h, q):
        "The sorted tree's best ground nodes: cost, mean bits, deviations from the mean, and fields."
        n, jb = m << h, self.o['jb']
        plain = model.path_bits(m, h, q, 1, jb, 0, 0)
        best = None
        for gw in range(12, 29):
            for gv in range(4, 15):
                c = 0
                for y in range(jb + 1, h + 1):
                    z, cnt = model.zero_bits(n, y, jb, gw, gv), n >> y
                    live = cnt * -math.expm1(q * math.log1p(-1 / cnt))
                    alone = cnt * math.exp(q * math.log1p(-1 / cnt)) if y == h else \
                        cnt * (math.exp(q * math.log1p(-1 / cnt)) - math.exp(q * math.log1p(-2 / cnt)))
                    c += -z * alone + self.mp * C['P.ground'] * ((cnt << z) - cnt) + self.mv * C['V.grind'] * live * (1 << z) * (z > 0)
                if best is None or c < best[0]:
                    best = c, gw, gv
        return best[0] + plain.mean() + model.position_bits(n, q), plain - plain.mean(), best[1:]

    @functools.lru_cache(None)
    def commitment(self, i, price, L, D, m, h):
        "For each (k, q): the cost and calls that do not depend on the number of rows, with the best a and cap."
        last, sp, zk = i == self.nl - 1, self.staggered(i), int(i == 0 and self.o['mask'])
        sponge, seeds, _, hn = self.mode(i)
        grid, kap = self.codes(i)[0], L * D
        n = m * (2 if last else 5) ** h
        ring = self.frobenius(i, price, kap)
        fixed = ring[0] + (1 + sp) * self.ground(PIN) + self.ground(gamma_bits(self.lam, sp, n, L, D))
        out = []
        for q in (range(5, 11) if last else range(6, 19)):
            best = {}
            for k1 in range(D * (1 + zk), 130, D):
                fold = self.message(i, price, ceil((2 * k1 - 1 + zk) * L / kap), kap, 2 * k1 + D, 2 * k1 + D)
                for k2 in range(max(2, zk * (q + 3), 0 if last else ceil(24 / D)), 70):
                    k = k1 * k2 + zk * (q + 1)
                    if grid[0] <= k <= grid[-1]:
                        if last:
                            c = (L * (2 * k1 - 1 - D + (k2 - 1) * D) + self.round(kap, 2 * k1 + D), 0)
                        else:
                            b = blocks(k2 * D * L + hn, seeds, sponge)
                            c = (max(fold[0], self.digest() * (not seeds)) + self.digest() + price * b, max(1, fold[1]) + b)
                        if k not in best or c < best[k][0]:
                            best[k] = c, k1, k2
            ks = np.array(sorted(best))
            c0 = np.array([best[k][0][0] for k in ks])
            keep = c0 <= np.array([c0[(ks >= k) & (ks <= k * 1.06)].min() for k in ks]) + 150
            ks, c0 = ks[keep], c0[keep]
            n0 = np.array([best[k][0][1] for k in ks])
            t = sample_table(self.lam, sp, n, L, D, grid, ks) + (1 if last else D)
            a = np.round(ks[:, None] * np.array(RATIOS)[None, :])
            g = np.maximum(self.V, self.lam + SPARE + query_error(n, a, q))
            t[g > 40] = np.inf
            if zk:
                t[t - 2 > (ks - q - 1)[:, None]] = np.inf
            if last:
                base, dev, tree = self.tree(m, h, q)
                caps = [(p, np.quantile(dev, p)) for p in QUANTILES]
                per_cap = [(p, base + dev[dev <= x].mean(), 0, x) for p, x in caps]
                rows_cost, rows_calls = L * (t + 2 * (ks - 1 - q)[:, None]), 0 * a
            else:
                s = model.node_counts(m, h, q)
                per_cap = [((s <= x).mean(), price * x, x, x) for x in sorted({int(np.quantile(s, p)) for p in QUANTILES})]
                z = 2 * np_blocks((ks - 1) * L + hn, 0, sponge) if sp else np_blocks(2 * (ks - 1) * L + hn, 0, sponge)
                rows_calls = np_blocks(np.minimum(t, 1e6) * L + hn, 0, sponge) + z[:, None] + blocks(256 * m + hn * (1 - zk), 0, sponge)
                rows_cost = price * rows_calls + (2 + sp) * self.digest() + (256 if zk else self.digest())
                rows_cost[np.isinf(t)] = np.inf
                tree = None
            reopen = self.mp * (5 * C['P.leaf'] + C['P.node'] + 150 * C['P.encode']) * q * 256 * last
            total = np.stack([rows_cost + c + self.ground(g, p) + reopen / p for p, c, _, _ in per_cap], axis=2)
            flat = total.reshape(len(ks), -1)
            j = flat.argmin(axis=1)
            ja, jc = j // len(per_cap), j % len(per_cap)
            r = np.arange(len(ks))
            out.append(dict(q=q, k=ks, k1=np.array([best[k][1] for k in ks]), cost=flat[r, j] + c0 + fixed,
                            calls=rows_calls[r, ja] + n0 + np.array([x[2] for x in per_cap])[jc] + ring[1],
                            a=a[r, ja], t=t[r, ja], p=np.array([x[0] for x in per_cap])[jc],
                            cap=np.array([x[3] for x in per_cap])[jc], tree=tree))
        return out, ring[2]

    def commit(self, i, price, code, symbols):
        "The cheapest commitment in this code for a table of so many symbols."
        L, D, m, h = code
        last, zk, sponge = i == self.nl - 1, int(i == 0 and self.o['mask']), self.mode(i)[0]
        n, planes = m * (2 if last else 5) ** h, (L + 7) // 8
        best = (BIG,)
        table, ring = self.commitment(i, price, *code)
        for x in table:
            q, k = x['q'], x['k']
            k0 = k - zk * (q + 1)
            r = -(-symbols // (k0 // D)) + 4 * zk
            k2D = k0 // x['k1'] * D
            t = np.minimum(x['t'], 1e6)
            if last:
                leaf = -(-planes * r // 88)
                cost = q * L * r + self.mp * n * (C['P.leaf'] * leaf + C['P.node'] + C['P.sort'] * 2 / 2 ** self.o['jb'])
                cost = cost + BIG * (planes * r > 1024) + BIG * (2 ** (self.o['jb'] + 3) >= k)
                calls = 0 * k
            else:
                r = (r + 7) // 8 * 8
                col = np_blocks(r * L, 0, sponge)
                calls = q * col
                cost = price * calls + self.mp * self.keccak * n * (col + .25) + BIG * (zk * (r < 264))
            bits = np.maximum(4, np.ceil(np.log2(k)))
            cost = cost + self.mp * C['P.encode'] * n * -(-r // 64) * planes**2 * bits
            cost = cost + self.mp * C['P.sample'] * r * k * (k2D + t * last)
            cost = cost + self.mv * C['V.sample'] * q * r * (k2D + t * last) + x['cost']
            cost = cost + self.mv * C['V.pin'] * (t * t / 64 + q * (t + k))
            j = int(cost.argmin())
            if cost[j] < best[0]:
                best = (cost[j], calls[j] + x['calls'][j],
                        dict(L=L, D=D, m=m, h=h, q=q, k=int(k[j]), k1=int(x['k1'][j]), a=int(x['a'][j]),
                             p=x['p'][j], cap=x['cap'][j], tree=x['tree'], ra=ring))
        return best

    def best(self, i, N, above):
        "Choices for layer i on N calls, cheapest first, counting the layers above it."
        if above is None:
            return self.choices(i, N, above, [0])
        calls = self.choices(i, N, above, [above.price(above.middle)])[0][1]
        return self.choices(i, N, above, {above.price(calls, x) for x in (.7, 1, 1.4)})

    def choices(self, i, N, above, prices):
        last = i == self.nl - 1
        codes, best = self.codes(i)[1], {}
        for price in prices:
            for L, D in sorted({c[:2] for c in codes}):
                kap = L * D
                if i == 0:
                    fronts = self.program_fronts(price, kap)
                elif last:
                    fronts = {}
                    for s in range(max(97, self.lam - 26), min(kap, self.lam - 9) + 1):
                        if low_terms(s) < 1 << 16:
                            for f in self.keccak_fronts(i, price, N, s, min(kap, 128)):
                                if f[2] not in fronts or f[0] < fronts[f[2]][0]:
                                    fronts[f[2]] = f
                    fronts = fronts.values()
                else:
                    fronts = self.keccak_fronts(i, price, N, kap, kap)
                fronts = sorted(fronts, key=lambda f: f[2])
                floor = BIG
                for c, n, symbols, f in fronts:
                    if c >= floor:  # a smaller table costs no more
                        continue
                    floor = c
                    for code in codes:
                        if code[:2] == (L, D):
                            x = self.commit(i, price, code, symbols)
                            if x[0] < BIG:
                                calls = n + x[1]
                                total = c + x[0] - price * calls + (0 if last else above(calls))
                                key = code, x[2]['q'], f.get('sch'), f.get('ua')
                                if key not in best or total < best[key][0]:
                                    best[key] = total, calls, f, x[2], price
        return sorted(best.values(), key=lambda x: x[0])

    def tabulate(self, i, above):
        grid = [110, 125, 140, 160, 180, 200, 225, 255, 290, 330, 380] if i == self.nl - 1 else [170, 210, 260, 320, 390, 470]
        return Curve(grid, [self.best(i, N, above)[0][0] for N in grid])

    def fix(self, i, f, x, price):
        "The layer's line, with an exact sample length and the best agreement near the estimate."
        last, sp, zk = i == self.nl - 1, self.staggered(i), int(i == 0 and self.o['mask'])
        sponge, seeds, tags, hn = self.mode(i)
        L, D, k, q = x['L'], x['D'], x['k'], x['q']
        n, kap, k2 = x['m'] * (2 if last else 5) ** x['h'], L * D, (k - zk * (q + 1)) // x['k1']
        near = sorted({round(x['a'] * (1 + (.006 if k < 700 else .012) * j)) for j in range(-5, 6)})
        best = None
        for a, (t, t0, l0, l2) in zip(near, SAMPLES.ask([query(self.lam, sp, n, k, a, L, D, k2) for a in near])):
            if not t:
                continue
            t += sp  # the scripts' bounds differ from the loader's in the last digits
            while gcd(t, L) > 1 if last else t % D or gcd(t // D, kap) > 1:
                t += 1
            if zk and t - 2 > k - q - 1:
                continue
            g = self.lam + SPARE + query_error(n, a, q)
            c = self.ground(g, x['p']) + (t * L if last else price * blocks(t * L + hn, False, sponge))
            if best is None or c < best[0]:
                best = c, a, t, t0, l0, l2, g
        if best is None:
            return None
        _, a, t, t0, l0, l2, g = best
        thr = lambda bits: int(2.0 ** (64 - bits))
        p = {} if last else {'mp': 1}
        p.update(s=f.get('s', kap), L=L, D=D, k=k, k2=k2, eta=2, q=q, a=a, t=t, m0=modulus(t if last else t // D))
        p.update(dict(sp=1, sig0=D + 1, l0=l0, l2=l2) if sp else dict(t0=t0, sig0=D - 1, lw0=l0))
        p.update(thrgam=thr(gamma_bits(self.lam, sp, n, L, D)), thrpin=thr(PIN), thrq=thr(max(g, self.V)),
                 dep=f"{x['h']}x{x['m']}", iid=1, gx=max(1, round(1 / x['p'])), ra=runs(x['ra']))
        if i:
            p.update({k: v for k, v in f.items() if k != 's'})
        if last:
            gw, gv = x['tree']
            mean = model.path_bits(x['m'], x['h'], q, 1, self.o['jb'], gw, gv).mean()
            p.update(gst=1, jb=self.o['jb'], gw=gw, gv=gv, maxpath=int(mean + x['cap']))
        else:
            p.update(nodes=int(x['cap']), ns=1, dz=self.dz)
            p.update({k: v for k, v in dict(zk=zk, ht=int(tags), fr=int(sponge), vg=self.vg * seeds).items() if v})
        return 'layer ' + ' '.join(f'{k}={v}' for k, v in p.items())

    def run(self):
        self.prepare()
        curves = {self.nl: None}
        for i in range(self.nl - 1, 0, -1):
            curves[i] = self.tabulate(i, curves[i + 1])
        return self.extend(0, [], None, curves)[1]

    def extend(self, i, lines, N, curves):
        "Fixes layer i in the few cheapest ways, goes on to the next, and returns the best cost and text."
        if i == self.nl:
            text = '\n'.join(lines) + '\n'
            layers = model.run(text)[1]
            p, v = model.seconds(sum((y.work for y in layers), Counter()), self.R)
            return 8 * model.length(layers) + self.mp * (p - v) + self.mv * v, text
        above, out = curves[i + 1], []
        for _, _, f, x, price in self.best(i, N, above)[:self.o['beam'] + 3 * (above is None)]:
            line = self.fix(i, f, x, price)
            if line is None:
                continue
            more = lines + [line]
            if i == 0:
                more.insert(0, f"lam={self.lam} V={self.V} R={self.R} nb={self.calls} nw={f['nw']} ai={f['ai']} "
                               f"ab={f['ab']} deg={f['deg']} kc=1 lag=1 spg=0")
            calls = None
            if above:
                g, ly = model.parse('\n'.join(more) + f'\nlayer ht={int(self.mode(i + 1)[2])}')
                calls = model.Layer(g, ly, i, N).calls
            out.append(self.extend(i + 1, more, calls, curves))
        return min(out)


class Curve:
    "The least cost of the layers above, by the number of calls."

    def __init__(self, xs, ys):
        self.fit = np.polyfit(np.log(xs), ys, 2)
        self.middle = xs[len(xs) // 2]

    def __call__(self, x):
        return np.polyval(self.fit, np.log(x))

    def price(self, x, factor=1):
        "The cost of one more call, rounded to a step of 5%."
        return round(1.05 ** round(math.log(factor * (self(x + 1) - self(x)), 1.05)), 2)


@functools.lru_cache(None)
def low_terms(s):
    "The low terms of the field's modulus, as terminal-layers/field.h chooses it."
    for low in range(3, 1 << 20, 2):
        if irr(s, [i for i in range(1, 20) if low >> i & 1]):
            return low


def main():
    if len(sys.argv) < 5:
        sys.exit('usage: search.py calls words rows products [name=value ..]')
    program = list(map(int, sys.argv[1:5]))
    o = dict(hidden='pp', rounds=24, bits=132, P='100', V=10, mask=1, jb=4, exports=0, top=28, beam=3, search=14,
             out='')
    o.update(x.split('=') for x in sys.argv[5:])
    prices, out = o.pop('P').split(','), o.pop('out')
    o = {k: v if k == 'hidden' else float(v) if k == 'V' else int(v) for k, v in o.items()}
    for j, P in enumerate(prices):
        text = Search(program, {**o, 'P': float(P)}).run()
        g, layers = model.run(text)
        p, v = model.seconds(sum((y.work for y in layers), Counter()), o['rounds'])
        print(f"P={P} V={o['V']}: {model.length(layers, o['exports']):.0f} bytes, prover {p:.1f} s, verifier {1e3 * v:.0f} ms, "
              f"calls {' '.join(str(y.N) for y in layers[1:])}", flush=True)
        if out:
            open(out + (f'.{j}' if len(prices) > 1 else ''), 'w').write(text)
        else:
            print(text, end='')


if __name__ == '__main__':
    main()
