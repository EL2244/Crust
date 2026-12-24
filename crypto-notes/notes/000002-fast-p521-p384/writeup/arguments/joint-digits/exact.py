#!/usr/bin/env python3
"""Exact densities of non-zero columns for joint digits from -3 to 3, as fractions.
Each recoding is a finite automaton on pairs of bits; the density is its mean weight in the stationary distribution.
For the optimum the bits are read from the top, and a state is the list of least weights of (u + a, v + b) over all carries
(a, b), less its minimum; with and without the pairs that are even in both entries.
The rule is that of figures/src/08-columns.py, which looks at three bits of each scalar."""
from fractions import Fraction as Q

def density(start, step, letters):
    states, todo, moves = {start: 0}, [start], []
    for s in todo:
        row = [step(s, x) for x in letters]
        for t, _ in row:
            if t not in states: states[t] = len(states); todo.append(t)
        moves.append([(states[t], w) for t, w in row])
    part = [0] * len(moves)                                 # states with the same future are merged
    while True:
        names = {}; new = [names.setdefault((sum(w for _, w in row), tuple(sorted(part[j] for j, _ in row))), len(names)) for row in moves]
        if len(names) == len(set(part)): break
        part = new
    merged = {new[i]: [(new[j], w) for j, w in row] for i, row in enumerate(moves)}
    moves = [merged[i] for i in range(len(merged))]; n = len(moves)
    rows = [{i: Q(-1)} for i in range(n)]                   # pi P - pi = 0, the first equation replaced by sum pi = 1
    for i, row in enumerate(moves):
        for j, _ in row: rows[j][i] = rows[j].get(i, 0) + Q(1, len(letters))
    rows[0] = {i: Q(1) for i in range(n + 1)}
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k].get(i)); rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i]; c = pivot[i]
        for j in pivot: pivot[j] /= c
        for r in rows:
            if r is not pivot and r.get(i):
                c = r[i]
                for j, v in pivot.items(): r[j] = r.get(j, 0) - c * v
    return n, sum(rows[i].get(n, 0) * Q(sum(w for _, w in row), len(letters)) for i, row in enumerate(moves))

def optimum(digits):
    carries = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    def step(state, x):                                     # from the costs for (u, v) to those for (2 u + bit, 2 v + bit)
        cost = dict(zip(carries, state))
        new = [min(cost[(a + (x & 1) - i) >> 1, (b + (x >> 1) - j) >> 1] + ((i, j) != (0, 0)) for i, j in digits
                   if (a + (x & 1) - i) % 2 == 0 and (b + (x >> 1) - j) % 2 == 0) for a, b in carries]
        return tuple(w - min(new) for w in new), min(new)
    start = tuple(0 if c == (0, 0) else 99 for c in carries)
    while step(start, 0)[0] != start: start = step(start, 0)[0]
    return density(start, step, range(4))

def rule():
    near = lambda x: (x + 4) % 8 - 4
    odd = lambda x: next(t for t in (1, -1, 3, -3) if (x - t) % 8 == 4)
    def step(state, x):                                     # the state holds two bits and the carry of each scalar
        u, v = state[0] + 4 * (x & 1), state[1] + 4 * (x >> 1); i = j = 0
        if (u | v) & 1:
            i, j = near(u), near(v)
            if i == -4: i, j = 0, odd(v)
            elif j == -4: i, j = odd(u), 0
        return ((u - i) >> 1, (v - j) >> 1), int((i, j) != (0, 0))
    return density((0, 0), step, range(4))

box = [(i, j) for i in range(-3, 4) for j in range(-3, 4)]
for name, (n, d) in (("optimum, not both even", optimum([x for x in box if x[0] % 2 or x[1] % 2 or x == (0, 0)])),
                     ("optimum, all pairs", optimum(box)), ("rule of the figure", rule())):
    print("%-24s %4d states, density %s" % (name, n, d), flush=True)
