"""Constants for section 1 of proofs/aimed-check-riding-openings.md: where published estimates let cheaters aim the range test.

Run: python3 aimed_check.py
The cheaters are parties 1 to T - 1. Weights are the best linear ones on all posts, in units of 2^-16, from the variances of the first part.
Table 1 has the deviation of the hidden piece given the posts, the largest mass m of one value, the step d of Lemma 1 and 4dm, in each part.
Table 2 is for the first part of the rows for ML-DSA-65: the deviation of a true post, what 12 bits hold, and the range that lets the cheaters move
an interval off its centre at every place, with all their posts and with the groups that have no honest party. Ranges are in deviations of a true post.
The toy draws single places with rounded normal pieces and noises, pushes the posts as far as that range allows, and walks as in Theorem 2.
"""
from itertools import combinations
from math import erf, lcm

import numpy as np

from _variant_rows import bare, rows

GRID = np.arange(-400, 401)


class Row:
    def __init__(r, x):
        T, N, e = x["T"], x["N"], x["more"]
        r.name, r.top, parties, C = f"{T} of {N}", 2**x["nb"], range(1, N + 1), set(range(1, T))
        L, sets = lcm(*range(1, min(T, N - T + 1) + 1)), list(combinations(parties, T - 1))
        groups = [g for g in combinations(parties, 2) if e[0]] + [(i,) for i in parties if len(e) > 4]
        r.noise, r.prior = np.array([e[:2] if len(g) == 2 else e[4:6] for g in groups])[:, 0], x["vp1"] / 256
        r.holds = np.array([[not set(g) & set(U) for U in sets] for g in groups], dtype=np.int64)
        r.split = np.array([[0 if i in U else L // len(set(S) - set(U)) for U in sets] for S in combinations(parties, T) for i in S if i not in C])
        B = r.holds.astype(float)
        r.w = np.rint(np.linalg.solve(r.prior * B @ B.T + np.diag(r.noise), r.prior * B @ r.split.T).T * 2**16).astype(np.int64)
        r.hidden = sets.index(tuple(sorted(C)))
        r.alpha, r.deviation = r.split[:, r.hidden], np.sqrt(B.sum(1) * r.prior + r.noise)
        r.free = dict(all=[n for n, g in enumerate(groups) if g[0] in C], inside=[n for n, g in enumerate(groups) if g[-1] in C])
        r.var = [1 / (256 / x[f"vp{b + 1}"] + sum(s * s / v for s, v in bare(x, b))) for b in (0, 1)]
        r.m = [1 / np.exp(-GRID**2 / (2 * v)).sum() for v in r.var]
        r.d = [int(np.ceil(-(-abs(r.w) >> 16) / (s * r.alpha)[:, None]).max()) for s in (1, 4)]

    def reach(r, power):
        """The least range that suffices, and the honest residual that gives it."""
        w = abs(r.w[:, r.free[power]]) / 2**16
        need = (r.top + r.alpha + 1 + w.sum(1)) / (w @ r.deviation[r.free[power]])
        return need.min(), need.argmin()

    def place(r, rng):
        """True posts, the known part of each honest share, and the centre of the hidden coefficient."""
        pieces = np.rint(rng.normal(0, r.prior**.5, r.split.shape[1])).astype(np.int64)
        posts = r.holds @ pieces + np.rint(rng.normal(0, r.noise**.5)).astype(np.int64)
        pieces[r.hidden] = 0
        seen = r.holds[:, r.hidden] == 1
        return posts, r.split @ pieces, r.var[0] * ((posts - r.holds @ pieces) / r.noise)[seen].sum()

    def ends(r, known, total):
        rest = known - (total >> 16)
        return (-((r.top + rest) // r.alpha)).max(), ((r.top - 1 - rest) // r.alpha).min()

    def mass(r, ends, centre):
        p = np.exp(-(GRID - centre)**2 / (2 * r.var[0]))
        return p[(GRID >= ends[0]) & (GRID <= ends[1])].sum() / p.sum()

    def pushed(r, power, share, posts, known, centre):
        rho, i = r.reach(power)
        free, out = r.free[power], posts.copy()
        out[free] = 0
        side = 1 if r.alpha[i] * centre + known[i] - r.w[i] @ out / 2**16 >= 0 else -1
        out[free] = -side * np.sign(r.w[i, free]) * np.floor(share * rho * r.deviation[free]).astype(np.int64)
        return out

    def walk(r, rng, P):
        """The mass at which the walk stops, and the longest move of an end."""
        done, longest = 1.0, 0
        while True:
            posts, known, centre = r.place(rng)
            total = r.w @ posts
            ends = r.ends(known, total)
            mass = r.mass(ends, centre)
            if mass <= 1 / 2:
                continue
            goal = r.pushed("all", 1, posts, known, centre)
            for n in r.free["all"]:
                while posts[n] != goal[n] and mass > 1 / 2 and done * mass > P:
                    step = np.sign(goal[n] - posts[n])
                    posts[n] += step
                    total += step * r.w[:, n]
                    new = r.ends(known, total)
                    if new != ends:
                        longest, ends, mass = max(longest, abs(new[0] - ends[0]), abs(new[1] - ends[1])), new, r.mass(new, centre)
            done *= mass
            if done <= P:
                return done, longest


print("Table 1: set, T of N | deviation, m, d, 4dm in the first part | in the second part")
for suite, level in ((7, 65), (8, 87)):
    for r in map(Row, rows(suite)):
        print(f"{level}, {r.name} | " + " | ".join(f"{v**.5:.2f}, {m:.3f}, {d}, {4 * d * m:.2f}" for v, m, d in zip(r.var, r.m, r.d)))
print("Table 2: T of N | deviation of a true post | deviations in 12 bits | range that suffices with all posts of cheaters, and the chance that all true posts keep it | range with groups of cheaters alone")
R, P, rng = [Row(x) for x in rows(7)], 0.01, np.random.default_rng(1)
for r in R:
    print(f"{r.name} | {r.deviation.min():.0f} to {r.deviation.max():.0f} | {2**11 / r.deviation.max():.0f} to {2**11 / r.deviation.min():.0f} | {r.reach('all')[0]:.1f}, {erf(r.reach('all')[0] / 2**.5)**(1280 * len(r.noise)):.2f} | {r.reach('inside')[0]:.1f}")
print(f"Toy: T of N | of 500 places, mass over 1/2 on true posts | after the push with all posts, with groups of cheaters, and (control) at a third of the first range | 5 walks to {P}: least and largest mass over {P}, longest move")
for r in R:
    places = [r.place(rng) for _ in range(500)]
    over = lambda change: sum(r.mass(r.ends(k, r.w @ change(g, k, c)), c) > 1 / 2 for g, k, c in places)
    counts = [over(lambda g, k, c: g)] + [over(lambda *x: r.pushed(power, share, *x)) for power, share in (("all", 1), ("inside", 1), ("all", 1 / 3))]
    walks = [r.walk(rng, P) for _ in range(5)]
    low, high, longest = min(x for x, _ in walks) / P, max(x for x, _ in walks) / P, max(x for _, x in walks)
    assert counts[1] == counts[2] == 0 < counts[3] and min(1 / 2, 1 - 4 * r.d[0] * r.m[0]) < low <= high <= 1 and longest <= r.d[0]
    print(f"{r.name} | {counts[0]} | {counts[1]}, {counts[2]}, {counts[3]} | {low:.2f}, {high:.2f}, {longest}")
