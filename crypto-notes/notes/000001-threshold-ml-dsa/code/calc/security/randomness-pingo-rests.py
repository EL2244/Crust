"""Pingo on a ramp: what the rests of hit signers say about the hidden sum of the key.

Run: python3 randomness-pingo-rests.py   (about a minute)
This script counts, and plays only one rate. One coefficient of the second part, whole matrices, the rows of specs/pingo.md
up to 13 parties. A hidden draw is a piece that none of the f corrupt parties holds, or the noise of a group that misses
them. A release in which the direction of a hit signer is known up to the mean of 8 reads its rest, given kappa. Any release
reads the estimated part of the honest shares, at the rate of no test. randomness-pingo-copy.py plays the first rate at 5 of 5,
and randomness-pingo-name.py both. A count is the least number of releases for an unbiased sum with an error of 0.12, at which
rounding gives the key, for the best corrupt set and split among active sets, if each release serves one rest or one sum of
parts. Part 3 also counts releases if all signers are hit in the same pools: a release then serves each whose rest shows in its turn.
Controls: with no hit the width of the hidden sum is that of the proof, and the variance of a rest is that of its table.
Part 5 is for the robust form, where a repeat at Name opens all scores of a pool. A release then reads the rest of each honest
signer at once, with an error of noise B / 7. A simulation checks this rate, beside a control on shuffled scores.
"""
from itertools import combinations
from math import comb, log2, sqrt

import numpy as np
from scipy.optimize import linprog

# T, N, f, T', dev1, dev2, s, v, w, beta
ROWS = [(5, 5, 2, 3, 115000, 20250, 2, 3.648, 4.134, (356553, 133444)),
        (5, 7, 2, 3, 115000, 20250, 3, 5.36, 12.3, (133696, 37547, 47482)),
        (5, 9, 2, 3, 115000, 20250, 4, 6.099, 41.87, (41236, 10624, 12182, 0)),
        (7, 10, 3, 4, 117500, 20750, 4, 6.607, 41.25, (41652, 10773, 12274, 9964)),
        (5, 7, 2, 5, 115000, 20250, 2, 0.1272, 4.21, (75614, 47349)),
        (7, 10, 3, 7, 115000, 20250, 3, 0.1682, 0.5508, (231703, 112519, 77815)),
        (9, 13, 4, 7, 117500, 20750, 3, 0.1676, 17.49, (36569, 13656, 9643)),
        (9, 13, 4, 9, 117500, 20500, 3, 0.06398, 1.36, (102366, 48275, 33213))]
REST = {(5, 3): 1.5015, (7, 3): 1.6611, (9, 3): 1.7438, (10, 4): 1.8890, (7, 5): 0.3654, (10, 7): 0.2895, (13, 7): 0.5371, (13, 9): 0.2377}
GOAL = 0.12


class Model:
    def __init__(self, row, C):
        self.T, self.N, self.f, self.a, d1, self.d2, self.s, v, w, self.beta = row
        self.C, honest = set(C), [j for j in range(self.N) if j not in C]
        self.V = [self.C | set(x) for x in combinations(honest, self.a - 1 - self.f)]
        self.G = [set(x) for x in combinations(honest, self.s)]
        self.prior = np.array([v] * len(self.V) + [w] * len(self.G))
        self.goal = np.array([1.0] * len(self.V) + [0.0] * len(self.G))
        self.bare = np.array([[float(not V & G) for V in self.V] + [float(H == G) for H in self.G] for G in self.G])
        V1, V2 = d1**2 // self.a, self.d2**2 // self.a - 5592406
        self.kappa = sqrt(256 * REST[self.N, self.a] * (5 * 7.2**2 / V1 + 6 * 1.475**2 / V2) / (1 - max(32 * 1183**2 / V1, 1200**2 / V2)))
        self.sets = [set(A) for A in combinations(range(self.N), self.a) if self.gaps(A)]

    def gaps(self, A, among=None):
        """The members of A after which a turn can start: T - T' parties of 'among' lie in the cyclic gap before them."""
        A = sorted(A)
        between = lambda a, b: {(a + k) % self.N for k in range(1, (b - a) % self.N or self.N)}
        return [b for a, b in zip(A[-1:] + A, A) if len(between(a, b) & (among or set(range(self.N)))) >= self.T - self.a]

    def share(self, i, A):
        return np.array([(i not in V) / len(A - V) for V in self.V] + [0.0] * len(self.G))

    def part(self, i, A):
        return sum(self.beta[len(G & A) - 1] / 2**20 * y for G, y in zip(self.G, self.bare) if i in G)

    def open_to_name(self, i, A, b, hit):
        """In the turn that starts at b, a repeat at Name alone scores again if each idle signer is corrupt or repeats in the same run, or if i is no keeper."""
        return self.T == self.a or b in self.gaps(A, self.C | set(hit)) or (sorted(A).index(i) - sorted(A).index(b)) % self.a > self.f

    def rows(self, hit, name=False, parts=False):
        """Each row is a form, the error of one release on it, and the number of its turn. The start of a turn counts only at gates."""
        noise = lambda A: self.d2 * sqrt(len(A - self.C) / self.a)
        turns = [(A, b) for A in self.sets for b in (self.gaps(A) if name and self.T > self.a else [None])]
        out = [(self.share(i, A) - self.part(i, A), noise(A) * self.kappa / sqrt(256 * 7 / 8), x)
               for i in hit for x, (A, b) in enumerate(turns) if i in A and (not name or self.open_to_name(i, A, b, hit))]
        if parts:
            out += [(sum(self.part(j, A) for j in A - self.C), noise(A) / 7, x) for x, (A, _) in enumerate(turns)]
        return out

    def count(self, rows):
        if not rows:
            return np.inf, np.inf
        M, cost = np.array([r for r, _, _ in rows]).T, np.array([c for _, c, _ in rows])
        lp = linprog(np.tile(cost, 2), A_eq=np.hstack([M, -M]), b_eq=self.goal)
        if lp.status:
            return np.inf, np.inf
        return (lp.fun / GOAL)**2, np.linalg.norm(lp.x[:len(rows)] - lp.x[len(rows):])

    def together(self, rows):
        """The count if a release serves all rows of its turn: least squares, with the releases of each turn set anew from the weights."""
        M, cost, at = np.array([r for r, _, _ in rows]).T, np.array([c for _, c, _ in rows]), np.array([x for _, _, x in rows])
        U, sizes, _ = np.linalg.svd(M, full_matrices=False)
        U = U[:, sizes > 1e-9 * sizes[0]]
        R, g, t = U.T @ M, U.T @ self.goal, np.ones(at.max() + 1)
        for _ in range(200):
            D = t[at] / cost**2
            w = D * (R.T @ np.linalg.solve((R * D) @ R.T, g))
            t = np.sqrt(np.bincount(at, (w * cost)**2))
            total, t = t.sum(), t + 1e-6 * t.sum()
        assert np.allclose(M @ w, self.goal, atol=1e-6)
        return (total / GOAL)**2

    def width(self, seen):
        """The deviation of the hidden sum over rho, given these linear values."""
        root = np.sqrt(self.prior)
        M, g = np.array(seen).reshape(-1, len(root)) * root, self.goal * root
        return np.linalg.norm(g - M.T @ np.linalg.lstsq(M.T, g, rcond=1e-10)[0])

    def stores(self, E):
        known = [not set(E) <= V for V in self.V] + [bool(set(E) & G) for G in self.G]
        return list(np.eye(len(known))[known])


show = lambda x: "none" if x == np.inf else f"2^{log2(x):.1f}"
print("1. T' = f + 1, one hit signer. Releases to the key (norm of the weights); with estimated parts; width left by exact rests")
for row in ROWS[:4]:
    best = {}
    for C in combinations(range(row[1]), row[2]):
        if 0 in C:  # turns are cyclic
            m = Model(row, C)
            for i in set(range(m.N)) - m.C:
                for name in (False, True):
                    rows = m.rows([i], name)
                    got = m.count(rows), m.count(m.rows([i], name, True))[0], m.width([r for r, _, _ in rows]) / m.width([])
                    old = best.get(name, ((np.inf, np.inf), np.inf, np.inf))
                    best[name] = min(old[0], got[0]), min(old[1], got[1]), min(old[2], got[2])
    for name in (False, True):
        (n, norm), more, left = best[name]
        print(f"   {row[0]} of {row[1]}, {'a repeat at Name alone' if name else 'a copy after Commit   '} | {show(n)} ({norm:.1f}) | {show(more)} | {left:.2f} of the prior")
    assert best[False][0][0] < 2**21 and best[True][1] > 2**24

print("2. The width of the hidden sum over rho, given all estimates: no hit | rests of 1, 2, 3 hit signers | f + 1, f + 2, f + 3 stores")
for row in ROWS:
    m = Model(row, range(row[2]))
    base, g = list(m.bare), m.N - m.a + 1
    proof = (1 / (len(m.V) * row[7]) + comb(g, m.s)**2 / (comb(m.N - m.f, m.s) * row[8]))**-0.5
    assert abs(m.width(base) - proof) < 1e-9 and 1 <= proof < 1.001
    whole = Model(row[:2] + (0,) + row[3:], ())
    assert abs(((whole.share(0, set(range(m.a))) - whole.part(0, set(range(m.a))))**2 * whole.prior).sum() - REST[m.N, m.a]) < 1e-4
    hits = [range(m.f, m.f + e) for e in (1, 2, 3)]
    one, two = [m.width(base + [r for r, _, _ in m.rows(E)]) for E in hits], [m.width(base + m.stores(E)) for E in hits]
    assert all(abs(x - y) < 1e-6 for x, y in zip(one, two))
    print(f"   {row[0]} of {row[1]}, {row[3]} active | {proof:.3f} | {', '.join(f'{x:.2f}' for x in one)} | {', '.join(f'{x:.2f}' for x in two)}")

print("3. T' > f + 1: the least number of hit signers whose rests give the key, and the releases; the same with estimated parts; after repeats at Name alone")
print("   | with all of them hit in the same pools: releases after copies; after repeats at Name alone")
for row in ROWS[4:]:
    m = Model(row, range(row[2]))
    best, hit = (Model(row, (3, 4, 5, 6)), (8, 11, 12)) if m.T > m.a else (m, None)  # with idle signers the placing counts
    m.sets = [set(A) for A in combinations(range(m.N), m.a)]  # no placing does better than it would with all sets active
    find = lambda parts: next((e, n) for e in range(1, m.N - m.f + 1) for n in [m.count(m.rows(range(m.f, m.f + e), False, parts))[0]] if n < np.inf)
    (e, n), (e2, n2) = find(False), find(True)
    name = best.count(best.rows(hit or range(m.f, m.f + e), True))[0]
    assert hit is None or len(hit) == e == e2 and abs(log2(name / n2)) < 1e-3  # this placing meets the least count, so it meets all three
    least, E = m.together(m.rows(range(m.f, m.f + e))), hit or range(m.f, m.f + e)
    copies, repeats = (best.together(best.rows(E)), best.together(best.rows(E, True))) if hit else (least, least)
    assert n / e <= least < n and abs(log2(copies / least)) < 0.02
    print(f"   {row[0]} of {row[1]}, {row[3]} active | {e} hit, {show(n)} | {e2} hit, {show(n2)} | {show(name)} | {show(copies)}; {show(repeats)}")

print("4. Nobody corrupt, and the bytes of Name repeat at all signers: releases to the key from all rests; with estimated parts")
for row in ROWS[:6]:
    m = Model(row[:2] + (0,) + row[3:], ())
    print(f"   {row[0]} of {row[1]}, {row[3]} active | {show(m.count(m.rows(range(m.N)))[0])} | {show(m.count(m.rows(range(m.N), False, True))[0])}")

print("5. The robust form, beside f cheaters in the set: one signer repeats its bytes at Name, once for each pool, and all scores show")
print("   releases to the key, all pools open: one set; best split among sets | twice the releases, mostly ordinary: those in open pools; pools of 2^16 blocks of one attempt")
print("   | given all estimates: releases in open pools; pools | width of the hidden sum over rho: no hit; given the exact rests and no estimate; with the rests of the hit signer on all sets")
for T, N, f, d2, B, p in ((5, 7, 2, 20250, 0.0427, None), (7, 10, 3, 20250, 0.0460, 0.316), (13, 19, 6, 21250, 0.0495, 0.184), (17, 25, 8, 21750, 0.0516, 0.132)):
    parts = (d2 * sqrt((f + 1) / T) / 7 / GOAL)**2  # the f + 1 rests and the estimated parts sum to the hidden sum
    rests = parts * (f + 1) * B * B
    one, split, left, pools = parts + rests, "not run", "not run", lambda n: f"{n / (p * 2**16):.0f}" if p else "not run"
    for row in ROWS[4:6]:
        if row[:4] == (T, N, f, T):
            m = Model(row, range(f))
            rows = []  # a form, the error of one release on it, and its set
            for x, A in enumerate(m.sets):
                noise = d2 * sqrt(len(A - m.C) / T) / 7
                rows.append((sum(m.part(j, A) for j in A - m.C), noise, x))
                if m.C | {f} <= A:
                    rows += [(m.share(j, A) - m.part(j, A), noise * B, x) for j in A - m.C]
                    assert np.allclose(sum(r for r, _, y in rows if y == x), m.goal)
            M, cost, at = np.array([r for r, _, _ in rows]).T, np.array([c for _, c, _ in rows]), np.array([x for _, _, x in rows])
            t = np.ones(len(m.sets))
            for _ in range(300):  # least squares with a count of releases for each set, and the counts set anew from the weights
                scale = np.sqrt(t[at]) / cost
                w = scale * np.linalg.lstsq(M * scale, m.goal, rcond=1e-12)[0]
                t = np.sqrt(np.bincount(at, (w * cost)**2)) + 1e-4
            assert np.allclose(M @ w, m.goal, atol=1e-6) and (t.sum() / GOAL)**2 <= 1.001 * one
            bare = np.array([r for r, c, x in rows if c > d2 / 70]).T  # control: with no score open the hidden sum is out of reach
            assert np.linalg.norm(bare @ np.linalg.lstsq(bare, m.goal, rcond=None)[0] - m.goal) > 0.1
            opened = [r for r, c, x in rows if c < d2 / 70]
            assert m.width(list(m.bare) + opened) < 1e-9
            split, left = show((t.sum() / GOAL)**2), f"{m.width([]):.2f}; {m.width(opened):.2f}; {m.width(opened + [r for r, _, _ in m.rows([f])]):.2f}"
    print(f"   {T} of {N} | {show(one)}; {split} | {show(2 * parts)}: {show(2 * rests)}; {pools(2 * rests)} | {show(rests)}; {pools(rests)} | {left}")

rng, twist = np.random.default_rng(5), np.exp(1j * np.pi * np.arange(256) / 256)
there, back = lambda a: np.fft.fft(a * twist), lambda a: (np.fft.ifft(a) / twist).real
B, kappa, sigma, level = 0.046, 0.0055, 20250 / sqrt(7), 1.15
x = rng.normal(0, 1.475 * sqrt(REST[10, 7]), 256)
found, shuffled, n = np.zeros(256), np.zeros(256), 0
for _ in range(32):
    c = np.zeros((4096, 256))
    np.put_along_axis(c, np.argsort(rng.random(c.shape))[:, :49], rng.choice([-1.0, 1.0], (4096, 49)), 1)
    g = rng.normal(size=(4096, 257))
    score = -kappa * (c * g[:, :256]).sum(1) - sqrt(B * B - 49 * kappa**2) * g[:, 256] - B * B / 2
    total = score + rng.normal(-3 * B * B, B * sqrt(6), 4096) + rng.exponential(size=4096)
    keep = (total >= level) & (total < level + 6)
    c, g, score = there(c[keep]), there(g[keep, :256]), score[keep, None] - B * B / 2
    y = there(x) * g / kappa + there(rng.normal(size=c.shape)) * np.sqrt(4 * sigma**2 - abs(there(x))**2 / kappa**2)
    z = back(c.conj() * (y + c * there(x))) / 49  # four honest nonces, and c times this rest
    found, shuffled, n = found - (z * score).sum(0), shuffled - (z * rng.permutation(score)).sum(0), n + len(score)
error, rule = np.std(found / n - x), 2 * sigma * B / 7 / sqrt(n)
fit = [np.corrcoef(v, x)[0, 1] for v in (found, shuffled)]
print(f"   7 of 10, one rest after {n} releases: error {error:.2f} against {rule:.2f} by the rule; correlation {fit[0]:.2f}, and {abs(fit[1]):.2f} on shuffled scores")
assert abs(error / rule - 1) < 0.12 and fit[0] > 0.7 and abs(fit[1]) < 0.2
