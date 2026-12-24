"""The column 'hyperplanes' of Table 1 in proofs/lower-bounds/local-nonce-sharing.md: factors of hyperplane sharings over C at stored points.

Run: python3 hyperplane-sharing.py                  (about eight minutes on four cores) reads the points in _hyperplane-sharing.txt
     python3 hyperplane-sharing.py --search T N k   searches for points, and writes the line of this cell again (up to some hours of one core)
The model is the linear Gaussian one of section 5, in floating point. A polynomial of degree T - 1 in k variables is a form in k + 1 variables, party i has
the form l_i = (1, u_i), and Lambda is the inverse of the covariance. A coalition J leaves 1 / r^2 = w* Lambda w for the product w of its forms, and a
signer set takes its shortest parts. For fixed points the least factor over Lambda is a convex problem. Upper value: the factor at a Lambda, over all sets. Lower value, for
all Lambda at these points: take weights on any signer sets and coalitions, let B be the mean of w w*, and for each set let x solve its normal equations
and h_i be the point of x + l_i (forms of one degree less) nearest to 0. If lambda B dominates the mean of the sum of h_i h_i* / T, then
F >= (mean variance of a part)^2 / lambda. At 25 parties the points are the values of the characters in CHARACTERS on a group of 25 elements, and they are not
moved. Its shifts fix the best Lambda, so maxima take one set of each orbit, and weights start from stored sets. The search on points is local and covers
no other characters, so no value bounds the family. The optimum over all sharings is read from local-nonce-sharing.out.
"""
import json
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import chain, combinations, combinations_with_replacement
from math import floor, log10, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, null_space, solve_triangular
from scipy.optimize import minimize

DATA, THREADS = Path(__file__).with_name("_hyperplane-sharing.txt"), [ThreadPoolExecutor(os.cpu_count())]
CELLS = ((3, 5, 2), (5, 9, 2), (5, 9, 3), (5, 9, 4), (7, 10, 2), (7, 10, 3), (7, 25, 4), (9, 25, 3), (17, 25, 2), (2, 64, 4), (3, 64, 6))
CHARACTERS = {(7, 25, 4): ((25,), ((1,), (3,), (16,), (20,))), (9, 25, 3): ((5, 5), ((1, 0), (0, 1), (1, 2))), (17, 25, 2): ((5, 5), ((1, 0), (0, 1)))}
star = lambda x: x.conj().swapaxes(-1, -2)
each = lambda f, x: list(THREADS[0].map(f, x))
every = lambda N, t: np.fromiter(chain.from_iterable(combinations(range(N), t)), np.int8).reshape(-1, t)
normal = lambda z: z - np.logaddexp.reduce(z)


class Planes:
    def __init__(self, T, U):
        """times[d][t] multiplies a form of degree d by variable t, in the basis of monomials that is orthonormal for the unitarily invariant norm."""
        k, self.T, self.times = U.shape[1], T, []
        basis = [{m: i for i, m in enumerate(combinations_with_replacement(range(k + 1), d))} for d in range(T)]
        for d in range(1, T):
            self.times.append(np.zeros((k + 1, len(basis[d]), len(basis[d - 1]))))
            for m, c in basis[d - 1].items():
                for t in range(k + 1):
                    self.times[-1][t, basis[d][tuple(sorted(m + (t,)))], c] = ((m.count(t) + 1) / d) ** 0.5
        self.monomials, self.mask = list(basis[-1]), 1
        self.M, self.sparse = len(basis[-1]), [[(x.argmax(0), x.sum(0)) for x in X] for X in self.times]
        self.at(U)

    def at(self, U):
        self.U, self.l = U, np.hstack([np.ones((len(U), 1)), U])
        self.G = np.einsum("it,tmn->imn", self.l, self.times[-1])

    def products(self, J):
        def part(J):
            w = np.ones((len(J), 1), complex)
            for d, X in enumerate(self.sparse):
                out = np.zeros((len(J), self.times[d].shape[1]), complex)
                for t, (row, value) in enumerate(X):
                    out[:, row] += self.l[J[:, d], t, None] * (w * value)
                w = out
            return w
        return np.vstack(each(part, np.array_split(J, len(J) // 500 + 1)))

    def whiten(self, R):
        """Coordinates in which Lambda = R* R is the identity: P_i projects on what party i holds, and a is the key."""
        self.R, self.a = R, star(np.linalg.inv(R))[:, 0]
        Q, self.r = zip(*each(np.linalg.qr, R @ self.G))
        self.Q = np.array(Q)
        self.P = np.eye(self.M) - self.Q @ star(self.Q)

    def parts(self, S):
        """The solution x of the normal equations of each set, whose parts are the P_i x, and the mean variance of a part."""
        def part(S):
            X = self.P[S[:, 0]].copy()
            for t in range(1, self.T):
                X += self.P[S[:, t]]
            return np.linalg.solve(X, np.broadcast_to(self.a[:, None], (len(S), self.M, 1)))[..., 0]
        x = np.vstack(each(part, np.array_split(S, min(len(S), len(S) * self.M ** 2 // 400000 + 8))))
        return x, (x @ self.a.conj()).real / self.T

    def lacks(self, W):
        w = np.vstack(each(lambda x: x @ self.R.T, np.array_split(W, len(W) // 500 + 1)))
        return w, (abs(w) ** 2).sum(1)

    def sums(self, sets, x, weight):
        """For each party, the weighted sum of x x* over its sets."""
        keep = weight > 1e-7 * weight.max()
        sets, x = sets[keep], x[keep] * np.sqrt(weight[keep])[:, None]
        return np.array(each(lambda i: (lambda y: y.T @ y.conj())(x[(sets == i).any(1)]), range(len(self.U))))

    def value(self, R, S, J):
        self.whiten(R)
        return self.parts(S)[1].max() * self.lacks(self.products(J))[1].max()


def descend(p, R, S, J, beta, turns, free):
    """L-BFGS on a smooth maximum of the logarithms over these sets, in Lambda and, if free, in the points. Gives the best R, and leaves its points in p."""
    M, best, fixed = p.M, [np.inf], None if free else p.products(J)

    def cost(z):
        z = z.view(complex)
        F = np.eye(M) + z[:M * M].reshape(M, M)
        if free:
            p.at(z[M * M:].reshape(p.U.shape))
        p.whiten(F @ R)
        (x, c), (w, g) = p.parts(S), p.lacks(p.products(J) if free else fixed)
        if c.max() * g.max() < best[0]:
            best[:] = c.max() * g.max(), p.U.copy(), p.R
        PY, B = p.P @ p.sums(S, x, np.exp(normal(beta * np.log(c))) / c / p.T), p.sums(J, w, np.exp(normal(beta * np.log(g))) / g)
        slope = [((B.sum(0) / (p.T - 1) - (PY @ p.P).sum(0)) * p.mask @ star(np.linalg.inv(F))).ravel()]
        if free:
            inverse = np.array([solve_triangular(r, star(q)) for r, q in zip(p.r, p.Q)])
            slope.append(np.einsum("tmn,imn->it", (p.R @ p.times[-1][1:]).conj(), (PY + B) @ star(inverse)).ravel())
        return (np.logaddexp.reduce(beta * np.log(c)) + np.logaddexp.reduce(beta * np.log(g))) / beta, 2 * np.concatenate(slope).view(float)

    start = np.concatenate([np.zeros(M * M, complex), p.U.ravel()[:p.U.size * free]]).view(float)
    minimize(cost, start, jac=True, method="L-BFGS-B", options=dict(maxiter=turns, maxfun=turns * 5 // 4, maxcor=40, ftol=1e-13, gtol=1e-9))
    p.at(best[1])
    return best[2]


def apply(A, f):
    w, v = eigh(A)
    return (v * f(w)) @ star(v)


def ratio(A, B):
    """The least lambda with lambda B above A, or infinity if B is singular."""
    try:
        return eigh(A, B, eigvals_only=True)[-1]
    except np.linalg.LinAlgError:
        return np.inf


def settle(p, R, S, J, turns, push, weights=None, mix=5, depth=12):
    """Fixed points. Each turn moves the log weights towards the worst sets and solves Lambda B Lambda = A, and from turn mix on it mixes its last steps (Anderson).
    Gives the best lower value, the R with the least factor on these sets, and the log weights."""
    W, M, low, up, n = p.products(J), p.M, 0, np.inf, len(S)
    z = np.zeros(n + len(J)) if weights is None else weights
    for turn in range(turns):
        p.whiten(R)
        (x, c), (w, g), old = p.parts(S), p.lacks(W), np.concatenate([normal(z[:n]), normal(z[n:])])
        z = np.concatenate([normal(old[:n] + push * np.log(c)), normal(old[n:] + push * np.log(g))])
        mu, nu = np.exp(z[:n]), (1 - 1e-6) * np.exp(z[n:]) + 1e-6 / len(J)
        mu[mu <= 1e-7 * mu.max()] = 0
        A, B = (p.P @ p.sums(S, x, mu / p.T) @ p.P).sum(0) * p.mask, (w.T * nu) @ w.conj() * p.mask
        flat = w.T @ w.conj() * p.mask / len(J)
        low = max(low, *((mu @ c) ** 2 / mu.sum() / ratio(A, (1 - d) * B + d * flat) for d in (0, 3e-4, 2e-3)))
        if c.max() * g.max() < up:
            up, best = c.max() * g.max(), R
        C = np.linalg.cholesky(B / (nu @ g) + 1e-9 / M * np.eye(M))
        new, z = apply(star(C) @ (A / (mu @ c) + 1e-9 / M * np.eye(M)) @ C, lambda v: np.maximum(v, 1e-30) ** 0.25) @ np.linalg.inv(C) @ R, np.maximum(z, -30)
        if turn >= mix:
            if (turn - mix) % 25 == 0:
                base, before, after, scale = R, [], [], np.sqrt(M * np.exp(z)) + 1e-9
            pack = lambda X, y: np.concatenate([y * scale, apply(star(X) @ X, np.log).view(float).ravel()])
            before, after = before[1 - depth:] + [pack(R @ np.linalg.inv(base), old)], after[1 - depth:] + [pack(new @ np.linalg.inv(base), z)]
            if len(after) > 1:
                step = np.array(after) - before
                y = after[-1] - np.linalg.lstsq(np.diff(step, axis=0).T, step[-1], rcond=1e-8)[0] @ np.diff(after, axis=0)
                z = z + np.clip((y - after[-1])[:len(z)] / scale, -3, 1)
                new = apply(y[len(z):].view(complex).reshape(M, M), lambda v: np.exp(v / 2)) @ base
        R = new
    return low, best, z


def near(p, R, S, beta):
    p.whiten(R)
    c = p.parts(S)[1]
    return S[np.log(c / c.max()) > -40 / beta]


def rank(p, J):
    size = np.linalg.svd(p.products(J), compute_uv=False)
    return (size > 1e-4 * size[0]).sum()


def fit(p, S, J):
    """Upper and lower values at fixed points, over all sets. If the products span less than the whole space, B is singular and the lower value is left out."""
    R = settle(p, np.eye(p.M, dtype=complex), near(p, np.eye(p.M, dtype=complex), S, 40), J, 10, 1.0, mix=99)[1]
    for beta in (100, 300, 1000, 3000, 10000):
        R = descend(p, R, near(p, R, S, beta), J, beta, 50, False)
    if rank(p, J) < p.M:
        return p.value(R, S, J), 0, R
    few = near(p, R, S, 300)
    low, other, _ = settle(p, R, few, J, 150, 1.0, 300 * np.log(np.concatenate([p.parts(few)[1], p.lacks(p.products(J))[1]])))
    up, R = min((p.value(x, S, J), i, x) for i, x in enumerate((R, other)))[::2]
    return up, low, R


def direct(p, R, S, J):
    """The factor from the definition, with a basis of the functionals that vanish on the multiples of each l_i."""
    root = np.linalg.inv(R)
    span, key = [np.linalg.qr(star(root) @ null_space(star(g)))[0] for g in p.G], star(root)[:, 0]
    solve = lambda s: (lambda x: (x, np.linalg.lstsq(x, key, rcond=1e-11)[0]))(np.hstack([span[i] for i in s]))
    return max((abs(solve(s)[1]) ** 2).sum() / p.T for s in S) / min((abs(key - np.matmul(*solve(j))) ** 2).sum() for j in J), span[0].shape[1]


def spread(N, k, seed):
    """Points on the unit sphere of C^k that repel each other, or for odd seeds random points."""
    def energy(y, power=1 + seed // 2 % 4):
        y = y.reshape(N, -1)
        size = np.linalg.norm(y, axis=1)[:, None]
        y = y / size
        d = 2 - 2 * y @ y.T + np.eye(N)
        e = d ** -power - np.eye(N)
        g = 4 * power * (e / d) @ y / e.sum()
        return np.log(e.sum()), ((g - (g * y).sum(1)[:, None] * y) / size).ravel()
    y = np.random.default_rng(seed).normal(size=2 * N * k)
    if seed % 2 == 0:
        y = minimize(energy, y, jac=True, method="L-BFGS-B", options=dict(maxiter=3000)).x
    y = y.reshape(N, -1) / (np.linalg.norm(y.reshape(N, -1), axis=1)[:, None] if seed % 2 == 0 else (2 * k) ** 0.5)
    return y[:, :k] + 1j * y[:, k:]


def walk(job):
    """One start of the search over all sets, or a further stage of it."""
    (T, N, k), seed, plan, state, alone = job
    if alone:
        THREADS[0] = ThreadPoolExecutor(1)
    p, S, J = Planes(T, spread(N, k, seed) if state is None else state[0]), every(N, T), every(N, T - 1)
    R = settle(p, np.eye(p.M, dtype=complex), S, J, 12, 0.5, mix=99)[1] if state is None else state[1]
    for beta, turns in plan:
        R = descend(p, R, near(p, R, S, beta) if N > 10 else S, J, beta, turns, True)
    return p.value(R, S, J), seed, (p.U, R)


def tidy(U):
    """An affine map of the points keeps the factor. This one gives them covariance 1 / k, and mean 0 unless that puts a point near 0. Then they are rounded."""
    U = U - U.mean(0)
    U = U @ apply(star(U) @ U * U.shape[1] / len(U), lambda v: v ** -0.5)
    return np.round(U + 0.3 * (np.linalg.norm(U, axis=1).min() < 0.1), 5)


def search_all(cell):
    starts = {(3, 5, 2): 32, (5, 9, 3): 384, (5, 9, 4): 96, (7, 10, 3): 96, (2, 64, 4): 192, (3, 64, 6): 4}.get(cell, 256)
    first, then = [(20, 100), (60, 100)], [(b, (300 if cell == (3, 64, 6) else 400) // n) for b in (200, 600, 2000, 6000) for n in [5 if cell[1] > 10 else 1] for _ in range(n)]
    if cell[1] == 64 and cell[0] == 3:
        found = sorted((walk((cell, s, first, None, False)) for s in range(starts)), key=lambda x: x[0])
        found = [walk((cell, s, then, state, False)) for _, s, state in found[:2]]
    else:
        with Pool() as pool:
            found = sorted(pool.map(walk, [(cell, s, first, None, True) for s in range(starts)], 1), key=lambda x: x[0])
            found = pool.map(walk, [(cell, s, then, state, True) for _, s, state in found[:16]], 1)
    print(cell, sorted((round(v, 4), s) for v, s, _ in found), file=sys.stderr)
    return dict(points=tidy(min(found, key=lambda x: x[0])[2][0]))


def start(p, J):
    """The R at which the products of these coalitions have the identity as their mean square."""
    W = p.products(J)
    return apply((W.T @ W.conj()) * p.mask / len(J), lambda v: v ** -0.5)


def large(cell):
    """The points at 25 parties, with the shifts of the group as permutations of the parties. A shift multiplies each monomial by a root of unity, so a mean over
    all shifts keeps just the entries of a matrix between monomials of one character."""
    orders, characters = map(np.array, CHARACTERS[cell])
    group = np.array(list(np.ndindex(*orders)))
    p = Planes(cell[0], np.exp(2j * np.pi * group / orders @ characters.T))
    sign = np.array([sum((characters[t - 1] for t in m if t), 0 * orders) % orders for m in p.monomials])
    p.mask, p.shifts = (sign[:, None] == sign).all(2), np.array([np.ravel_multi_index(((group + g) % orders).T, orders) for g in group])
    return p


def orbits(p, t):
    """One set of t parties from each orbit of the shifts."""
    sets = every(len(p.U), t)
    masks = [(1 << shift)[sets].sum(1) for shift in p.shifts]
    return sets[masks[0] == np.min(masks, 0)]


def whole(p, R, S, J):
    p.whiten(R)
    return np.concatenate([p.parts(x)[1] for x in np.array_split(S, 20)]), np.concatenate([p.lacks(p.products(x))[1] for x in np.array_split(J, 10)])


def search_pools(cell):
    """Signer sets and coalitions near the worst, and weights on them. Each round takes the worst of all orbits into the pool."""
    p, rng = large(cell), np.random.default_rng(0)
    S, J = orbits(p, cell[0]), orbits(p, cell[0] - 1)
    a, b = rng.choice(len(S), 200), rng.choice(len(J), 3000)
    R, z = settle(p, start(p, J[b]), S[a], J[b], 10, 0.3, mix=99)[1], np.full(len(S) + len(J), -30.0)
    for beta in (5, 10, 20, 30, 0, 0, 0, 0, 0, 0):
        c, g = whole(p, R, S, J)
        z = np.maximum(z, np.concatenate([60 * np.log(x / x.max()) - 2 for x in (c, g)])) if not beta else np.log(np.concatenate([c, g]))
        a, b = np.argsort(-z[:len(S)])[:600], np.argsort(-z[len(S):])[:3000]
        if beta:
            R, low, z = descend(p, R, S[a], J[b], beta, 20, False), 0, np.full(len(z), -30.0)
        else:
            low, R, y = settle(p, R, S[a], J[b], 50, 0.5, np.concatenate([z[a], z[len(S) + b]]))
            z[:], z[a], z[len(S) + b] = -30, y[:len(a)] - y[:len(a)].max(), y[len(a):] - y[len(a):].max()
        print(cell, "upper", c.max() * g.max(), "lower", low, file=sys.stderr, flush=True)
    c, g = whole(p, R, S, J)
    z = np.maximum(z, np.concatenate([200 * np.log(x / x.max()) - 6 for x in (c, g)]))
    pick = lambda sets, w, n: [[int((1 << sets[i].astype(int)).sum()), round(float(w[i]), 1)] for i in np.argsort(-w)[:n]]
    return dict(points=p.U, sets=pick(S, z[:len(S)], 500), coalitions=pick(J, z[len(S):], 2500))


def from_pools(p, row):
    """Upper and lower values at 25 parties: Lambda and the lower value from the stored sets and weights, and the maxima over all orbits."""
    S, J = (np.array([[i for i in range(25) if m >> i & 1] for m, _ in row[x]]) for x in ("sets", "coalitions"))
    z = np.array([w for x in ("sets", "coalitions") for _, w in row[x]])
    low, R, _ = settle(p, settle(p, start(p, J), S, J, 15, 0.0, z)[1], S, J, 60, 0.5, z)
    c, g = whole(p, R, orbits(p, p.T), orbits(p, p.T - 1))
    return c.max() * g.max(), low, R, S, J


def read():
    rows = [json.loads(x) for x in DATA.read_text().splitlines()[1:]] if DATA.exists() else []
    return {tuple(x["cell"]): x for x in rows}


if __name__ == "__main__" and "--search" in sys.argv:
    cell = tuple(map(int, sys.argv[2:5]))
    found = search_pools(cell) if cell[1] == 25 else search_all(cell)
    rows = read() | {cell: dict(found, cell=cell, points=np.round(found["points"].view(float), 5).tolist())}
    DATA.write_text("# python3 hyperplane-sharing.py --search T N k, once for each line\n" + "".join(json.dumps(rows[c], separators=(",", ":")) + "\n" for c in CELLS if c in rows))
elif __name__ == "__main__":
    ok, rows, rng = True, read(), np.random.default_rng(1)
    optimum = {(int(T), int(N)): float(x) for T, N, x in re.findall(r"(\d+) of (\d+): C.*optimum ([\d.]+),", DATA.with_name("local-nonce-sharing.out").read_text())}
    three = lambda x, f: f"{f(x / 10 ** (floor(log10(x)) - 2)) * 10 ** (floor(log10(x)) - 2):,.{max(0, 2 - floor(log10(x)))}f}"
    print("T of N, k | M; vectors at a party | F at the stored points | no covariance gives 0.2% less there | the lower value, rounded down"
          " | root of F over the optimum | F at points that only repel each other")
    for cell in CELLS:
        (T, N, k), points, plain = cell, np.array(rows[cell]["points"]).view(complex), np.inf
        if N == 25:
            p = large(cell)
            up, low, R, S, J = from_pools(p, rows[cell])
        else:
            p, S, J = Planes(T, points), every(N, T), every(N, T - 1)
            up, low, R = fit(p, S, J)
            plain = fit(Planes(T, spread(N, k, 4)), S, J)[0] if len(S) < 5000 else np.inf
        close = up < 1.002 * low
        ok = ok and (close or rank(p, J) < p.M) and up < plain
        value = "%s | %s | %s | %.*f | %s" % (three(up, round), close if low else "the products span %d dimensions only" % rank(p, J), three(low, floor) if low else "",
                                              1 if N == 25 else 2, sqrt(up / optimum[T, N]), three(plain, round) if plain < np.inf else "")
        if N > 10:
            S, J = S[rng.choice(len(S), 4)], J[rng.choice(len(J), 4)]
        (again, held), gaps = direct(p, R, S, J), np.linalg.norm(np.vstack([p.U, 0 * p.U[:1]])[:, None] - p.U, axis=2) + np.eye(N + 1, N)
        same = abs(again / p.value(R, S, J) - 1) < 1e-6 and gaps.min() > 0.05 and abs(p.U - points).max() < 1e-4
        if cell in CHARACTERS:  # the mask equals the mean over the 25 shifts, for the products of a coalition and for the parts of a set
            w, moved = p.lacks(p.products(p.shifts[:, J[0]]))[0], p.shifts[:, S[0]]
            mean, one = ((p.P @ p.sums(x, p.parts(x)[0], np.ones(len(x)) / len(x)) @ p.P).sum(0) for x in (moved, moved[:1]))
            same = same and all(abs(x - y * p.mask).max() < 1e-6 * abs(x).max() for x, y in ((w.T @ w.conj() / 25, np.outer(w[0], w[0].conj())), (mean, one)))
        ok = ok and same and low <= up * (1 + 1e-9)
        print("%d of %d, %d | %d; %d | %s" % (T, N, k, p.M, held, value))
        print("   check: distinct nonzero points, and the same factor by the definition on %s: %s" % ("all sets" if N <= 10 else "four sets and four coalitions" + ", and the mean over shifts" * (cell in CHARACTERS), same), flush=True)
    p, S, J = Planes(5, np.exp(2j * np.pi / 3 * np.array(list(np.ndindex(3, 3))))), every(9, 5), every(9, 4)
    up, low, R = fit(p, S, J)
    p.whiten(np.diag(np.linspace(1, 2, p.M)).astype(complex))
    means, few = p.parts(S)[1].mean() * p.lacks(p.products(J))[1].mean(), settle(p, R, S[:10], J, 40, 1.0)[0]
    ok = ok and means > 1.1 * up and few < 0.95 * low
    cube = np.exp(2j * np.pi / 3 * np.array(list(np.ndindex(3, 3))) @ [[1, 0, 2], [0, 1, 2]])
    print("5 of 9 on cube roots of unity: %.2f at the points (x, y), and %.2f at (x, y, 1 / xy)" % (up, fit(Planes(5, cube), S, J)[0]))
    print("   controls at (x, y): with no lambda the two means give %.1f at a poor covariance, above the value, and ten signer sets alone certify %.1f" % (means, few))
    again = min(walk(((3, 5, 2), seed, [(b, 100) for b in (20, 60, 200, 600, 2000, 6000)], None, False))[0] for seed in range(4))
    ok = ok and abs(again / fit(Planes(3, np.array(rows[3, 5, 2]["points"]).view(complex)), every(5, 3), every(5, 2))[0] - 1) < 1e-3
    print("the search again at 3 of 5, from four starts: %.2f" % again)
    print("all checks and controls hold" if ok else "FAILED")
