"""Searches of proofs/lower-bounds/two-votes.md, sections 3 and 4, run at the sizes of ML-DSA-65.

Run: python3 two-votes-toy.py   (numpy, numba; about four minutes on four cores)

Part 1 (Theorem 4(b)): polynomials of degree 2f hold k coefficients of z at the slots of specs/freshet.md, 2f points
are seen, and a search over the free value keeps the candidates that are short at all slots. The points are uniform,
random voters, consecutive voters, or the voters that an adversary picks.
Part 2 (section 4): k coefficients of z are read from k - 1 public linear sums of them by the same search.
Part 3 (section 4): a receiver holds T whole shares of degree f, f of them false, and walks the sets with its own share.

Ideal: z is the Gaussian of section 3, its second block z2 is a Gaussian of the width in Theorem 7(a), A is uniform,
and the target w + ct is set to Az + z2. A search runs over the short values of one coefficient, which keeps the same
candidates as a search over all q values. Part 3 walks in a private random order and tests each row at the verifier's
bound. Its lies use linear algebra alone, and bound no other lie.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, erf, exp, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit

Q, ROOT, DEG, K, L = 8380417, 1753, 256, 6, 5
SIGMA, SIGMA2 = 39000, 24500
CUT, BOUND = 6 * SIGMA, 2**19 - 196 - 1  # six deviations; the verifier's bound, which section 1 puts on both blocks
N, F = 25, 8
T = 2 * F + 1
BOUNDS = {"six deviations": CUT, "the verifier's bound": BOUND}
rng = None
good = True


def check(claim, holds):
    global good
    good &= bool(holds)
    print(("ok   " if holds else "FAIL ") + claim)


def one(task):
    global rng
    seed, work, args = task
    rng = np.random.default_rng(seed)
    return work(*args)


def many(pool, row, runs, work, *args):
    """Each run has a seed of its own, so the output does not depend on the number of workers."""
    return np.array(pool.map(one, [((row, r), work, args) for r in range(runs)]))


def gauss(sigma, n):
    return np.rint(rng.normal(0, sigma, n)).astype(np.int64)


def count(k, bound):
    """Theorem 4(b): false candidates at generic points."""
    return Q * (2 * bound / Q) ** k


def stats(x):
    return x.mean(), x.std(ddof=1) / sqrt(len(x))


@njit
def search(c, u, bound):
    """The number of t in 0..2 bound at which all c[j] + u[j] t lie in 0..2 bound modulo q."""
    kept = 0
    for t in range(2 * bound + 1):
        fits = True
        for j in range(len(c)):
            if (c[j] + u[j] * t) % Q > 2 * bound:
                fits = False
                break
        kept += fits
    return kept


def false_candidates(c, u, z, bound):
    """The other coefficients are c + u t if the first one is t. This line must hold z."""
    assert ((c + u * z[0] - z[1:]) % Q == 0).all() and np.abs(z).max() <= bound
    return search((c - u * bound + bound) % Q, u, bound) - 1


def weights(xs, at):
    """Lagrange weights: p(at[r]) is the sum of out[r, i] p(xs[i])."""
    out = np.zeros((len(at), len(xs)), np.int64)
    for i, x in enumerate(xs):
        others, den = xs[:i] + xs[i + 1:], 1
        for y in others:
            den = den * (x - y) % Q
        den = pow(den, -1, Q)
        for r, a in enumerate(at):
            w = den
            for y in others:
                w = w * (a - y) % Q
            out[r, i] = w
    return out


def mul(a, b):
    """The matrix product modulo q. Halves of 12 bits keep each sum exact in floating point."""
    a, b = (a % Q).astype(float), b % Q
    low, high = ((a @ x.astype(float)).astype(np.int64) for x in (b & 4095, b >> 12))
    return (high % Q * 4096 + low) % Q


def inverse(m):
    """Inverts a stack of square matrices modulo q."""
    n = m.shape[-1]
    m = np.concatenate((m % Q, np.broadcast_to(np.eye(n, dtype=np.int64), m.shape)), axis=-1)
    for i in range(n):
        for s in np.flatnonzero(m[:, i, i] == 0):
            m[s, i] = m[s, i] + m[s, i + np.flatnonzero(m[s, i:, i])[0]]
        m[:, i] = m[:, i] * np.array([pow(int(x), -1, Q) for x in m[:, i, i]])[:, None] % Q
        factor = m[:, :, i].copy()
        factor[:, i] = 0
        m = (m - factor[:, :, None] * m[:, i][:, None, :]) % Q
    return m[:, :, n:]


def short(x, bound):
    return ((x + bound) % Q <= 2 * bound).all(axis=-1)


LAYOUTS = {
    "uniform points modulo q": lambda: rng.choice(Q - 10, 2 * F, replace=False) + 1,
    "16 random voters of 25": lambda: rng.choice(N, 2 * F, replace=False) + 1,
    "voters 1 to 16": lambda: range(1, 2 * F + 1),
    "voters 10 to 25": lambda: range(N - 2 * F + 1, N + 1),
}


@njit
def expected(u):
    """The mean number of false candidates at the cut for a Gaussian z, summed over the points of the line through 0."""
    total, v = 0.0, np.zeros(len(u) + 1)
    for t in range(1, 2 * CUT + 1):
        near = True
        for j in range(len(u)):
            v[j] = (u[j] * t + 2 * CUT) % Q - 2 * CUT
            if v[j] > 2 * CUT:
                near = False
                break
        if near:
            v[-1], p = t, 2.0  # the point at -t counts as much
            for x in v:
                p *= (erf((CUT - x) / SIGMA / sqrt(2)) + erf((CUT + x) / SIGMA / sqrt(2))) / 2
            total += p
    return total


def screen(k):
    """A random set of voters, after the false candidates that it leaves. The adversary reads this from public points."""
    seen = sorted(int(x) for x in LAYOUTS["16 random voters of 25"]())
    return expected(weights([Q - 1] + seen, [Q - 1 - s for s in range(1, k)])[:, 0].copy()), *seen


def packed(k, bound, layout):
    slots, seen = [Q - 1 - s for s in range(k)], [int(x) for x in LAYOUTS[layout]()] if layout in LAYOUTS else list(layout)
    z = gauss(SIGMA, k)
    values = np.concatenate((z, rng.integers(0, Q, T - k)))
    points = mul(weights(slots + list(range(1, T - k + 1)), seen), values)
    w = weights(slots[:1] + seen, slots[1:])  # the search reads the seen points alone
    return false_candidates(mul(w[:, 1:], points), w[:, 0], z, bound)


def part1(pool, runs=1000, sets=20000):
    print(f"Part 1: false candidates for one polynomial at f = {F}, with {runs} polynomials in each row")
    rows = [("six deviations", k, list(LAYOUTS)) for k in (2, 5, 7, 9)] + [("the verifier's bound", k, list(LAYOUTS)[:1]) for k in (5, 7, 9)]
    for name, k, layouts in rows:
        bound = BOUNDS[name]
        print(f"  k = {k}, {name}: the count gives {count(k, bound):.4g}")
        if len(layouts) > 1 and k > 2:
            best, *voters = min(many(pool, (1, k), sets, screen, k).tolist())
            layouts = layouts + [tuple(int(x) for x in voters)]
        for i, layout in enumerate(layouts):
            x = many(pool, (1, k, bound, i), runs, packed, k, bound, layout)
            mean, error = stats(x)
            layout = layout if layout in LAYOUTS else f"the best of {sets} random sets, voters " + " ".join(map(str, layout))
            print(f"    {layout}: mean {mean:.4g} +- {error:.2g}, median {np.median(x):.0f}, most {x.max()}, none in {(x == 0).sum()}")
            if i == 0 and count(k, bound) * runs > 10:
                check("the mean lies within four errors of the count", abs(mean - count(k, bound)) < 4 * error)
                check("control: the count for k - 1 misses it", abs(mean - count(k - 1, bound)) > 4 * error)
            if i == len(LAYOUTS):
                check(f"the mean lies within four errors of the sum over the points of its line, {best:.3f}", abs(mean - best) <= 4 * error + 1 / runs)


@lru_cache(maxsize=None)
def public_map(k, index):
    """A uniform map to k - 1 sums, the inverse of its last k - 1 columns, and the direction of its kernel."""
    m = np.random.default_rng((2, k, index)).integers(0, Q, (k - 1, k))
    back = inverse(m[None, :, 1:])[0]
    return m, back, -mul(back, m[:, 0]) % Q


def safe(k, index):
    """No point of the kernel but 0 lies within twice the bound, so no two vectors within the bound have the same sums."""
    zero = np.zeros(k, np.int64)
    return false_candidates(zero[1:], public_map(k, index)[2], zero, 2 * BOUND) == 0


def response(k, bound, index):
    """False candidates in each group of one response. Coefficients past the last group are shared as they are."""
    out = []
    for g, z in enumerate(gauss(SIGMA, (DEG * L // k, k))):
        m, back, u = public_map(k, g if index is None else index)
        out.append(false_candidates(mul(back, mul(m, z)), u, z, bound))
    return out


def part2(pool, maps=1000):
    print("Part 2: k coefficients from k - 1 sums. A map is safe if it leaves one candidate for every z within the verifier's bound")
    for k in (12, 11, 10, 2):
        x = np.array(pool.starmap(safe, [(k, i) for i in range(maps)]))
        share, want = x.mean(), exp(-count(k, 2 * BOUND) / 2)  # points of the kernel come in pairs
        print(f"  k = {k}, {DEG * L - DEG * L // k} shared values: {x.sum()} of {maps} uniform maps are safe, and the count gives {want * maps:.0f}")
        check("the share lies within four errors of the count", abs(share - want) <= 4 * sqrt(want * (1 - want) / maps))
        if x.any():
            y = many(pool, (2, k), 20, response, k, BOUND, int(x.argmax()))
            check(f"the first safe map reads {(y.sum(axis=1) == 0).sum()} of 20 whole responses with no false candidate", y.sum() == 0)
    for name, bound in BOUNDS.items():
        y = many(pool, (2, 2, bound), 1, response, 2, bound, None)[0]
        print(f"  control, k = 2, {name}, a new map for each of {len(y)} groups: false candidates, mean {y.mean():.0f} +- {stats(y)[1]:.0f} "
              f"(the count gives {count(2, bound):.0f}), least {y.min()}, most {y.max()}")
        check("control: with one value for two coefficients each group keeps false candidates", y.min() > 0)


SHIFT = np.subtract.outer(np.arange(DEG), np.arange(DEG))
POWERS = np.array([pow(ROOT, e, Q) for e in range(2 * DEG)])
EXPONENT = np.outer(2 * np.arange(DEG) + 1, np.arange(DEG))
FORWARD, BACKWARD = POWERS[EXPONENT % (2 * DEG)], POWERS[-EXPONENT.T % (2 * DEG)] * pow(DEG, -1, Q) % Q
SETS = np.array([(0, *s) for s in combinations(range(1, T), F)])  # place 0 is the receiver
UNIFORM, ONE, RIVAL, FITTED = "uniform payloads", "one coefficient moved", "a rival polynomial", "multiples of a vector fitted to A"


def set_weights(xs):
    """Row s holds the weights at 0 of set s, and zeros outside it."""
    ratio = np.array([[y * pow(y - x, -1, Q) % Q if x != y else 1 for y in xs] for x in xs])
    out = np.zeros((len(SETS), T), np.int64)
    for i in range(F + 1):
        w = np.ones(len(SETS), np.int64)
        for j in range(F + 1):
            w = w * ratio[SETS[:, i], SETS[:, j]] % Q
        out[np.arange(len(SETS)), SETS[:, i]] = w
    return out


def lie(kind, shares, xs, liars, a, big):
    if kind == UNIFORM:
        shares[liars] = rng.integers(0, Q, (F, DEG * L))
    if kind == ONE:
        shares[liars, 0] += rng.integers(1, Q, F)
    if kind == RIVAL:  # it meets f true points, the receiver's among them, and holds z plus a short vector
        met = [xs[i] for i in range(T) if i not in liars][:F]
        shares[liars] += weights([0] + met, [xs[i] for i in liars])[:, :1] * rng.integers(-4, 5, DEG * L)
    if kind == FITTED:  # the first five rows of A send it to (1, 0, 0, 0, 0), so 1,279 rows over Z_q send it to zero
        roots = mul(FORWARD, a[:L].reshape(L * L, DEG).T).reshape(DEG, L, L)
        d = mul(BACKWARD, inverse(roots)[:, :, 0]).T.reshape(-1)
        assert np.count_nonzero(mul(big[: DEG * L], d)) == 1
        shares[liars] += rng.integers(1, Q, (F, 1)) * d
    return shares % Q


def deal(kind):
    """What the receiver holds: the target, each payload beside A times it, and the weights of all sets in a random order."""
    a, z = rng.integers(0, Q, (K, L, DEG)), gauss(SIGMA, DEG * L)
    big = np.block([[np.where(SHIFT >= 0, p[SHIFT % DEG], -p[SHIFT % DEG]) % Q for p in row] for row in a])
    target = np.concatenate((np.zeros(DEG * L, np.int64), mul(big, z) + gauss(SIGMA2, DEG * K)))
    xs = [int(x) + 1 for x in rng.choice(N, T, replace=False)]
    liars = list(rng.choice(T - 1, F, replace=False) + 1)
    powers = np.array([[pow(x, d, Q) for d in range(F + 1)] for x in xs])
    shares = lie(kind, mul(powers, np.vstack((z, rng.integers(0, Q, (F, DEG * L))))), xs, liars, a, big)
    return z % Q, target, np.hstack((shares, mul(shares, big.T))), set_weights(xs)[rng.permutation(len(SETS))]


def assemble(kind, rows, among):
    """One walk over all sets. The private rows are drawn from the last ones of the 2,816 rows of z and Az."""
    z, target, both, w = deal(kind)
    picked = both.shape[1] - 1 - rng.choice(among, rows, replace=False)
    first = np.flatnonzero(short(mul(w, both[:, picked]) - target[picked], BOUND))
    full, true = [], []
    for part in np.array_split(first, len(first) // 500 + 1):
        values = mul(w[part], both)
        full += list(short(values - target, BOUND))
        true += list((values[:, : DEG * L] == z).all(axis=1))
    assert full == true and any(full)  # the full test keeps z and nothing else
    return full.index(True) + 1, full.count(False), full.count(True)


def alone(kind):
    """No private rows: the false sets with a short response, their distinct responses, and those that the rows of Az pass too."""
    z, target, both, w = deal(kind)
    kept, passed = [], 0
    for part in np.array_split(w, 26):
        values = mul(part, both[:, : DEG * L])
        false = short(values, BOUND) & (values != z).any(axis=1)
        kept += [row.tobytes() for row in values[false]]
        passed += short(mul(part[false], both[:, DEG * L:]) - target[DEG * L:], BOUND).sum()
    return len(kept), len(set(kept)), passed


def chance(rows, among, bad):
    """The chance that a false set passes, if it is uniform on the bad rows and true on the others."""
    p = (2 * BOUND + 1) / Q
    return sum(comb(bad, j) * comb(among - bad, rows - j) * p**j for j in range(rows + 1)) / comb(among, rows)


def part3(pool):
    image, whole = DEG * K, DEG * (K + L)
    print(f"Part 3: {len(SETS)} sets at N = {N}, f = {F}; a full test takes {F + 1} x {whole} products")
    plays = [(kind, 12, image, 0, 200) for kind in (UNIFORM, ONE, RIVAL)] + [(FITTED, 12, image, DEG * L - 1, 400)]
    plays += [(kind, 24, whole, DEG * L - 1, 200) for kind in (ONE, FITTED)]
    for i, (kind, rows, among, zeros, runs) in enumerate(plays):
        until, false, true = many(pool, (3, i), runs, assemble, kind, rows, among).T
        want = (len(SETS) - 1) * chance(rows, among, among - zeros)
        print(f"  {kind}; {rows} rows of {among}, on {zeros} of which the lie is zero; {runs} runs")
        print("    full tests up to the first pass: mean {:.4g} +- {:.2g}".format(*stats(until))
              + f", median {np.median(until):.0f}, most {until.max()}, one in {(until == 1).sum()} runs")
        print("    false sets that reach the full test in a whole walk: mean {:.4g} +- {:.2g}".format(*stats(false))
              + f" (the count gives {want:.3g}), most {false.max()}, over half of all sets in {(false > len(SETS) / 2).sum()} runs")
        print(f"    sets that give z: least {true.min()}, median {np.median(true):.0f}, most {true.max()}")
        if want > 1:
            check("the mean lies within four errors of the count", abs(false.mean() - want) < 4 * stats(false)[1])
        else:
            check("false sets reach the full test in under one run of fifty", (false > 0).mean() < 0.02)
    print("  no private rows, 40 runs of each lie: false sets that shortness alone keeps; their distinct responses; those that the full test keeps")
    for i, kind in enumerate((UNIFORM, ONE, RIVAL, FITTED)):
        sets, distinct, passed = many(pool, (4, i), 40, alone, kind).T
        print(f"    {kind}: {sets.min()} to {sets.max()}; {distinct.min()} to {distinct.max()}; {passed.sum()} in all runs")
        check("the full test keeps no false set", passed.sum() == 0)
        if kind in (ONE, RIVAL):
            check("control: shortness alone keeps false responses in each run", distinct.min() > 0)


search(np.zeros(1, np.int64), np.zeros(1, np.int64), 1), expected(np.ones(1, np.int64))  # compiled once, before the workers start
with Pool(4) as workers:
    part1(workers)
    part2(workers)
    part3(workers)
print("all checks hold" if good else "a check failed")
