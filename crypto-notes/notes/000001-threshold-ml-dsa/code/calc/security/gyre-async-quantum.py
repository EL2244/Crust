"""Counts, terms and toys of proofs/gyre-async-quantum.md.

Run: python3 gyre-async-quantum.py
"""
import itertools
from math import ceil, comb, log2, sqrt

import numpy as np

add = lambda *t: max(t) + log2(sum(2.0 ** (x - max(t)) for x in t))  # log2 of a sum of powers of two
LQ = log2(8380417)
up = lambda x: ceil(x * 10 - 1e-9) / 10  # bounds round up to a tenth
lg = lambda x: (x - 1).bit_length()
PARTS = 32
degree = lambda t, n, f: 12 if t + min(f, n - t) <= 38 else 16  # the degree e of the field of checks


def rates(t, f, m, pi=28, pid=14, lgu=21):
    """The rows of Table 2, times q^e, for m members. pid bounds the rounds of a dealing's proof."""
    ns = comb(f + 1 + m - t, f + 1)
    return [(pid + (m - f - 2) * m * lgu) * ns, (m - f - 2) * lg(f + 1) * ns, 3 * ns, pi, 3, pi * m, lg(f + 1)]


def eps1(t, n, f):
    a = min(f, n - t)
    return max(log2(max(rates(t, f, m))) for m in range(t, t + a + 1)) - (12 if t + a <= 38 else 16) * LQ


def eps_e(t, n, f):
    a = min(f, n - t)
    return log2(28 * (t + a) ** 2 * comb(f + a + 1, a)) - (12 if t + a <= 38 else 16) * LQ


entries = lambda m, f: 7 + 3 * m * (1 + (f + 1) * (2 * (f + 1) + 2 ** lg(m) + 1))
shapes = [(t, n, f) for n in range(3, 129) for f in range(1, n) for t in range(2 * f + 1, n + 1)]
tops = {(t, min(f, n - t), f) for t, n, f in shapes}
ELL = max(entries(t + a, f) for t, a, f in tops)
NU = sum(range(3, 129))
worst = max(shapes, key=lambda s: eps1(*s))
print("Counts of the hash chain over %d shapes" % len(shapes))
print("  entries outside parts: at most %d, under 2^%.1f" % (ELL, up(log2(ELL))))
print("  names of a DEAL, one for each reading and place: %d; of a header: %d; of call 0 of a chain: %d" % (NU, 16 * 127 + 3, 1 + 3 + 128))
print("  root of (R + l) nu + 2: 2^%.3f; root of nu + 1: %.2f" % (log2((PARTS + ELL) * NU + 2) / 2, sqrt(NU + 1)))
print("  largest eps_luck: 2^%.2f at (T, N, f) = %s; eps_luck <= eps_e on all shapes: %s"
      % (eps1(*worst), worst, all(eps1(*s) <= eps_e(*s) for s in shapes)))
print("  control, with no majority rule a DEAL names up to %d headers" % sum(m * m for m in range(3, 129)))
print("  control, shapes at which an honest dealer may have under f + 1 goods of others outside C: %d; with any members but the dealer: %d"
      % (sum(t - f - 1 < f + 1 for t, n, f in shapes), sum(t - 1 < f + 1 for t, n, f in shapes)))


def terms(q, d, n, e1, nid=80, nd=None, e=12):
    """All as base-2 logarithms. nd is the cap on twin dealings, or None with no copies, and e is the degree of the field."""
    s, pi = add(q, n), q + d
    mu = -256 if nd is None else max(-256, nd - e * LQ)
    rho = (s - 512) / 2
    a = add(1 + pi / 2 + add(e1 / 2, 18 + rho), n + log2(91) + rho)
    chain = 2 * add(a, add(n + e1, 1 + a + (n + e1) / 2) / 2)
    seed = 2 * add(1 + (pi + nid) / 2, add(n + nid, 2 * nid - 1) / 2) - 512
    key, fresh = 2 * add(1 + pi / 2, n / 2) + mu, s + mu
    return dict(chain=chain, seed=seed, key=key, fresh=fresh, total=add(chain, seed, 2 * add(key / 2, fresh / 2)),
                digests=2 * (1 + pi / 2 + 18 + rho), collide=2 * add(1.5 + pi / 2, n) + s - 512)


def void(d, *rest):
    lo, hi = d, 256.0
    while hi - lo > 0.01:
        q = (lo + hi) / 2
        lo, hi = (q, hi) if terms(q, d, *rest)["total"] < 0 else (lo, q)
    return lo


SIZES = [(3, 5, 1), (7, 10, 3), (17, 25, 8), (26, 38, 12), (67, 100, 33), (86, 128, 42)]
print("\nTerms, log2, at 2^80 classical calls and 2^80 identity keys, all advantages 0")
print("  eps_luck:", ["%d of %d: %.1f" % (t, n, up(eps1(t, n, f))) for t, n, f in SIZES])
for q, d in ((96, 64), (128, 40), (128, 64)):
    r = terms(q, d, 80, eps1(*SIZES[0]))
    print("Q = 2^%d, d = 2^%d: key %.1f, set %.1f, seed %d, digests in chain %d, collisions alone %d"
          % (q, d, up(r["key"]), up(r["fresh"]), ceil(r["seed"]), ceil(r["digests"]), ceil(r["collide"])))
    for t, n, f in SIZES:
        r = terms(q, d, 80, eps1(t, n, f))
        print("  %d of %d: chain %.1f, all %.1f, with 2^30 twin dealings %.1f, void from 2^%.1f"
              % (t, n, up(r["chain"]), up(r["total"]), up(terms(q, d, 80, eps1(t, n, f), 80, 30, degree(t, n, f))["total"]), void(d, 80, eps1(t, n, f))))
print("twin dealings cost nothing up to 2^%.2f at e = 12 and 2^%.2f at e = 16" % (12 * LQ - 256, 16 * LQ - 256))
print("no query in superposition, 2^80 and 2^128 classical calls, 17 of 25: %.1f, %.1f"
      % tuple(up(terms(-999, 0, n, eps1(17, 25, 8))["total"]) for n in (80, 128)))
print("control: the classical rate must read -238.37 at (26, 38, 12): %.2f" % eps_e(26, 38, 12))


def root_gap(rng, classes, size, calls, layers):
    """Cells with one-bit values and phase queries on one slot beside a qubit of memory. Random unitaries read the draws so far.
    calls lists the class of each call, layers the queries before the first call and after each. The best event gives the gap
    sqrt(p_0) - sqrt(p_1)."""
    cells, dim = classes * size, classes * size * 2
    turn = {}

    def unitary(key):
        if key not in turn:
            turn[key] = np.linalg.qr(rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)))[0]
        return turn[key]

    def run(table, draws, fresh):
        v, table = unitary("start")[:, 0], list(table)
        for j, k in enumerate(layers):
            if j:
                table[draws[j - 1]] = table[draws[j - 1]] if fresh is None else fresh[j - 1]
            for i in range(k):
                v = unitary((draws[:j], i)) @ (np.repeat([(-1) ** y for y in table], 2) * v)
        return np.outer(v, v.conj())
    pairs = []
    for draws in itertools.product(*[range(c * size, (c + 1) * size) for c in calls]):
        tables = list(itertools.product((0, 1), repeat=cells))
        news = list(itertools.product((0, 1), repeat=len(calls)))
        w = 1 / size ** len(calls) / len(tables)
        pairs.append((w * sum(run(h, draws, None) for h in tables), w / len(news) * sum(run(h, draws, y) for h in tables for y in news)))
    best = 0
    for lam in np.geomspace(1, 64, 60):
        p0 = p1 = 0
        for r0, r1 in pairs:
            val, vec = np.linalg.eigh(r0 - lam * r1)
            keep = vec[:, val > 1e-12]
            p0, p1 = p0 + np.trace(keep.conj().T @ r0 @ keep).real, p1 + np.trace(keep.conj().T @ r1 @ keep).real
        best = max(best, sqrt(max(p0, 0)) - sqrt(max(p1, 0)))
    return best


def undo(size, calls):
    """One phase query on a class in uniform superposition, calls on this class, the same query again, and a test for the first state."""
    miss = lambda k: (1 - k / size) ** calls  # no call meets k given cells
    same1, same2 = miss(1), miss(2)  # a sign has mean 0 once its cell has been drawn
    return 1 - sqrt(1 / size + (1 - 1 / size) * same2), same1


def lost(rng, classes, size, plan, aimed):
    """The weight that the projections of the proof would remove, on a joint state over all tables. Each step of plan is a query,
    a measurement of the memory qubit and a call on a class that the outcome picks among those listed. aimed puts the slot on that class."""
    cells, dim = classes * size, classes * size * 2
    sign = np.array([np.repeat([(-1) ** y for y in h], 2) for h in itertools.product((0, 1), repeat=cells)])

    def walk(psi, steps, used):
        if not steps:
            return 0.0
        u = np.linalg.qr(rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)))[0]
        if aimed:
            psi = np.zeros_like(psi) + np.linalg.norm(psi) / sqrt(len(psi)) * np.array(
                [1 / sqrt(size) if i % 2 == 0 and i // 2 // size == steps[0][0] else 0 for i in range(dim)])
        psi = sign * (psi if aimed else psi @ u)
        total = 0.0
        for bit in (0, 1):
            part = psi * (np.arange(dim) % 2 == bit)
            free = [c for c in steps[0] if c not in used] or list(steps[0])
            c = free[bit % len(free)]
            cube = part.reshape((2,) * cells + (dim,))
            total += sum(np.linalg.norm(cube - cube.mean(axis=x, keepdims=True)) ** 2 for x in range(c * size, (c + 1) * size)) / size
            total += walk(part, steps[1:], used | {c})  # the draw only splits the branch, so its parts are followed as one
        return total
    start = np.ones((2 ** cells, 1)) / sqrt(2 ** cells) * np.eye(dim)[0]
    return walk(start.astype(complex), plan, frozenset())


rng = np.random.default_rng(1)
print("\nToy for Lemma 1, the weight in the proof over its bound, classes of 3 cells that a measurement picks")
print("  three classes, one call each: largest of 40 random runs %.2f; one aimed query %.2f"
      % (max(lost(rng, 3, 3, [(0, 1, 2)] * 3, False) for _ in range(40)), lost(rng, 3, 3, [(1,)], True) * 3))
print("  control, six calls on one class that is counted once: %.2f" % (lost(rng, 1, 3, [(0,)] * 6, False) / (6 / 3)))
print("Toy for Lemma 1, exact states, the best event")
gaps = [root_gap(rng, 2, 3, (0, 1), (1, 1, 1)) for _ in range(6)]
print("  two classes of 3 cells, one call each, 3 queries: largest gap of 6 random runs %.2f; bound with the 2 queries before the last call %.2f"
      % (max(gaps), sqrt(2 / 3)))
for size, calls in ((64, 1), (64, 16), (64, 64)):
    print("  one class of %d cells, 2 queries, %d calls: gap %.3f; bound %.3f; bound if the class were counted once %.3f"
          % (size, calls, undo(size, calls)[0], min(1, sqrt(2 * calls / size)), sqrt(2 / size)))
ang = np.linspace(0, np.pi, 20001)
tilt = np.arccos(1 - 2 / 64)  # the angle by which a changed sign at the drawn cell turns the state
print("  one class of 64 cells, one query before one call, the best test in the plane: gap %.3f; bound %.3f"
      % (max(abs(np.cos(ang)) - np.sqrt((np.cos(ang) ** 2 + np.cos(ang + tilt) ** 2) / 2)), sqrt(1 / 64)))
print("  control: the last column must fail from 16 calls on:", [undo(64, c)[0] > sqrt(2 / 64) for c in (1, 16, 64)])


def best_name(p, f, shown):
    """A key of degree f over the field of p, shown at the places in shown. The best chance to name its value at 0 or at a place not shown."""
    seen = {}
    for g in itertools.product(range(p), repeat=f + 1):
        at = lambda x: sum(c * x ** i for i, c in enumerate(g)) % p
        row = seen.setdefault(tuple(at(x) for x in shown), {})
        for x in range(5):
            if x not in shown:
                row[x, at(x)] = row.get((x, at(x)), 0) + 1
    return sum(max(r.values()) for r in seen.values()) / p ** (f + 1)


print("\nToy for step 4, a key of degree 2 over the field of 7")
print("  shown at 2 places: %.3f (1/7 is %.3f); control, shown at 3 places: %.3f" % (best_name(7, 2, (1, 2)), 1 / 7, best_name(7, 2, (1, 2, 3))))
