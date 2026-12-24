"""Glaze with a lean statement: six items of section 7 of proofs/glaze-lean.md, played at the true sizes.

Run: python3 attacks-glaze-lean-rules.py   (two to three minutes on four cores)
Real: the prime P, both tests of Table 1 with the table for G, the ranges of Table 2 on norm, pad and cut at the row 8 of 8, kappa at the roots,
the tie, and the map of a batch of correlations (proofs/glaze-vole.md, step 3) with its 136 places and values.
Ideal: the argument. It holds the values that were committed, a witness is a sent difference plus its mask, and a proof passes if the
equations that a part names hold, or in part 3 their five hashed combinations. Parts 1 and 2 play the test and the row on the norm, and no cut or score.
A hash seeds a generator that gives its values. A challenge is a random admissible one, a rotation is a Haar matrix under the dithered rounding,
masks y, rests and directions come from rounded normal values, a radius needs no shell, kappa is designed in floating point, and trials have no cap.
Each part prints the move with its rule dropped, and the same move under the rule as a control. In part 2 the toss seed is not enough:
the hash for G must also lack content and challenge, which follow the toss.
"""
import hashlib
import importlib
import sys
from math import cosh, exp, isqrt, log, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from sympy import ZZ
from sympy.ntheory import sqrt_mod
from sympy.polys.matrices import DomainMatrix

from _mldsa65 import report

P, R, DIM, UNIT = 240 * 8380417 * 2**13 + 1, 4101, 257, log(2) / (3 * 2**37)
big = lambda x: np.asarray(x).astype(object)
centre = lambda x: (x + P // 2) % P - P // 2
hashed = lambda *parts: np.random.default_rng(int.from_bytes(hashlib.shake_256(repr([[int(v) for v in np.ravel(x)] for x in parts]).encode()).digest(32), "little"))
residues = lambda rng, *shape: big(rng.integers(0, P, shape))


class Test:
    """A row of Table 1."""

    def __init__(t, name, m, s, g, M, dmax, bits, signed):
        t.name, t.m, t.s, t.M, t.dmax, t.bits, t.signed, t.sigma = name, m, s, M, dmax, bits, signed, g * s * R
        t.bound, t.values = 441 * m * t.sigma**2 // 400, np.arange(-7 * s, 7 * s + 1)
        mass = np.exp(-t.values**2 / (2 * s * s))
        t.table = np.cumsum(np.floor(mass / mass.sum() * 2**32)).astype(np.int64)

    def matrix(t, *parts):
        """Step 2. A word of 32 bits at or above the sum of the masses is drawn again."""
        words = hashed(*parts).integers(0, 2**32, t.m * DIM + 64)
        return t.values[np.searchsorted(t.table, words[words < t.table[-1]][:t.m * DIM], "right")].reshape(t.m, DIM)

    def short(t, a): return any(sum(centre(d * int(x))**2 for x in a) < P for d in range(1, t.dmax + 1))
    def fits(t, z): return max(abs(z)) < 2**(t.bits - 1) and sum(int(x)**2 for x in z) <= t.bound
    def mask(t, rng): return np.rint(rng.standard_normal(t.m) * t.sigma).astype(np.int64)

    def accepts(t, a, y, e, G, z):
        """Step 4, and the equations of the test."""
        return t.fits(z) and e * e % P == 1 and not ((big(y) + e * (big(G) @ big(a)) - big(z)) % P).any()

    def prove(t, rng, a, u, *statement):
        """Steps 1 to 3. It gives d, G and z of the kept trial, and each dropped d, which the rule erases."""
        dropped = []
        while True:
            y, e = t.mask(rng), int(rng.choice([-1, 1])) if t.signed else 1
            d = (np.append(y, e)[:len(u)] - u) % P
            G = t.matrix(*statement, d)
            v = G @ a
            z, s2 = y + e * v, float(t.sigma)**2
            ratio = exp(v @ v / 2 / s2) / cosh(float(z @ v.astype(float)) / s2) if t.signed else exp(v @ v / 2 / s2 - float(z @ v.astype(float)) / s2)
            if rng.random() < ratio / t.M and t.fits(z) and abs(z).max() <= 4 * t.sigma:
                return d, G, z, dropped
            dropped.append(d)


HASH, SIGNED = Test("hash-based", 101, 32, 60, 8, 3, 26, False), Test("signed", 44, 256, 14, 2, 32, 27, True)
gap = lambda a: (R * R - sum(int(x)**2 for x in a)) % P


def direction(rng, n=DIM):
    a = rng.standard_normal(n)
    return np.rint(4096 * a / np.linalg.norm(a)).astype(np.int64)


def long_direction(rng):
    """Two long entries whose squares cancel modulo P, so that the row on the norm holds."""
    x = int(rng.integers(P))
    return np.concatenate([[x, x * sqrt_mod(P - 1, P) % P], direction(rng, DIM - 2)])


def echelon(A, b):
    """The rows of A x = b modulo P in reduced form, with the leading and the free columns."""
    M, lead = [list(r) + [v] for r, v in zip(A % P, b % P)], []
    for c in range(A.shape[1]):
        i = len(lead)
        j = next((j for j in range(i, len(M)) if M[j][c]), None)
        if j is not None:
            M[i], M[j] = M[j], M[i]
            M[i] = [v * inverse % P for inverse in [pow(M[i][c], -1, P)] for v in M[i]]
            M = [r if k == i or not r[c] else [(v - r[c] * w) % P for v, w in zip(r, M[i])] for k, r in enumerate(M)]
            lead.append(c)
    return big(M[:len(lead)]), lead, [c for c in range(A.shape[1]) if c not in lead]


def fill(M, lead, free, values, constant=1):
    x = big(np.zeros(len(lead) + len(free), int))
    x[free], x[lead] = values, (constant * M[:, -1] - M[:, free] @ big(values)) % P
    return x


def solve(A, b):
    """One solution with the free values at one, and a vector of the kernel."""
    M, lead, free = echelon(A, b)
    return fill(M, lead, free, [1] * len(free)), fill(M, lead, free, [0] * (len(free) - 1) + [1], 0)


def small(A, b, rows, size):
    """A solution that is short on the free values and on these leading ones, by lattice reduction."""
    M, lead, free = echelon(A, b)
    n = len(rows) + len(free)
    basis = [[P * (i == j) for j in range(n + 1)] for i in range(len(rows))]
    basis += [[*-M[rows, c], *(int(c == j) for j in free), 0] for c in free] + [[*M[rows, -1], *[0] * len(free), size]]
    found = DomainMatrix([[ZZ(int(x)) for x in r] for r in basis], (n + 1, n + 1), ZZ).lll().to_Matrix().tolist()
    best = next((r for r in found if abs(r[n]) == size), [0] * n + [size])
    return centre(fill(M, lead, free, [int(x * best[n] // size) for x in best[len(rows):n]]))


# 1. The width of z. The cheater tries one value of d after another.
def width(job):
    t, seed, calls = job
    rng = np.random.default_rng(seed)
    a, u, count = long_direction(rng), rng.integers(0, P, t.m + t.signed), np.zeros(3, int)
    assert gap(a) < 2**17 and not t.short(a)
    wraps = lambda z: (z.astype(np.uint64)**2).sum(dtype=np.uint64)
    d, G, z, _ = t.prove(rng, direction(rng), u, seed)
    assert wraps(z) <= t.bound      # an honest z passes on such a build
    for _ in range(calls):
        y = t.mask(rng)
        z = centre(y + t.matrix(seed, a, (np.append(y, 1)[:len(u)] - u) % P) @ centre(a))
        count += int(wraps(z)) <= t.bound, int(wraps(z).astype(np.int64)) <= t.bound, int(wraps(z)) <= t.bound and abs(z).max() < 2**(t.bits - 1)
    return count


# 2. Vector OLE. A batch maps the values at 136 places to new positions.
LENGTH = 122849


def batch(rng, positions):
    """The matrix from the values of the noise to these positions, for a seed and places that the prover picks."""
    ends = np.arange(35) * LENGTH // 34
    places, h = ends[:-1] + rng.integers(0, 3613, (4, 34)), rng.integers(0, P, (3, LENGTH))
    first = positions[:, None] == places[0]
    return big(np.concatenate([first, *(h[b][(positions[:, None] - places[b + 1]) % LENGTH] for b in range(3))], 1))


def vole(job):
    drop, seed = job
    t, rng, leaf = SIGNED, np.random.default_rng(seed), 275
    M = batch(rng, int(rng.integers(LENGTH - 500)) + np.arange(leaf + t.m + 1))
    d, z, more = residues(rng, t.m + 1), big(t.mask(rng) // 2), np.append(rng.integers(0, 2, 10), residues(rng, 8))      # z lies well inside the bound; more: bits of the indices, shares
    ahead = rng.integers(0, 2**62, 6)      # pool, k, prover, verifier, and the score and share that the cheater picks
    after = lambda: rng.integers(0, 2**62, 3)      # toss seed, content and challenge, which hold honest bytes from the toss on
    matrix = lambda d0, x: t.matrix(ahead, x[{"toss": 1, "all three": 3}.get(drop, 0):], d0, d)
    if drop in ("late", "none, late"):      # the leaf stands on a batch that has ended, and a second batch follows the hash
        w, u = np.append(big(long_direction(rng)), more), M @ residues(rng, 136) % P
        G = matrix((w - u[:leaf]) % P, after())
        late = batch(rng, np.arange(t.m + 1))
        values = solve(late, np.append(z - big(G) @ w[:DIM], 1) - d)[0]
        ye = (d + (late @ values if drop == "late" else u[leaf:])) % P
    else:      # the cheater fits the batch to the matrix that it forms before the toss, on a guess of what follows
        d0 = residues(rng, leaf)
        G = big(matrix(d0, after()))
        one, line = solve(np.concatenate([M[leaf:-1] + G @ M[:DIM], M[-1:], M[DIM:leaf]]), np.concatenate([z - G @ d0[:DIM] - d[:-1], 1 - d[-1:], more - d0[DIM:]]))
        a0, a1 = (d0[:DIM] + M[:DIM] @ one) % P, M[:DIM] @ line % P
        A, B = a1 @ a1 % P, a0 @ a1 % P
        root = next(x for g in range(99) for x in [sqrt_mod((B * B - A * (a0 @ a0 + g - R * R)) % P, P)] if x)
        values = (one + (root - B) * pow(A, -1, P) * line) % P
        w, ye = (d0 + M[:leaf] @ values) % P, (d + M[leaf:] @ values) % P
        G = matrix(d0, after())
    assert values.all() and gap(w[:DIM]) < 11**5 and not t.short(w[:DIM]) and (w[DIM:] == more).all()
    return t.accepts(w[:DIM], ye[:-1], ye[-1], G, z)


# 3. z in the hash of the later coins. The row on the score is false by 1.5 nats, and all other rows but those of the test hold.
def later(job):
    t, reads, seed = job
    rng = np.random.default_rng(seed)
    a, u, error, n = direction(rng), rng.integers(0, P, t.m + t.signed), round(1.5 / UNIT), 15
    d, G, z, _ = t.prove(rng, a, u, seed)
    coins = lambda z: residues(hashed(seed, d, z if reads else 0), 5, t.m + 1)
    C = coins(z)
    move = small(C[:, :n], error * C[:, -1], range(5), 2**15).astype(np.int64)
    sent = z + np.append(move, np.zeros(t.m - n, np.int64))
    values = np.append(big(z - sent), error)      # the rows y + e G a - z of the test, and the row on the score
    return t.fits(sent) and not (coins(sent) @ values % P).any(), int(abs(move).max())


# 4. Dropped trials are erased. The cheaters read each dropped d from a log.
def logged(job):
    t, verifiers, seed, blocks = job
    rng, out = np.random.default_rng(seed), []
    for b in range(blocks):
        a, guess = direction(rng), np.zeros((2, DIM))
        for j in range(verifiers):
            d, G, z, log_ = t.prove(rng, a, rng.integers(0, P, t.m + t.signed), seed, b, j)
            steps = [centre(x - d) for x in log_]      # the mask cancels
            e = next((-x[-1] // 2 for x in steps if x[-1]), 0) if t.signed else 1      # a dropped sign that differs shows the kept one
            guess += sum((e * G.T @ (z + x[:t.m]).astype(float) for x in steps), np.zeros(DIM)), G.T @ z.astype(float)
        out.append(guess @ a / np.maximum(np.linalg.norm(guess, axis=1), 1) / np.linalg.norm(a))
    return out


# 5 and 6. The key block and the tie, on the scale of one cut at 8 of 8.
B, D = 0.089, 2**21
M0 = -(-3981 * 89 // 10000)
BOUND = int(6 * D / (M0 * log(2)) * B)
PSI = next(z for g in range(2, 99) for z in [pow(g, (P - 1) // 512, P)] if pow(z, 256, P) == P - 1)
AT = big([[pow(PSI, (2 * j + 1) * i % 512, P) for i in range(256)] for j in range(256)])      # row 255 - j is the inverse of row j
HAT = (AT[:128, :128] + np.concatenate([AT[:128, :1] * 0, AT[:127:-1, 1:128]], 1)) % P      # kappa_0..127 to its values at 128 roots


sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
ROW = next(r for r in importlib.import_module("_glaze_rows").table_3() if (r.t, r.n) == (8, 8))
TURN = np.exp(1j * np.pi * np.arange(256) / 256)


def kappa(rng):
    """Steps 1 and 2 of the key check in specs/glaze.md, on a rest of Glaze's widths. Floor and cut do not bind here."""
    rest = np.rint(rng.standard_normal((11, 256)) * np.repeat([7.2, 1.475], [5, 6])[:, None])
    gamma = (abs(np.fft.fft(rest * TURN))**2 / np.repeat([float(v) for v in ROW.draw_variances], [5, 6])[:, None]).sum(0)
    target = BOUND / B * np.sqrt(gamma / (1 - float(ROW.omega2)))
    k = np.rint((np.fft.ifft(target) / TURN).real)
    k[0] += np.ceil((target - np.fft.fft(k * TURN).real).max()) + 1
    return big(k[:128].astype(np.int64))


def challenge(rng):
    while True:
        c = np.zeros(256, np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        if ((abs(np.fft.fft(c * TURN))**2 - 49)**2).mean() <= 44.76**2:
            return c


def score(hat, c, f, radius):
    """The score in nats that the rows on pad, cut and score prove, or None if the range of the pad or of the cut is missed."""
    cz, fz = AT @ big(c) % P, AT @ big(f[:256]) % P
    norm = (cz[:128] * cz[:127:-1] * hat * hat).sum() * pow(128, -1, P) % P
    phi = (cz[:128] * fz[:127:-1] + cz[:127:-1] * fz[:128]) * pow(256, -1, P) % P
    room = (BOUND**2 - norm) % P
    root = isqrt(room)
    n1 = (centre((hat * phi).sum() + root * int(f[256])) + D // 2) // D
    return -M0 * radius * n1 * UNIT - B * B / 2 if root < 2**16 and abs(n1) <= 1130059 else None


def tie(job):
    seed, attempts = job
    rng = np.random.default_rng(seed)
    key, nu, seventh = HAT @ kappa(rng) % P, residues(rng, 4), big([BOUND // 2 * pow(7, -1, P) % P] * 128)
    Y = residues(rng, 4, 128)      # the toss follows the key block (key, nu) and the blocks (seventh, nu)
    t = (nu + Y @ key) % P
    holds = lambda difference, hat: not ((nu + difference + Y @ hat - t) % P).any()
    out = []
    for _ in range(attempts):
        q, r = np.linalg.qr(rng.standard_normal((DIM, DIM)))
        a, c, radius = direction(rng), challenge(rng), round(1024 * sqrt(rng.chisquare(DIM)))
        f = np.floor(q * np.sign(np.diag(r)) * 2**14 + rng.random((DIM, DIM))).astype(np.int64) @ a
        assert gap(a) < 2**17
        for_ = lambda difference, hat: score(hat, c, f, radius) if holds(difference, hat) else None
        out.append((for_((t - nu - Y @ seventh) % P, seventh), for_(0, seventh), for_(0, key)))
    return out


def pools(job):
    count, fresh, seed = job
    rng = np.random.default_rng(seed)
    secret, nu, rows, t = kappa(rng), residues(rng, 4), [], []
    for _ in range(count):
        nu, Y = residues(rng, 4) if fresh else nu, residues(rng, 4, 128)
        rows.append(Y @ HAT % P)
        t.append((nu + Y @ (HAT @ secret)) % P)
    A, b = (np.concatenate([y - x[0] for y in x[1:]]) for x in (rows, t))      # one nu cancels in differences
    return bool((small(A, b, range(1, 1 + (count < 33) * 10), 64) == secret).all())


def line(kind, text, count, of, words=("passes", "fails")): report(kind, "%s: %d of %d" % (text, count, of), count == of if kind == "event" else count, words)


if __name__ == "__main__":
    with Pool(4) as pool:
        print("1. The width of z: a direction that is not short, in 80,000 hash calls")
        for t in (HASH, SIGNED):
            n = sum(pool.map(width, [(t, s, 10000) for s in range(8)]))
            print("   %s test: b^2 / 2^64 gives %.1f passes, one in 2^%.1f" % (t.name, 80000 * t.bound / 2**64, 64 - log(t.bound, 2)))
            for kind, count, text in zip(("event", "event", "control"), n, ("squares of centred residues in unsigned words that wrap", "in signed words", "in unsigned words, with the width of Table 1")):
                report(kind, "%s: %d" % (text, count), count, ("passes the test", "fails"))
        print("2. Vector OLE, signed test: a direction that is not short. Both cuts would then lie in range once in 2^%.0f attempts" % -log(4 * 32 * 11**10 * 885780 * 21961 / P**2, 2))
        for kind, drop, text in (("event", "late", "positions of y from a batch that ends after the hash for G"), ("control", "none, late", "the same move on the positions that List named"),
                                 ("event", "all three", "the hash for G reads no toss seed, content or challenge"),
                                 ("control", "toss", "it lacks the toss seed alone"), ("control", "none", "it reads all three")):
            line(kind, text, sum(pool.map(vole, [(drop, s) for s in range(4)])), 4, ("passes the test", "fails"))
        print("3. Later coins: a score that is 1.5 nats off, with 15 entries of z moved by lattice reduction")
        for t in (HASH, SIGNED):
            for kind, reads in (("event", False), ("control", True)):
                got = pool.map(later, [(t, reads, s) for s in range(4)])
                line(kind, "%s test, coins %s z, moves up to 2^%.1f" % (t.name, "read" if reads else "do not read", log(max(x for _, x in got), 2)), sum(x for x, _ in got), 4)
        print("4. Dropped trials: mean correlation of the guess with the direction of a block")
        for t, verifiers, blocks, alone in ((HASH, 1, 200, "kept trials alone"), (SIGNED, 16, 50, "kept trials alone, whose signs stay hidden")):
            x = np.concatenate(pool.map(logged, [(t, verifiers, s, blocks) for s in range(8)]))
            for kind, i, text in (("event", 0, "the log"), ("control", 1, alone)):
                mean, error = x[:, i].mean(), x[:, i].std() / sqrt(len(x))
                report(kind, "%s test, %d blocks with %d test(s) each, from %s: %.3f +- %.3f" % (t.name, len(x), verifiers, text, mean, error), mean > 5 * error, ("shows", "does not show"))
        print("5. Blocks that hold kappa = p / 7 with p = %d (b = %d, m0 = %d). True scores have the deviation %.3f nat" % (BOUND // 2, BOUND, M0, B))
        got = sum(pool.map(tie, [(s, 75) for s in range(8)]), [])
        for kind, i, text in (("event", 0, "a difference at the places of nu"), ("control", 1, "no difference there"), ("control", 2, "for comparison, the kappa of the key block")):
            s = np.array([x[i] for x in got if x[i] is not None])
            high = s[s > 0.6]
            span = ", from %.2f to %.2f" % (high.min(), high.max()) if len(high) else ""
            report(kind, "%s: %d of 600 attempts meet tie and ranges, and %d prove over 0.6 nat%s" % (text, len(s), len(high), span), len(high), ("a false score", "none"))
        print("6. One nu for several pools: the 128 coefficients of kappa from the values t")
        for kind, count, fresh, text in (("event", 33, False, "one nu, 33 pools, linear algebra"), ("control", 33, True, "a fresh nu, 33 pools"),
                                         ("event", 28, False, "one nu, 28 pools, lattice reduction"), ("control", 28, True, "a fresh nu, 28 pools")):
            line(kind, text, sum(pool.map(pools, [(count, fresh, s) for s in range(4)])), 4, ("recovered", "not recovered"))
