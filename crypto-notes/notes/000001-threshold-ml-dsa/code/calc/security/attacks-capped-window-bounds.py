"""The capped window: how many releases give the key once two ties cancel or the point X_0 is left out (proofs/secret-rounding.md, section 6).

Run: python3 attacks-capped-window-bounds.py   (two to four minutes on four cores)

Part 1 counts the bounds on c s2 that cheaters read in each release. The ties run on variants/rounding_toy.py, with the ideal parts that its head names.
The three parties with pieces of their own run here on values, by the steps of section 5 there, and the dealer follows the protocol.
Part 2 draws bounds of these kinds directly, on a key at full size and on challenges of FIPS 204, since the releases are too many to run.
It finds s2 by message passing and single steps on the bounds alone, s1 from t, and forges. The count of releases is six times the bounds for one polynomial over the rate.
The counts suffice for this method on this key, and are no lower limits. Refused attempts are not read.
"""
import importlib
import sys
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

from scipy.sparse import csr_matrix
from scipy.special import log_ndtr

from _mldsa65 import *

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
toy = importlib.import_module("rounding_toy")
TIES, REACH, bad = {2: 6000, 4: -6000}, (300, 800), []
NAMES = {300: "ties, reach 300", 800: "ties, reach 800", "alone": "the dealer alone", "seen": "the dealer beside the network"}


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    bad.extend([] if holds else [text])


# Part 1. Dealers 2 and 4 are corrupt. Dealers 2 and 3 serve the first half of the places, and 4 and 5 the second.
def cuts(g, a, ties):
    """The residue x at which the adder carries. One cheater deals in the row, and the other holds the seed of its last summand."""
    out, x = [], a["xv"].reshape(2, -1)
    own = {J: g.res((a["rid"], "R", J), (768,), J)[1] for J in (2, 3, 4, 5)}
    use = np.all([(own[J] - d >= 0) & (own[J] - d < Q) for J, d in TIES.items()], 0)
    for row, (J, other) in enumerate(((2, 3), (4, 5))):
        last = (x[row] - own[J] - own[other]) % Q  # X_0 + 16 D + 8 G modulo q, from the seed and the reply D, which the toy does not return
        cell = -((toy.pre(own[J] - use * ties.get(J, 0)) >> 7) + (toy.pre(last) >> 7)) % 2**16
        out.append((toy.gamma(cell << 7) + own[J] + last) % Q)
    return np.concatenate(out)


def releases(job):
    """Attempts, aborts, releases, and for each reach the bounds with those that hold."""
    ties, link, first, count = job
    g, out = toy.Group(5, 2, 3, [1, 1, 2, 2], 4), np.zeros(3 + 2 * len(REACH), np.int64)
    for t in range(first, first + count):
        out[0] += 1
        try:
            a = toy.prepare(g, ("bounds", t), ties=ties, link=link)
            r = toy.sign(g, a, b"m%d" % t, 196)
        except toy.Abort:
            out[1] += 1
            continue
        if r is None:
            continue
        out[2] += 1
        gap, lift = r["psi"].ravel() - cuts(g, a, ties), r["b"].ravel() != 0  # the lift follows from psi', w1 and the response
        below = lift == (np.arange(1536) < 768)  # says that psi' + 16 c s2 lies below the cut
        holds = (gap + 16 * r["e"].ravel() < 0) == below
        for i, reach in enumerate(REACH):
            out[3 + 2 * i:5 + 2 * i] += (abs(gap) < reach).sum(), (holds & (abs(gap) < reach)).sum()
    return out


def three(job, b=15, m=196):
    """Signatures, and the bounds sign * c s2 <= d with |d| < 45 as (d, sign * c s2, steps of slack), for two views. The dealer alone has its points, its term and the signature,
    and reads x where the response leaves one point of a grid of step 16 * 2^13. Beside the network it also reads the terms of both signers, which go under no further pad."""
    point, seed, count = job
    rng, key = np.random.default_rng([point, seed]), key_of(10 + seed)
    cell, index = lambda v: (v % Q >> 13 << 13) + 4096, lambda X: (X << b) // Q
    low = -(-Q >> b) + 16 * m
    high_, far, grid, signed, alone, seen = Q - low, 16 * (8192 + 3600), 16 * (np.arange(1, 2049) << 13), 0, [], []

    def read(out, least, most, x, e):
        if abs(most - low) < 720:
            out.append(((most - low) // 16, e, (most - x) // 16))
        if abs(high_ - least) < 720:
            out.append(((high_ - 1 - least) // 16, -e, (x - least) // 16))
    for k in range(count):
        y, noise = [np.rint(rng.normal(0, s, (3, n, N))).astype(np.int64) for s, n in ((120000 / 3**0.5, L), (600, K))]  # D, E1, E2
        W = (apply(key.A, y) + noise) % Q
        (XA, XB, X0), (pA, pB, pC) = rng.integers(0, 16 * Q, (3, K, N)), rng.integers(0, Q, (3, K, N))
        mine = W[0] - XA // 16 - XB // 16 + pA + pB
        terms = cell(mine), cell(W[1] - point * X0 // 16 - pA + pC), cell(W[2] - pB - pC)
        XC = (point * X0 + 16 * sum(terms) + 8 * toy.G) % (16 * Q)
        w1, x = (index(XA) + index(XB) + index(XC) + 1 >> b) % 16, (XA + XB + XC) % Q
        mu = message_hash(key.pk, b"m%d" % k)
        ct, c = challenge(mu, w1)
        e, z = zmul(c, key.s2), y.sum(0) + zmul(c, key.s1)
        psi = (x - 16 * e) % Q
        sig = psi.min() >= low and psi.max() < high_ and finish(key.A, key.t1, w1, ct, c, z)
        if not sig:
            continue
        signed += verify(key.pk, b"m%d" % k, sig)
        known = (XA + XB + 16 * terms[0] + 8 * toy.G) % (16 * Q)
        near = (16 * ((apply(key.A, z) - mul(c, key.t)) % Q + noise[0] + centre(terms[0] - mine)) + 8 * toy.G) % (16 * Q)
        for at in zip(*np.nonzero(abs(centre(near)) < far + low + 800)):
            X = (known[at] + grid) % (16 * Q)
            left = X[(abs(centre(X - near[at], 16 * Q)) <= far) & (X // Q == w1[at])] % Q
            if len(left) and left.max() - left.min() <= 48:
                read(alone, left.min(), left.max(), x[at], e[at])
        whole = (XA + XB + (16 * sum(terms) + 8 * toy.G) % (16 * Q)) % Q
        for at in zip(*np.nonzero(abs(centre(whole)) < low + 720)):
            read(seen, whole[at], whole[at], x[at], e[at])
    return signed, alone, seen


# Part 2.
def drawn(kind, s, count, rng):
    """Rows and bounds with row . s >= bound. A number is the reach of a bound on either side of a known cut. The other kinds show only c s2 <= d or -c s2 <= d
    for |d| < 45, with a slack of one step in half of the cases for the dealer alone."""
    rows, bounds = [], []
    while len(rows) < count:
        c, j, sign = sample_in_ball(rng.bytes(48)), rng.integers(N), rng.choice([-1, 1])
        row = np.concatenate([c[j::-1], -c[:j:-1]])
        if kind in ("alone", "seen"):
            d = rng.integers(-44, 45)
            if sign * (row @ s) <= d - rng.integers(2) * (kind == "alone"):
                rows.append(-sign * row), bounds.append(-d)
        else:
            gap = rng.integers(1 - kind, kind)
            above = gap + 16 * (row @ s) >= 0
            rows.append(row if above else -row), bounds.append(-(gap // 16) if above else gap // 16 + 1)
    return csr_matrix(np.array(rows, float)), np.array(bounds, float)


def passing(B, b, rounds=100):
    """A polynomial with values in [-4, 4] that meets all bounds, or None."""
    values, square = np.arange(-4, 5.0), abs(B)
    mean, spread, pull = np.zeros(N), np.full(N, 20 / 3), np.zeros(len(b))
    short, best = lambda rest: np.maximum(rest, 0).sum(0), np.full(N, 9.0)
    for k in range(rounds):
        v = square @ spread + 1e-3
        a = (B @ mean - v * pull - b + 0.5) / np.sqrt(v)
        ratio = np.exp(-a * a / 2 - log_ndtr(a)) / np.sqrt(2 * np.pi)
        pull = ratio / np.sqrt(v) if k == 0 else (pull + ratio / np.sqrt(v)) / 2
        weight = square.T @ (ratio * (ratio + a) / v) + 1e-12
        log = -(values - (mean + B.T @ pull / weight)[:, None]) ** 2 * weight[:, None] / 2
        p = np.exp(log - log.max(1, keepdims=True))
        p /= p.sum(1, keepdims=True)
        mean, spread = (mean + p @ values) / 2, (spread + p @ values**2 - (p @ values) ** 2) / 2
        best = min(best, np.rint(mean), key=lambda x: short(b - B @ x))
    dense = B.toarray()
    while short(rest := b - B @ best):  # single steps of one coefficient, while they lower the sum by which bounds are missed
        after = np.concatenate([short(rest[:, None] - step * dense) + 1e9 * (abs(best + step) > 4) for step in (1, -1)])
        if after.min() >= short(rest):
            return None
        best[after.argmin() % N] += 1 - 2 * (after.argmin() // N)
    return best.astype(np.int64)


def key_of(seed):
    rng = np.random.default_rng(seed)
    return Key(rng, s1=np.rint(rng.normal(0, 64, (L, N))).astype(np.int64))


def polynomial(job):
    kind, count, i, other = job
    s = key_of(2 if other else 1).s2[i]
    return passing(*drawn(kind, s, count, np.random.default_rng([i, count, {"alone": 1, "seen": 2}.get(kind, kind)])))


def forged(key, found):
    """Five polynomials of s2 and t give s1."""
    for have in map(list, combinations([i for i, s in enumerate(found) if s is not None], 5)):
        w = ntt(key.t[have] - np.array([found[i] for i in have]))
        s1 = [solve(key.A[have, :, k], w[:, k])[0] for k in range(N)]
        if forges(key.pk, centre(intt(np.array(s1).T)), np.random.default_rng(0)):
            return True
    return False


if __name__ == "__main__":
    with Pool(4) as pool:
        run = lambda ties, link, count: sum(pool.map(releases, [(ties, link, i, 50) for i in range(0, count, 50)]))
        print("1. Bounds in releases")
        x, rate = run(TIES, "shared", 1500), {}
        for i, reach in enumerate(REACH):
            rate[reach], rule = x[3 + 2 * i] / x[2], 1536 * (2 * reach - 1) / Q
            check(f"weights that name no dealer, {x[2]} releases of {x[0]} attempts: {x[3 + 2 * i]} bounds within {reach} of a cut, {x[4 + 2 * i]} true; "
                  f"{rate[reach]:.3f} a release, and 1536 (2 reach - 1)/q = {rule:.3f}", x[1] == 0 and x[3 + 2 * i] == x[4 + 2 * i] and abs(rate[reach] / rule - 1) < 0.3)
            rate[reach] = rule
        x = run(TIES, "own", 50)
        check(f"control, weights for each dealer: {x[1]} of {x[0]} batches abort", x[1] == x[0])
        x = run({}, "shared", 300)
        check(f"control, true ties: {x[2]} releases, {x[5]} bounds within {REACH[1]} of a cut", x[2] > 50 and x[5] == 0)
        for point, jobs in ((0, 8), (1, 2)):
            got = pool.map(three, [(point, seed, 3000) for seed in range(jobs)])
            signed = sum(x[0] for x in got)
            for kind, x in (("alone", np.concatenate([x[1] for x in got])), ("seen", np.concatenate([x[2] for x in got]))):
                false, who = (x[:, 1] > x[:, 0]).sum(), NAMES[kind]
                if point:
                    check(f"control, with the point X_0, {who}: {signed} signatures, {len(x)} guesses, {false} false", false > len(x) / 4)
                    continue
                rate[kind], slack = len(x) / signed, np.bincount(x[:, 2], minlength=3)
                check(f"no point X_0, {who}: {signed} signatures, {len(x)} bounds, {false} false; {rate[kind]:.3f} a signature; slack of 0, 1, 2 steps in {slack[0]}, {slack[1]}, {slack[2]}",
                      len(x) > 200 and false == 0 and (abs(slack[0] / len(x) - 0.5) < 0.1 and slack[2] < 10 if kind == "alone" else slack[0] == len(x)))
        print("2. The key from drawn bounds")
        key = key_of(1)
        for kind, counts in ((300, (2500, 3500, 5000)), (800, (5000, 7000, 9000)), ("alone", (5000, 6000, 7000)), ("seen", (5000, 6000, 7000))):
            got = []
            for count in counts:
                found = pool.map(polynomial, [(kind, count, i, False) for i in range(K)])
                got.append(forged(key, found))
                right = sum(s is not None and (s == key.s2[i]).all() for i, s in enumerate(found))
                print(f"   {NAMES[kind]}, {count} bounds for each polynomial: {right} of 6 found, {'a forgery verifies' if got[-1] else 'no key'}; "
                      f"{6 * count / rate[kind] / 1e6:.2f} million {'releases' if kind in REACH else 'signatures'}", flush=True)
            check("the key comes out at the largest count and not at the least", got[-1] and not got[0])
        check("control, bounds on another key: no forgery", not forged(key, pool.map(polynomial, [(300, 5000, i, True) for i in range(K)])))
    sys.exit(1 if bad else 0)
