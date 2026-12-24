"""Numbers and toys for proofs/local-levers.md.

Run: python3 local_levers.py
Part 1 plays generators of a chain of products over F_q. Part 2 computes the constants and counts of two tests on one
nonce at Rime's rows for ML-DSA-65. Part 3 has the figures for boxes and for a staged opening, with a model of
steering. Part 4 is a toy on a ring of degree 16, with seeded draws and floating point on test values.
"""
import itertools
import random
import sys
from collections import defaultdict
from math import comb, erf, lcm, log, log2, prod

import numpy as np
from mpmath import erfc, erfinv, exp, mp, mpf, pi, sqrt

mp.dps = 60
Q = 8380417
ok = []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


# Part 1. The chain of products.

def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for col in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = pow(rows[r][col], -1, Q)
        for i in range(r + 1, len(rows)):
            f = rows[i][col] * inv % Q
            if f:
                rows[i] = [(a - f * b) % Q for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def leading_ones(bits):
    return sum(1 for _ in itertools.takewhile(bool, bits))


def reached(rows, target):
    """Is the target an affine function of the secrets on all sign patterns that fit the openings?"""
    return rank(rows + [target]) == rank(rows)


def by_subsets(r, a):
    """The shared values r_i and s_J that fit the openings a_J = r_t s_(J - t) - s_J, for t the largest element of J."""
    s = {(i,): x for i, x in enumerate(r)}
    for k in range(2, len(r) + 1):
        for J in itertools.combinations(range(len(r)), k):
            s[J] = (r[J[-1]] * s[J[:-1]] - a[J]) % Q
    return list(s.values())


def fibre(blocks, rng):
    """Rows over the 2^m sign patterns that fit fixed openings: 1, sources, masks, then products across two blocks."""
    m = sum(blocks)
    root = [rng.randrange(1, Q // 2) for _ in range(m)]
    a = [defaultdict(lambda: rng.randrange(Q)) for _ in blocks]
    cols, target = [], []
    for signs in itertools.product((1, -1), repeat=m):
        r = [s * x % Q for s, x in zip(signs, root)]
        low, high = by_subsets(r[:blocks[0]], a[0]), by_subsets(r[blocks[0]:], a[-1])
        cols.append([1] + r + low[blocks[0]:] + high[m - blocks[0]:] + [x * y % Q for x in low for y in high])
        target.append(leading_ones([s == 1 for s in signs]))
    return [list(x) for x in zip(*cols)], target


def chain(labels, T, rng, lie=0):
    """Nodes 0..n, an edge v-1 -> v with labels[v-1], and for T > 1 an edge v-T -> v with 1/2 where T divides v.
    Plays the round and returns the output and the number of openings. A lie is added to the opening for (0, n)."""
    n, s, a = len(labels), {}, {}
    for v in range(1, n + 1):
        s[v - 1, v] = labels[v - 1]
        for u in range(v - 1):
            e = labels[v - 1] * s[u, v - 1]
            if T > 1 and v % T == 0 and u <= v - T:
                e += HALF * (1 if u == v - T else s[u, v - T])
            s[u, v] = rng.randrange(Q)
            a[u, v] = (e - s[u, v]) % Q
    if lie:
        a[0, n] += lie
    c = [1]
    for v in range(1, n + 1):
        c.append(sum(c[u] * a[u, v] for u in range(v - 1)) % Q)
    return sum(c[v] + sum(c[u] * s[u, v] for u in range(v)) for v in range(T, n + 1, T)) % Q, len(a)


def own_signs(signs, T, rng, lie=0):
    """Is the output the count of leading ones, plus the lie, for bits that are products of T signs?"""
    out, n = chain([x * HALF % Q if (i + 1) % T == 0 else x for i, x in enumerate(signs)], T, rng, lie)
    return out == (leading_ones([prod(signs[j:j + T]) == 1 for j in range(0, len(signs), T)]) + lie) % Q, n


print("1. the chain of products")
rng = random.Random(1)
HALF = pow(2, -1, Q)
for blocks in ((2,), (3,), (4,), (5,), (6,), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)):
    m = sum(blocks)
    rows, target = fibre(blocks, rng)
    n, opened = len(rows) - 1 - m, sum(2**k - k - 1 for k in blocks)
    some = range(m + 1, len(rows), 1 if m < 7 else 12)
    short = sum(reached(rows[:k] + rows[k + 1:], target) for k in some)
    check(f"blocks {blocks}: {opened} openings and {n - opened} products reach the count; with one left out, {short} of {len(some)} do",
          n == 2**m - m - 1 and reached(rows, target) and short == 0)
for m in range(2, 9):
    runs = [(chain(b, 1, rng), leading_ones(b)) for b in itertools.product((1, 0), repeat=m)]
    check(f"m = {m}: on shared bits {runs[0][0][1]} openings give the count on all patterns",
          all(out == want and n == m * (m - 1) // 2 for (out, n), want in runs))
for m, T in ((2, 2), (3, 2), (3, 3), (4, 3), (5, 2), (2, 5)):
    runs = [own_signs(x, T, rng, lie) for x in itertools.product((1, -1), repeat=m * T) for lie in (0, 1000)]
    check(f"m = {m}, T = {T}: on signs of each signer {runs[0][1]} openings give the count on all patterns, and a false last opening adds to it",
          all(good and n == m * T * (m * T - 1) // 2 for good, n in runs))
runs = []
for ones in range(16):
    x = [rng.choice((1, -1)) for _ in range(120)]
    for j in range(min(ones + 1, 15)):
        x[8 * j] *= prod(x[8 * j:8 * j + 8]) * (1 if j < ones else -1)
    runs.append(own_signs(x, 8, rng))
check(f"m = 15, T = 8: {runs[0][1]} openings give each count from 0 to 15", all(good for good, _ in runs))
for m in (7, 11, 15):
    k = m // 2
    print(f"m = {m}: from squares {2**m - m - 1} (degrees over q up to {(Q - 2) // 2**(m + 1)}); on shared bits {m * (m - 1) // 2};"
          f" two blocks {2**k - k - 1 + 2**(m - k) - (m - k) - 1} and {(2**k - 1) * (2**(m - k) - 1)} products;"
          f" signs of each signer at T = 2, 3, 5, 8, 17: {[m * T * (m * T - 1) // 2 for T in (2, 3, 5, 8, 17)]}")

# Part 2. Two tests on one nonce. Rows: T, N, K, V / 10^5, lnMZ / 10^6 of the specification, and the bound on the shift
# from rime/constants.out, rounded up.
ROWS = [(2, 2, 12, 2228, 6652, 0.0639), (2, 3, 14, 2255, 30320, 0.0721), (2, 4, 17, 2282, 33810, 0.0789),
        (2, 5, 18, 2309, 36810, 0.0848), (3, 3, 31, 1612, 5749, 0.0752), (3, 4, 48, 1669, 29300, 0.0922),
        (3, 5, 75, 1707, 321900, 0.1083), (4, 4, 83, 1280, 5206, 0.0855), (4, 5, 213, 1339, 29160, 0.1123),
        (5, 5, 244, 1072, 4839, 0.0934)]
ES = (1 + mpf(2)**-110) / (1 - mpf(2)**-110)
D0 = mpf(2)**-58
MU0 = sqrt(2 * mp.log(ES))
Z = sqrt(2) * erfinv(mpf(2)**(mpf(-1) / 1280))  # 1,280 roundings all come out right with chance 1/2


def positive_part(mean, dev):
    t = mean / dev
    return dev * exp(-t * t / 2) / sqrt(2 * pi) + mean * erfc(-t / sqrt(2)) / 2


def lg(x):
    return float(mp.log(x, 2))


print("2. two tests on one nonce")
print(f"mean on a coset within 2^{lg(MU0):.1f}; second moment under {float(2 * (ES * exp(mpf(1) / 2) - 1)):.4f}; rounding at {float(Z):.3f} deviations")
worst = []
for T, N, K, v5, l6, nu in ROWS:
    V, nu = mpf(v5) * 10**5, mpf(nu)
    lnM = mpf(l6) * 10**6 / (64 * lcm(*range(1, min(T, N - T + 1) + 1))**2 * V)
    M, dev = exp(lnM), nu / sqrt(1 - 1183**2 / V)
    clip = ES * (positive_part(nu * nu / 2 - lnM, dev) + M * D0)
    flag = 3 * mpf(2)**-110 + ES * clip
    eps2 = 2 * ES * (positive_part(3 * nu * nu / 2 - lnM, dev) + M * D0 * exp(nu * nu))
    one = MU0 + sqrt(mpf("1.3") * clip)
    both = (MU0 + sqrt(mpf("1.3") * eps2)) / (1 - eps2)
    top = exp(nu * nu)  # each error below grows with e^rho
    hi, lo = ES * top / M**2, (1 - eps2) / ES * top / M**2
    ideal = top / (M - top)
    drift = max(hi / ((1 - flag) / M - hi) - ideal, ideal - lo / ((1 + flag) / M - lo))
    refused = (ES * one / M + hi * both) / ((1 - flag) / M - hi) + nu * drift
    opened = MU0 + ES * one + nu * flag
    worst.append((eps2, max(both, refused, opened)))
    plain = (2 * Z / 7)**2 * (V + mpf(8185)**2 / 12)
    length = sum(comb(T - 1, j) * comb(N - T, T - 1 - j) / mpf(T - j)**2 for j in range(T)) * 1536 * 20 / 3
    print(f"{T} of {N}: M {float(M):.3f}; log2 of eps2 {lg(eps2):.1f}, errors of the means {lg(both):.1f} {lg(refused):.1f} {lg(opened):.1f};"
          f" log2 of responses with no test {lg(plain):.1f}, after a refusal {lg(plain * (M - 1)**2):.1f},"
          f" beside three further bits {lg(plain * (M - 1) / 3):.1f}; further bits {lg(plain * (M - 1)):.1f};"
          f" opened nonces {lg((2 * Z / 7)**2 * V * (M - 1)):.1f}; nonces under unlimited bits"
          f" {float(11 + (2 * Z)**2 * length * 8185**2 / (12 * 256 * V)):.0f}; (1 - 1/M^2)^K {float((1 - M**-2)**K):.1e}")
check(f"eps2 under 2^-44 (worst 2^{lg(max(w[0] for w in worst)):.1f}) and means within 2^-20 (worst 2^{lg(max(w[1] for w in worst)):.1f})",
      max(w[0] for w in worst) < mpf(2)**-44 and max(w[1] for w in worst) < mpf(2)**-20)

print("3. boxes and stages")
for T, N, _, v5, _, _ in ROWS:
    half = [int((3 * w * v5 * 10**5)**0.5) + 1 for w in (32, 1)]
    bits = T * sum(n * log2(1 - 392 / (2 * g + 1)) for n, g in zip((1280, 1536), half))
    twice = T * sum(n * log2(1 - 392 / (4 * g + 1)) for n, g in zip((1280, 1536), half))
    print(f"{T} of {N}: all tests on boxes pass with at most 2^{bits:.1f}, and 2^{twice:.1f} at twice the widths")
B, G2 = comb(256, 49) * 2**49, (Q - 1) // 32
print(f"challenges 2^{log2(B):.2f}; two lists of its root 2^{log2(B) / 2 + 1:.1f}, over 0.63 2^{log2(B) / 2 + 1 - log2(0.63):.2f}")


def at_most(k, n, p):
    return sum(comb(n, i) * mpf(p)**i * (1 - mpf(p))**(n - i) for i in range(k + 1))


few = at_most(112, 1536, mpf(32 * 29999) / Q)
passes = 1 - 254 * 49 * 48 / (255 * 4096)
print(f"under 113 places within 30000 of an edge: 2^{lg(few):.1f}, at one of 4096 offsets 2^{lg(few) + 12:.1f};"
      f" one place for each {Q / (32 * 1536):.0f} of room; the filter passes over {passes:.3f}")
# A model of steering: the least expected number of hints at the summed first stage among 4,096 independent offsets.
g = np.random.default_rng(3)
T0, STEP = 49 * 2**26 / 12, 64
mid = (np.arange(G2 // STEP) + 0.5) * STEP
stay = lambda dev: np.array([0.5 + 0.5 * erf(d / (dev * 2**0.5)) for d in mid])
hints, picks = 1 - stay((38000**2 + T0)**0.5), []
for _ in range(41):
    d = g.integers(0, len(mid), (4096, 1536), np.int16)
    picks.append(np.sort(d[hints[d].sum(1).argmin()])[:200])
print(f"steered: places within 30000 of an edge, least of 41 runs {min(int((mid[d] < 30000).sum()) for d in picks)}")
for T in (3, 5, 9):
    first, refine = 38000 / T**0.5, (38000**2 - 17000**2)**0.5 / T**0.5
    fit = at_most(55, 1536, ((first**2 + T0) * 2 / np.pi)**0.5 / (2 * G2))
    cost = log2(B) / 2 + 1 - log2(0.63) - lg((1 - 4096 * few) * passes * fit / mpf("2.4"))
    still = 1536 * log2(1 - refine * (2 / np.pi)**0.5 / (2 * G2))
    steered = np.median([np.log2(stay(refine)[d]).sum() for d in picks])
    print(f"T = {T}: first stage {first:.0f}, refinement {refine:.0f}; at most 55 hints {float(fit):.2f}; unbound: cost 2^{cost:.1f};"
          f" first stage ahead: no high bits move 2^{still:.1f}, cost 2^{cost - still:.1f}, median under steering 2^{steered:.1f}")

# Part 4. A toy: one polynomial of degree 16 with coefficients in -1..1, challenges of four terms, an exact discrete
# Gaussian nonce of deviation 40 and the clipped test at M = e.
n, tau, sigma, M = 16, 4, 40.0, float(np.e)
g = np.random.default_rng(7)
s = g.integers(-1, 2, n)
support = np.arange(-14 * 40, 14 * 40 + 1)
cdf = np.cumsum(np.exp(-support**2 / (2 * sigma**2)))
cdf /= cdf[-1]
index = (np.arange(n)[:, None] - np.arange(n)[None, :]) % n
sign = np.where(np.arange(n)[:, None] >= np.arange(n)[None, :], 1, -1)


def nonces(k):
    return support[np.searchsorted(cdf, g.random((k, n)))]


def challenges(k):
    c = np.zeros((k, n), np.int64)
    np.put_along_axis(c, np.argsort(g.random((k, n)), axis=1)[:, :tau], 2 * g.integers(0, 2, (k, tau)) - 1, axis=1)
    return c


def rot(x):
    """The matrix of multiplication by x, for each row of x."""
    return x[..., index] * sign


def test(y, v):
    theta = -((y * v).sum(1) + (v * v).sum(1) / 2) / sigma**2 - log(M)
    return g.random(len(y)) < np.exp(np.minimum(theta, 0))


def solve(C, u):
    """Least squares for u = C s + noise."""
    C = C.astype(float)
    return np.linalg.solve(np.einsum("kij,kil->jl", C, C), np.einsum("kij,ki->j", C, u))


print("4. the toy")
S = rot(s)
k = 2_000_000
c = challenges(1)[0]
for name, c2 in (("c", c), ("-c", -c), ("X c", rot(c)[:, 1])):
    y, v, v2 = nonces(k), np.tile(S @ c, (k, 1)), np.tile(S @ c2, (k, 1))
    b = test(y, v)
    same, fresh = (b & test(y, v2)).mean() * M * M, (b & test(nonces(k), v2)).mean() * M * M
    want, err = np.exp(v[0] @ v2[0] / sigma**2), 4 * np.sqrt((M * M - 1) / k)
    check(f"second challenge {name}: M^2 times the joint rate {same:.4f}, formula {want:.4f}; on a fresh nonce {fresh:.4f}",
          abs(same - want) < err and abs(fresh - 1) < err)
k, runs = 20_000, 40
est = defaultdict(list)
for _ in range(runs):
    big = int(1.1 * k * M * M / (M - 1))
    y, other, c0 = nonces(big), nonces(big), challenges(big)
    z, cs = y + c0 @ S.T, [challenges(big) for _ in range(3)]
    answered = test(y, c0 @ S.T)
    for name, src in (("same", y), ("fresh", other)):
        bits = [test(src, c @ S.T) for c in cs]
        i = np.flatnonzero(answered & ~bits[0])[:k]
        est[2, name].append(solve(rot(cs[0][i]) / (M - 1), z[i]))
        j = np.repeat(np.flatnonzero(answered)[:32], k // 32)
        b = test(y[j] if name == "same" else other[:k], cs[0][:k] @ S.T)
        X = np.hstack([np.einsum("kij,ki->kj", rot(cs[0][:k]), z[j]) / sigma**2, np.ones((k, 1))])
        est[3, name].append(np.linalg.lstsq(X, 1 - M * b, rcond=None)[0][:n])
        i = np.flatnonzero(answered)[:k]
        est[4, name].append(solve(sum(np.where(b[i], -1, 1 / (M - 1))[:, None, None] * rot(c[i]) for b, c in zip(bits, cs)), z[i]))
        est[5, name].append(solve(rot(cs[0][:k]), (1 - M * bits[0][:k])[:, None] * y[:k]))
for row, want in ((2, 1 / (M - 1)**2), (3, 1 / (M - 1)), (4, 3 / (M - 1)), (5, 1 / (M - 1))):
    same, fresh = np.array(est[row, "same"]), np.array(est[row, "fresh"])
    weight, slope, control = sigma**2 / (tau * k) / np.mean((same - s)**2), np.mean(same @ s) / (s @ s), np.mean(fresh @ s) / (s @ s)
    check(f"row {row}: weight {weight:.2f}, formula {want:.2f}; slope on the key {slope:.2f}, with further tests on fresh nonces {abs(control):.2f}",
          abs(weight / want - 1) < 0.2 and abs(slope - 1) < 0.1 and abs(control) < 0.1)
print(f"{sum(ok)} of {len(ok)} checks hold")
sys.exit(0 if all(ok) else 1)
