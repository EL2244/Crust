"""Numbers for proofs/lower-bounds/coin-stores.md: what a store of secret coins for any signer set must hold and send.

Run:  python3 coin-stores.py      prints the figures and checks each one, beside a control that must fail
"""
import hashlib
import random
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, e, erfc, log, log2, pi, sqrt
from pathlib import Path

import numpy as np

T, N = 17, 25
M = N - T + 1
P = 240 * 2**13 * 8380417 + 1
UNIT = log(2) / (3 * 2**37)
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


print("1. One coin in two sets")
tie = {size: ceil((size + T) / 2) for size in (17, 19, 21, 23, 25)}
print("   least set that may spend a coin of L makers:", tie)
check("21 of 25, 19 of 21, 18 of 19", (tie[25], tie[21], tie[19]) == (21, 19, 18))
check("two sets of 21 among 25 share 17, two of 20 only 15 (control)", 2 * 21 - N == T and 2 * 20 - N < T)

# Row 142 of the joined form on small groups: deviations are totals over the signers, and the second and third hold the rounding of the cells.
B, TAU, REST, RHO, DEV = 0.05981, 60, 3.035, (0.7, 0.45), (105000, 25500, 60000)
shift = TAU * 256 * REST * T * (7 * RHO[0] ** 2 / DEV[0] ** 2 + 7 * RHO[1] ** 2 / DEV[1] ** 2 + RHO[1] ** 2 / DEV[2] ** 2)
var2 = DEV[1] ** 2 / T
lo, hi = 0.0, 10.0
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if 1792 * erfc(mid / sqrt(2)) > 0.5 else (lo, mid)
affinity = lambda r2, hidden: sqrt((1 - r2) / (1 - r2 * (1 - hidden / 2)))
rows = {}
for u in (1, 8):
    big_v = B * B * (1 + 1 / u)
    r2, rest, key = shift / big_v, var2 * big_v / TAU, var2 * (1 + big_v) / TAU
    rows[u] = (r2, log(0.213) / log(affinity(r2, 1 / REST)), log2(4 * hi * hi * rest), log2(21 * 32 * rest), log2(4 * hi * hi * key), log2(21 * 32 * key))
    print("   %d other worlds: rho^2 %.3f, releases under half a nat %.1f; the rest at 2^%.1f (normal), 2^%.1f (medians); the key at 2^%.1f, 2^%.1f" % (u, *rows[u]))
none = log2(4 * hi * hi * var2 / TAU)
print("   share of the exponent that the shift takes %.2f; count with no test 2^%.1f" % (shift / B**2, none))
check("rho^2 is 0.28 and 0.50", [round(rows[u][0], 2) for u in (1, 8)] == [0.28, 0.50])
check("about 50 and 20 releases; opposite vectors give the root of 1 - rho^2", [round(rows[u][1], -1) for u in (1, 8)] == [50, 20] and abs(affinity(0.3, 2) - sqrt(0.7)) < 1e-12)
check("the rest: 2^17.9, 2^17.0; 2^21.5, 2^20.7", [round(rows[u][i], 1) for i in (2, 3) for u in (1, 8)] == [17.9, 17.0, 21.5, 20.7])
check("the key: 2^25.0 and 2^28.7 at both, and 2^25.0 with no test", [round(rows[u][i], 1) for i in (4, 5) for u in (1, 8)] + [round(none, 1)] == [25.0, 25.0, 28.7, 28.7, 25.0])
both = (rows[1][2] + 1, none + 1)
check("2^18.9 shared beside 2^26.0 others, each at half the variance", [round(x, 1) for x in both] == [18.9, 26.0] and abs(var2 / TAU * (2 * B * B / 2 ** both[0] + 1 / 2 ** both[1]) * 4 * hi * hi - 1) < 1e-9)
wrong = 1792 * sum(comb(21, i) * 7 ** (21 - i) for i in range(11, 22)) / 8**21
check("21 groups that each fail with 1/8 leave 1,792 medians right with chance 0.98", round(1 - wrong, 2) == 0.98)
extra = 2 * TAU * (REST * RHO[1] ** 2 / (B * B * 9 / 8) + 15**2) / var2
check("the terms in rest and offset add under 1% to the variance", extra < 0.01)
# The widened score of proofs/glaze-shaped.md at m_1 = 125. On a standard normal latent in 257 dimensions it has a linear part of deviation B and the term t / 2
# times the squared length, and on a release (Lemma W2) these are B / (1 + t)^1.5 and t' / 2 with t' = t / (1 + t).
WIDE = 2**21 * UNIT * 125
grown = lambda t: (1 / (1 + t) ** 3 + 257 / 2 * (t / (1 + t) / B) ** 2 - 1, 257 / 2 * (t / B) ** 2)
print("   widening %.2e: the variance of a score grows by %.2f%% on a release and %.2f%% in another world" % (WIDE, *(100 * x for x in grown(WIDE))))
check("the widened score moves each term of V by under 1%, and twice the widening by more (control)", max(grown(WIDE)) < 0.01 < min(grown(2 * WIDE)))


def play(narrow, releases, seed):
    """One polynomial of the second part, on accepted attempts. The latent is drawn as the ideal test tilts it, so the model assumes part (a). The response is on
    the key, which is the rest plus an offset. Gives the coefficients found on shared coins and on coins of their own, with the offset given and with it hidden."""
    rng = np.random.default_rng(seed)
    twist = np.exp(1j * pi * np.arange(256) / 256)
    fwd = lambda a: np.fft.fft(a * twist, axis=-1)
    back = lambda a: (np.fft.ifft(a, axis=-1) / twist).real
    key, x = np.rint(rng.normal(0, 8.6, 256)), rng.normal(0, 0.85, 256)
    sigma, b = sqrt(var2) / narrow, B * narrow
    xs, keys = fwd(x), fwd(key)
    kappa = sqrt(8.2) * np.abs(xs) / sigma + 1e-9
    kappa *= sqrt(0.8 * b * b / (TAU * np.mean(kappa**2)))
    kappa = np.maximum(kappa, 1.001 * np.abs(xs) / sigma)
    mean, lean, weight = np.zeros(256, complex), np.zeros((2, 256), complex), np.zeros(256)
    for _ in range(releases // 4000):
        c = np.zeros((4000, 256))
        places = np.argsort(rng.random((4000, 256)), axis=1)[:, :TAU]
        np.put_along_axis(c, places, rng.choice([-1.0, 1.0], (4000, TAU)), axis=1)
        cs = fwd(c)
        k = back(kappa * cs)
        pad = np.sqrt(np.maximum(b * b - (k * k).sum(1), 0))
        g, g1 = rng.normal(size=(4000, 256)) - k, rng.normal(size=4000) - pad
        theta = -(k * g).sum(1) - pad * g1 - b * b / 2
        fill = sigma * np.sqrt(1 - np.abs(xs) ** 2 / (sigma * kappa) ** 2)
        turned = np.conj(cs) * (xs / kappa * fwd(g) + fill * fwd(rng.normal(size=(4000, 256))) + cs * keys)
        other = rng.normal(-b * b / 2, b, 4000) + b * b
        mean += turned.sum(0)
        weight += (np.abs(cs) ** 2).sum(0)
        for i, score in enumerate((theta, rng.normal(b * b / 2, b, 4000))):
            lean[i] += (turned * (score - other)[:, None]).sum(0)
    right = lambda guess: int((np.rint(guess) == key).sum())
    return [right(key - x - back(a / weight)) for a in lean] + [right(back((mean - a) / weight)) for a in lean]


wide, thin = play(1, 2**18, 1), play(8, 2**18, 2)
print("   one polynomial, 2^18 releases, right of 256 on shared coins and on coins of their own: offset given %d, %d; hidden %d, %d; hidden, nonce narrowed by 8: %d, %d" % (*wide, *thin[2:]))
check("with the offset given shared coins find 255 or more, coins of their own under 150 (control)", wide[0] >= 255 and wide[1] < 150)
check("with the offset hidden both find under 90 at this count", max(wide[2:]) < 90)
check("on the narrow nonce shared coins find 230 or more, coins of their own under 150 (control)", thin[2] >= 230 and thin[3] < 150)

print("2. What a coin hides")
STEP = 0.0005
size = int(round(P * UNIT / STEP))
comb128 = np.array([int(x) for x in (Path(__file__).parent.parent / "variants" / "comb-128.txt").read_text().split()]) * UNIT


def blurred(dev, chain=13, far=2.32 + 1.75 + P * UNIT / 2, flat=False, square=0.0):
    mu = np.zeros(size)
    for k in range(chain + 1):
        np.add.at(mu, np.rint(((k * log(2) if k < chain else far) + comb128) / STEP).astype(int) % size, 2.0 ** -min(k + 1, chain) / 128)
    if flat:
        mu[:] = 1 / size
    d = (np.arange(size) + size // 2) % size - size // 2
    nu = np.exp(-((d * STEP) ** 2) / (2 * dev * dev))
    kernel = np.fft.rfft(nu / nu.sum())
    if square:  # the transform of -dev n_1 - (square / 2)(|n|^2 - 257) for a standard normal n in 257 dimensions
        phi = 2 * pi * np.arange(size // 2 + 1) / (size * STEP)
        bent = 1 - 1j * phi * square
        kernel = np.exp(-257 / 2 * (np.log(bent) + 1j * phi * square) - (phi * dev) ** 2 / (2 * bent))
    return np.maximum(np.fft.irfft(np.fft.rfft(mu) * kernel, size), 1e-300)


def facts(f, dev):
    h = -(f * np.log2(f)).sum() + log2(STEP)
    steps = np.unique(np.concatenate([np.arange(1, 400), np.arange(400, size // 2 + 1, 23), [size // 2]]))
    omega = np.array([0.5 * np.abs(f - np.roll(f, s)).sum() for s in steps])
    return h, h - 0.5 * log2(2 * pi * e * dev * dev), steps * STEP, omega


out = {}
check("a typical challenge leaves D = 0.04", round(sqrt(B * B - shift), 2) == 0.04)
for dev in (0.016, 0.04, 0.06):
    h, cap, at, omega = facts(blurred(dev), dev)
    zeta = (at**2 / omega).max()
    eps = 2.0**-40
    lost = eps * log2(P) + eps * (40 + log2(e)) + 0.5 * log2(1 + 8 * zeta * eps / dev**2)
    out[dev] = (h, cap, at, omega)
    print("   blur %.3f: capacity %.2f bits, zeta %.0f, least omega over min(shift, 1) %.2f, loss at 2^-40 %.1e" % (dev, cap, zeta, (omega / np.minimum(at, 1)).min(), lost))
    check("zeta under 193, loss under 0.001", zeta < 193 and lost < 0.001)
check("5.4, 4.1 and 3.5 bits", [round(out[d][1], 1) for d in (0.016, 0.04, 0.06)] == [5.4, 4.1, 3.5])
check("the pure exponential gives the same to 0.1 bit", abs(log2(e) - 0.5 * log2(2 * pi * e * 0.016**2) - out[0.016][1]) < 0.1)
check("a uniform value has no shift that shows (control)", facts(blurred(0.016, flat=True), 0.016)[3].max() < 1e-9)


def widened(dev, t):
    """The capacity when the hidden part of the score has its largest variance. Given the nonce, coordinate j of the latent keeps the variance v_j <= 1, and in
    the mean over nonces the hidden part has D^2 / (1 + t)^3 plus t'^2 times the sum of v_j (1 - v_j) + v_j^2 / 2 <= 1 / 2. The normal guess reads this variance
    only. The entropy H(f) is taken at the shape with all v_j = 1, as a stand-in."""
    line, square = dev / (1 + t) ** 1.5, t / (1 + t)
    whole = sqrt(line**2 + 257 / 2 * square**2)
    _, cap, at, omega = facts(blurred(line, square=square), whole)
    return whole, cap, (at**2 / omega).max()


wider = {(dev, k): widened(dev, k * WIDE) for dev, k in ((0.016, 1), (0.0161, 1), (0.016, 2), (0.016, 1e-6))}
print("   widened score at D = 0.016: deviation at most %.5f, capacity %.2f bits, %.3f lower; at 0.0161: %.5f, %.2f bits" % (*wider[0.016, 1][:2], out[0.016][1] - wider[0.016, 1][1], *wider[0.0161, 1][:2]))
print("   at these 5.3 bits, per coin: %.0f bits of calls over 16 partners, %.0f bits on 24 pair stores, %.1f bytes sent on fresh correlations" % tuple(x * wider[0.0161, 1][1] for x in (16, 24, (T - 2) / 8)))
check("under 0.1 bit lower with zeta under 193, no change as t falls to 0, and more at twice the widening (control)",
      out[0.016][1] - wider[0.016, 1][1] < 0.1 < out[0.016][1] - wider[0.016, 2][1] and wider[0.016, 1][2] < 193 and abs(out[0.016][1] - wider[0.016, 1e-6][1]) < 1e-6)
per = {}
for dev in (0.016, 0.04):
    cap = out[dev][1]
    per[dev] = (round(16 * cap), round(24 * cap), round((T - 2) * cap / 8), round(52 * (T - 2) * cap / 800))
    print("   at %.3f, per coin: %.0f bits of calls over 16 partners, %.0f bits on 24 pair stores, %.1f bytes sent on fresh correlations; 52 coins %.0f bytes" % (dev, 16 * cap, 24 * cap, (T - 2) * cap / 8, 52 * (T - 2) * cap / 8))
check("86, 129 bits, 10 bytes, 0.5 kB at the floor; 65, 98 bits, 8 bytes, 0.4 kB at 0.040", per == {0.016: (86, 129, 10, 5), 0.04: (65, 98, 8, 4)})
check("7.7 bytes at 0.040 and 6.6 under a whole score", [round((T - 2) * out[d][1] / 8, 1) for d in (0.04, 0.06)] == [7.7, 6.6])
CHAIN = 13
SLOTS = 2 * CHAIN + 29
print("   %d openings of a coin on squares: %.2f kB, %.0f times the bound at the floor" % (SLOTS, SLOTS * 5.5 / 1000, SLOTS * 5.5 / ((T - 2) * out[0.016][1] / 8)))
check("0.3 kB and 30 times", round(SLOTS * 5.5 / 1000, 1) == 0.3 and round(SLOTS * 5.5 / ((T - 2) * out[0.016][1] / 8)) == 30)


def spare(ratio, dev):
    """Bits per coin that stay to be paid when both sides miss one bit per ratio coins."""
    h, _, at, omega = out[dev][:4]
    tail = np.minimum.accumulate(omega[::-1])[::-1]
    err, best = sqrt(log(2) / 2 / ratio), -9.0
    for i in range(0, 399 + 200, 7):
        share = min(1.0, 2 * err / tail[i])
        for p in (0.01, 0.03, 0.1, 0.2, 0.3):
            near = -log2(1 - p) + 0.5 * log2(2 * pi * e * (dev * dev + at[i] ** 2))
            best = max(best, h - (1 - share) * near - share * log2(P * UNIT / p))
    return best - 1 / ratio


for dev in out:
    lo, hi = 1.0, 1e7
    for _ in range(40):
        mid = sqrt(lo * hi)
        lo, hi = (lo, mid) if spare(mid, dev) > 0 else (mid, hi)
    out[dev] += (hi,)
    print("   blur %.3f: at most %.0f coins for each hidden bit when both sides miss bits" % (dev, hi))
check("under 1,300 coins a bit; void at 100 (control)", max(out[d][4] for d in out) < 1300 and spare(100, 0.016) < 0)
bits = 31 * 11
print("   a pair with 31 columns of 11 bits: %d bits; one direction %d coins, both 2^%.1f" % (bits, bits / out[0.06][1], log2(bits * 1300)))
check("under 100 coins in one direction, 2^18.8 in both", 90 < bits / out[0.06][1] < 100 and round(log2(bits * 1300), 1) == 18.8)

print("3. Linear stores")
PRIME = 2**31 - 1


def rank(a):
    a, r = np.array(a, dtype=np.int64) % PRIME, 0
    for col in range(a.shape[1]):
        nz = np.nonzero(a[r:, col])[0]
        if len(nz) == 0:
            continue
        a[[r, r + nz[0]]] = a[[r + nz[0], r]]
        a[r] = a[r] * pow(int(a[r, col]), -1, PRIME) % PRIME
        below = r + 1 + np.nonzero(a[r + 1 :, col])[0]
        a[below] = (a[below] - a[below, col][:, None] * a[r]) % PRIME
        r += 1
        if r == a.shape[0]:
            break
    return r


least = lambda n, t, g: (comb(n, g) - comb(t - 1, g)) / (n - t + 1)
print("   least values a party: squares %.1f, products of three %.1f, finished coins %.1f; plain stores %d, %d, %d" % (least(N, T, 2), least(N, T, 3), least(N, T, T), comb(24, 1), comb(24, 2), comb(24, 16)))
check("20, 194 and 120,175", [ceil(least(N, T, g)) for g in (2, 3, T)] == [20, 194, 120175])
check("the whole set of nine binds in Hall's condition", all(max((comb(T - 1 + j, g) - comb(T - 1, g)) / j for j in range(1, M + 1)) == least(N, T, g) for g in (2, 3, T)))
rnd = random.Random(7)
pairs = list(combinations(range(N), 2))
sets = [set(rnd.sample(range(N), T)) for _ in range(340)]
check("the squares of sets of 17 span all 300 products", rank([[i in s and j in s for i, j in pairs] for s in sets]) == 300)
check("sets of 24 span only 25 (control)", rank([[k not in (i, j) for i, j in pairs] for k in range(N)]) == 25)


def relations(n, d, outside, u):
    """The relations that touch the outside parties, read at these parties."""
    edges = [p for p in combinations(range(n), 2) if p[0] in outside or p[1] in outside]
    a = np.zeros((len(edges), d * len(outside)), dtype=np.int64)
    for r, (i, j) in enumerate(edges):
        for x, y in ((i, j), (j, i)):
            if x in outside:
                a[r, d * outside.index(x) : d * outside.index(x) + d] = u[x, y, :d]
    return a


def hides(n, t, d, outside, u):
    """The rank is full exactly if the coalition holds no relation but its own."""
    a = relations(n, d, outside, u)
    return rank(a) == len(a)


def free(n, t, d, outside, u, honest):
    """The number of independent honest shares, given secrets and the coalition's residues, in a set with so many honest signers."""
    a = relations(n, d, outside, u)
    signers = outside[:honest] + [i for i in range(n) if i not in outside][: t - honest]
    shares = np.zeros((honest, a.shape[1]), dtype=np.int64)
    for r, x in enumerate(outside[:honest]):
        shares[r, d * r : d * r + d] = sum(u[x, y, :d] for y in signers if y != x) % PRIME
    return rank(np.vstack([a, shares])) - rank(a)


rng = np.random.default_rng(3)
u = rng.integers(1, PRIME, (N, N, 24))
some = [sorted(rnd.sample(range(N), M)) for _ in range(60)]
check("20 values hide beside 60 sampled coalitions of 16", all(hides(N, T, 20, h, u) for h in some))
check("19 values hide beside none (control)", not any(hides(N, T, 19, h, u) for h in some[:10]))
small = list(map(list, combinations(range(9), 5)))
check("at 5 of 9, six values hide beside all 126 coalitions and five beside none", least(9, 5, 2) == 6 and all(hides(9, 5, 6, h, u) for h in small) and not any(hides(9, 5, 5, h, u) for h in small))
print("   random vectors fail with chance under 2^%.1f for squares and 2^%.1f for finished coins" % (log2(comb(N, M) * 180 / P), log2(comb(N, M) * comb(N, T) / P)))
check("2^-15 and under 1", comb(N, M) * 180 / P < 2**-15 and comb(N, M) * comb(N, T) < P / 7)
check("21 values leave 1, 2 and 8 shares free for 2, 3 and 9 honest signers, and 20 leave none (control)",
      all([free(N, T, d, h, u, t) for t in (2, 3, 9)] == want for h in some[:4] for d, want in ((21, [1, 2, 8]), (20, [0, 0, 0]))) and ceil(least(N, T, 2) + (M - 1) / M) == 21)
kb = [round(d * 5.5 * (SLOTS - 1) * 16.1 / 1000) for d in (24, 21, 20, 12)]
print("   stores for %d squares and 16.1 attempts, kB per signature at 24, 21, 20 and 12 values: %s; a finished coin %.0f kB" % (SLOTS - 1, kb, 120175 * 5.5 / 1000))
check("115, 100, 96, 57 and 661 kB", kb + [round(120175 * 5.5 / 1000)] == [115, 100, 96, 57, 661])

print("4. Checks on punctured seeds")


def verdict(seeds, held, missing, label):
    """One column under a fresh label. The prover runs on its list of seeds and commits to 0, and the verifier reads all true seeds but the missing one."""
    flow = lambda s: int.from_bytes(hashlib.sha256(s + label).digest(), "little") % PRIME
    mine = [flow(s) for s in held]
    key = sum((missing - x) * flow(s) for x, s in enumerate(seeds) if x != missing) - missing * sum(mine)
    return (key + sum(x * r for x, r in enumerate(mine))) % PRIME == 0


def learn(digit, columns, refusals, seed, real):
    """Sessions until a prover knows the missing seed in each of these columns, or None if the verifier stops first. A session replaces one seed, and the verdict shows."""
    r, used = random.Random(seed), 0
    for _ in range(columns):
        missing, order = r.randrange(2**digit), r.sample(range(2**digit), 2**digit)
        seeds = [r.randbytes(16) for _ in order] if real else None
        for x in order:
            used += 1
            if verdict(seeds, seeds[:x] + [b"other"] + seeds[x + 1 :], missing, used.to_bytes(4, "little")) if real else x == missing:
                break
            refusals -= 1
            if refusals == 0:
                return None
    return used


played = [learn(4, 3, -1, s, True) for s in range(400)]
marked = sum(learn(3, 2, 3, s, True) is not None for s in range(4000)) / 4000
print("   three real columns of 4 bits: %.1f sessions in the mean, 25.5 by the formula; two of 3 bits, stop at the third refusal: %.3f, %.3f by the formula" % (np.mean(played), marked, comb(4, 2) / 64))
check("the play on real columns meets both formulas", abs(np.mean(played) / 25.5 - 1) < 0.05 and abs(marked - comb(4, 2) / 64) < 0.015)
check("an honest column passes, and one with two seeds replaced never does (control)",
      verdict([bytes([x]) for x in range(8)], [bytes([x]) for x in range(8)], 5, b"a") and not any(verdict([bytes([x]) for x in range(8)], [b"p", b"q"] + [bytes([x]) for x in range(2, 8)], m, b"a") for m in range(8)))


def best(values, columns, need, refusals):
    """The best chance over all adaptive plays, where a session may guess several columns at once."""
    moves = [(js, g) for n in range(1, columns + 1) for js in combinations(range(columns), n) for g in product(range(values), repeat=n)]

    @lru_cache(None)
    def wins(left, passed, f):
        if len(passed) >= need:
            return len(left)
        if f == 0:
            return 0
        top = 0
        for js, g in moves:
            if set(js) & passed:
                continue
            hit = frozenset(d for d in left if all(d[j] == x for j, x in zip(js, g)))
            if hit:
                top = max(top, wins(hit, passed | set(js), f) + (wins(left - hit, passed, f - 1) if left - hit else 0))
        return top
    return wins(frozenset(product(range(values), repeat=columns)), frozenset(), refusals) / values**columns


cases = [(4, 2, 2, 1), (4, 2, 2, 2), (4, 2, 2, 3), (3, 3, 2, 2), (3, 3, 3, 2), (5, 2, 1, 3)]
check("a search over all adaptive plays gives C(F - 1 + d, d) over the digits in six small cases", all(abs(best(v, n, d, f) - comb(f - 1 + d, d) / v**d) < 1e-12 for v, n, d, f in cases))
check("C(F + d, d) is not met (control)", best(4, 2, 2, 2) < comb(4, 2) / 16)
runs = [learn(11, 9, -1, s, False) for s in range(200)]
print("   nine columns of 11 bits: %.0f sessions in the mean, %.0f by the formula" % (np.mean(runs), 9 * 2049 / 2))
check("about 9,200 sessions", abs(np.mean(runs) / 9220 - 1) < 0.05 and round(9 * 2049 / 2, -2) == 9200)
chance = {f: log2(comb(f - 1 + 9, 9)) - 99 for f in (1, 16, 1024)}
print("   stop at refusal 1, 16 or 1,024: chances 2^%.1f, 2^%.1f, 2^%.1f for nine digits" % tuple(chance.values()))
check("2^-99, 2^-79, 2^-27; 2^-95 on keys for pairs, 16 bits", [round(x) for x in chance.values()] == [-99, -79, -27] and chance[1] + 4 == -95 and round(chance[16] - chance[1] - 4) == 16)

print("\n%d of %d checks hold" % (count - len(failed), count))
raise SystemExit(1 if failed else 0)
