"""Numbers of the bound for joint tests that read one rest of each signer, and for tests on what the signers hold.

Run:  python3 call_price_rests.py              prints the figures and checks each against the text
      python3 call_price_rests.py --controls   changes a premise of most figures, and else the figure or its target; each check must then fail
"""
import itertools
import re
import sys
from fractions import Fraction
from math import comb, exp, factorial, gcd, log, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import eval_hermitenorm, gammaln, log_ndtr

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.05 * printed, f"{x:.3g}")


def about(name, x, printed, tol=.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.3g}")


tau, n, T, N = 49, 256, 17, 25
m = N - T + 1
EPS = 2.0 ** (-48 if CONTROLS else -64)
_x, _w = np.polynomial.legendre.leggauss(100)
GX, GW = 3 * (_x + 1), 3 * _w
tail = lambda K: (K + GX, GW * np.exp(-(K + GX) ** 2 / 2 - .5 * log(2 * pi) - log_ndtr(-K)))


def shift(r1, r2, s1=124000, s2=24500):
    a = np.array([n * tau * r1 ** 2 / s1 ** 2] * 5 + [n * tau * r2 ** 2 / s2 ** 2] * 6)
    return sqrt(a.sum()), a / a.sum()


def both(K, t):
    """E W(Y) W(Y_t) for W = 1[Y > K] / Pr[Y > K]."""
    if t >= 1:
        return exp(-log_ndtr(-K))
    y, w = tail(K)
    return float(np.sum(w * np.exp(log_ndtr(-(K - t * y) / sqrt(1 - t * t)) - log_ndtr(-K))))


def spread(K, T, least):
    """The square of B_N: equal shares (least = 1/T), or one long rest and T - 1 shares of 'least'."""
    return sum((k / T * (both(K, 1 - (T - k) * least) - 1) + (1 - k / T) * (both(K, k * least) - 1)) / k for k in range(1, T + 1))


def kept(K, b, s):
    """The mean of u(chi) for chi^2 a gamma variable of mean b^2 and shape 1/2s."""
    k, g = 1 / (2 * s), np.linspace(1e-9, 1 + 16 * sqrt(2 * s), 3001)
    chi = b * np.sqrt(g)
    lu = -chi * chi / 4 + 2 * (log_ndtr(-K - chi / 2) - log_ndtr(-K))
    return float(np.trapezoid(np.exp((k - 1) * np.log(g) - g * k + k * log(k) - gammaln(k) + lu), g)) * (1 + 1e-4)


def gap(kind, w, th, F, T=T):
    """G and the chance of the bad event."""
    s, h = tau * w / n, th - 1 - log(th)
    if kind == "score":
        return (1 + s) / (1 - s) ** 2 * T * (1 + th * (F - 1)), T * exp(-h / (2 * s))
    return T * (1 + th * (F - 1)) / (1 - w) ** 2, T * n / 2 * exp(-h / w)


def rests(F, b0, w, kind="latent", equal=False, top=None, eps=None, cuts=np.arange(7.6, 8.6, .05), T=T):
    """Theorem 1 for all mean lengths from F to top."""
    top, eps, best = top or F, eps or EPS, 0
    for K in cuts:
        K = max(1, K - (1.5 if CONTROLS else 0))
        Bn, U = sqrt(spread(K, T, 1 / T if equal else 1 / (T * top))), kept(K, T * b0 * sqrt(F), tau * w / n)
        for th in np.arange(1.5, 14, .25):
            G, bad = gap(kind, w, th, top, T)
            x = sqrt(G * eps) * (1 + Bn)
            if x < .9:
                best = max(best, (1 - x) / (U / (1 - x) + (bad if top > 1 else 0)))
    return best


def level(F, b0, W, inv, smax, eps=None):
    """Theorem 1 of the file on masked sharings, first level alone."""
    best, b, eps = 0, T * b0 * sqrt(F), eps or EPS
    for K in np.arange(6.5, 8.4, .05):
        x = (1 + exp(-log_ndtr(-K) / 2)) * sqrt(T * eps * inv)
        y, q = tail(K)
        room = lambda k: float(np.sum(q * y ** -k)) ** (-1 / k) * b * exp(sum(w * log(1 - 2 * max(1, k / 2) * tau * w * smax / n) for w in W) / 2)
        k = 1.0
        for _ in range(8):
            k = room(k)
        k *= 1 - 1e-6
        if x < .9 and k <= room(k):
            best = max(best, exp(k) * (1 - x) ** 2)
    return best


def parts(T, N, delta=None):
    """Squared norms on the Johnson eigenspaces of the vector with entries (1 - delta_t)/t, by its autocorrelation."""
    k, nU = T - 1, comb(N, T - 1)
    C = lambda a, b: comb(a, b) if 0 <= b <= a else 0
    o = N - T
    val = lambda t: (1 - (delta[t] if delta else 0)) / t
    d = [comb(N, j) - (comb(N, j - 1) if j else 0) for j in range(min(k, N - k) + 1)]
    out = []
    for j, dj in enumerate(d):
        zon = lambda i: Fraction(dj * sum((-1) ** l * C(j, l) * C(k - j, i - l) * C(N - k - j, i - l) for l in range(i + 1)), nU * C(k, i) * C(N - k, i))
        tot = 0
        for a in range(1, min(T, o + 1) + 1):
            for b in range(1, min(T, o + 1) + 1):
                for c in range(max(1, a + b - T), min(a, b) + 1):
                    for t in range(min(a, b)):
                        ways = C(T - 1, a - 1) * C(a - 1, c - 1) * C(T - a, b - c) * C(o, a - 1) * C(a - 1, t) * C(o - a + 1, b - 1 - t)
                        if ways:
                            tot += float(ways * zon(a + b - c - t - 1)) * val(a) * val(b)
        out.append(max(tot, 0))
    return sum(sqrt(x * y) for x, y in zip(d, out)) / sqrt(nU)


b0, W = shift(6.3, 1.41)
wb = W.max()
print("Controls against printed figures")
about("the bound for checked inputs with the root of 2.21 put in: 59", level(2.21, b0, W, 1, 1 / T), 59)
about("independent parts: 15.1", level(1, b0, W, 1, 1 / T), 15.1, .01)
root = parts(T, N + CONTROLS)
about("the least factor of a sharing: 2.21", root ** 2, 2.21, .003)

print("Steps of the proof on small cases")
rng = np.random.default_rng(1)
worst = 0
for R in (0, 1.2, 5, 15):
    a = np.zeros(11, complex); a[-1] = sqrt(R)
    u = (rng.standard_normal((200000, 11)) + 1j * rng.standard_normal((200000, 11))) * np.sqrt(W / 2)
    d = a + u; d /= np.linalg.norm(d, axis=1)[:, None]
    M = d.T @ d.conj() / len(d) + (np.diag([1] + [0] * 10) if CONTROLS else 0)
    worst = max(worst, (1 - wb) ** 2 / (1 + R) / max(1e-9, 1 - np.linalg.eigvalsh(M)[-1]))
check("the gap at one root is at least (1 - w)^2 / (1 + R)", worst <= 1, f"largest ratio {min(worst, 99):.2f}")
K, sh = 1.0, np.array([.5, .3, .2])
cj = [exp(-K * K / 2 - log_ndtr(-K)) ** 2 / (2 * pi) * eval_hermitenorm(j - 1, K) ** 2 / factorial(j) for j in range(1, 150)]
exact = 0
for k in (1, 2, 3):
    for S in itertools.combinations(range(3), k):
        on = lambda t: sum(c * t ** (j + 1) for j, c in enumerate(cj[:-1])) if t < 1 - 1e-9 else both(K, 1) - 1
        exact += sum((-1) ** (k - l) * on(sh[list(Z)].sum()) for l in range(1, k + 1) for Z in itertools.combinations(S, l)) / (1 if CONTROLS else k)
form = sum(np.mean([both(K, sh[list(Z)].sum()) - 1 for Z in itertools.combinations(range(3), k)]) / k for k in (1, 2, 3))
check("the formula for B_N, and its worst case", abs(exact / form - 1) < 1e-3 and form <= spread(K, 3, .2), f"{exact:.3f}, {form:.3f}, {spread(K, 3, .2):.3f}")
dl = {t: (0 if t == 1 else .05 * (-1) ** t) for t in range(1, 5)}
loss = parts(4, 7) - parts(4, 7, dl)
check("4 of 7: an error of 0.05 in the sums lowers the root by at most 0.05 sqrt(C(6, 3)) / 2", abs(loss) <= (.001 if CONTROLS else .05) * sqrt(comb(6, 3)) / 2, f"{loss:.4f}")

print("Lemma 2: the rests nearly share the key")
def slack(p, F, th=20, w=.2):
    G, bad = gap("latent", w, th, F)
    V = sqrt(1 / (.86 * b0) ** 2 + 2 * (1 + T * T * F))
    return V * (2 * sqrt(EPS / p) + 2 * sqrt(G * EPS / p) + sqrt(bad) / p) / (1 - 2 * sqrt(EPS / p))
d9, d6 = slack(2.0 ** -9, 5), slack(2.0 ** -6, 2.21)
check("one pass in 512 attempts, F < 5: delta under 2^-14", d9 < 2.0 ** -14, f"2^{log(d9, 2):.1f}")
F0 = (parts(T, N) - 2.0 ** -18 * sqrt(comb(N - 1, T - 1))) ** 2
check("one pass in 64 attempts, F < 2.21: delta under 2^-17, so some set has 2.20 or more", d6 < 2.0 ** -17 and 2.20 <= F0, f"2^{log(d6, 2):.1f}, {F0:.4f}")


def certificate(h):
    """The lower value of Theorem 1 (i) on small groups, and the sum of the sizes of its weights over their sum."""
    C = lambda a, b: comb(a, b) if 0 <= b <= a else 0
    k, ts, Q = N - T, range(1, m + 1), []
    cnt = np.array([C(m, t) * C(T - 1, T - t) for t in ts], float)
    for g in range(1, h + 1):
        nn, a = N - g, m - g
        for e in range(min(a, nn - a) + 1):
            q = np.zeros((m, m))
            for j in range(max(1, g - k), g + 1):
                b = k - g + j
                if e <= min(b, nn - b):
                    top = min(a, b)
                    sig = [sqrt(C(nn - w - e, a - w) * C(a - e, w - e) * C(nn - w - e, b - w) * C(b - e, w - e)) for w in range(top + 1)]
                    v = np.array([sum((-1) ** (w - s) * C(w, s) * sig[w] for w in range(s, top + 1)) if 0 <= (s := m - t - g + j) <= top and t >= j else 0. for t in ts]) / cnt
                    q += C(g, j) * j * np.outer(v, v)
            if q.any():
                Q.append(q)
    Q, eta = np.array(Q), np.ones(len(Q)) / len(Q)
    for _ in range(20000):
        A = np.tensordot(eta, Q, 1); d = np.sqrt(np.diag(A))
        lam = np.linalg.solve(A / np.outer(d, d), 1 / d) / d
        q = np.einsum("i,kij,j->k", lam, Q, lam)
        if lam.sum() - lam.sum() ** 2 / q.max() < 1e-7 * lam.sum():
            break
        eta = eta * np.sqrt(q); eta /= eta.sum()
    return lam.sum() ** 2 / q.max() / (T * comb(N, T) / comb(N, m)), np.abs(lam).sum() / lam.sum()


for h, a in ((2, 4.81), (3, 3.57), (4, 3.00), (5, 2.70)):
    F, r = certificate(h)
    check(f"groups of {h}: some set has {a} or more", 0 <= F * (1 - d9 * r) ** 2 - a < .011 and r < {2: 1.1, 3: 1.3, 4: 2.3, 5: 4.2}[h], f"{F * (1 - d9 * r) ** 2:.3f}, weights {r:.2f}")


def onward(F, b, w):
    """The least count over all mean lengths from F to 2^40."""
    g = [F * x for x in (1, 1.01, 1.03, 1.1, 1.3, 2, 4)] + [F * 4 * 16.0 ** i for i in range(1, 10)] + [2.0 ** 40]
    g = sorted(x for x in g if x <= 2.0 ** 40)
    return min(rests(lo, b, w, top=hi, cuts=np.arange(7.7, 8.3, .05) if lo < 1.5 * F else np.arange(1, 8, .5)) for lo, hi in zip(g[:-1], g[1:]))


print("Table 2: attempts at 17 of 25, for tests on latents")
for F, a, c in ((2.20, 60, 33), (2.70, 93, 48), (3.00, 119, 59), (3.57, 182, 85), (4.81, 411, 172)):
    at_least(f"some set, from F = {F}", onward(F, b0, wb), a)
    at_least("the same at 0.86 b0", onward(F, .86 * b0, wb), c)
for F, eq, a, c in ((2.209, 1, 62, 34), (2.395, 1, 74, 39), (3.035, 1, 126, 63), (3.598, 1, 195, 91), (4.395, 0, 317, 138)):
    at_least(f"a printed key, F = {F}", rests(F, b0, wb, equal=eq), a)
    at_least("the same at 0.86 b0", rests(F, .86 * b0, wb, equal=eq), c)
more = [rests(F, s * b0, wb, "score") / rests(F, s * b0, wb) - 1 for F in (2.2, 4.81) for s in (1, .86)]
check("one score adds 3 to 6%", .025 < min(more) < .035 and .055 < max(more) < .065, ", ".join(f"{x:.3f}" for x in more))
about("independent parts in the form of Theorem 1: 16.8", rests(1, b0, wb), 16.8, .01)
about("the same with the root of 2.21 put in: 70", rests(1, sqrt(2.21) * b0, wb), 70, .01)
slopes = [log(rests(F, s * b0, wb, equal=eq)) / (T * s * b0 * sqrt(F)) for F, eq in ((2.2, 0), (2.209, 1), (3.598, 1), (4.81, 0)) for s in (1, .86)]
check("the slope is 7.9 to 8.1", 7.9 <= min(slopes) < 7.96 and 8.04 < max(slopes) <= 8.1, f"{min(slopes):.2f} to {max(slopes):.2f}")
added = [log(max(1, x) / rests(1, b0, wb)) / log(rests(1, sqrt(2.21) * b0, wb) / rests(1, b0, wb)) for x in (onward(2.20, b0, wb), rests(2.209, b0, wb, equal=True))]
check("the counts for some set and for the best sharing recover nine tenths of the exponent that the root adds", .88 < min(added) and max(added) < .93, ", ".join(f"{x:.2f}" for x in added))
edge = [brentq(lambda F: rests(F, s * b0, wb, cuts=np.arange(7.8, 8.2, .05)) - 133, 2, 9, xtol=1e-5) for s in (1, .86)]
check("133 attempts from F = 3.15 and 4.33, rounded up", 0 <= 3.15 - edge[0] < .01 and 0 <= 4.33 - edge[1] < .01, f"{edge[0]:.3f}, {edge[1]:.3f}")
def row(s1, s2, s3, r1=6.3, r2=1.41, cell=0):
    """b0 and the largest weight at the deviations of a printed row: s1 on five polynomials, s2 on five and s3 on the centred one.
    The printed s2 and s3 hold the rounding of the cells, and cell = 4092 takes it off, as specs/glaze-centred.md does."""
    s2, s3 = (sqrt(s * s - T * cell * cell / 12) for s in (s2, s3))
    a = n * tau * np.array([(r1 / s1) ** 2] * 5 + [(r2 / s2) ** 2] * 5 + [(r2 / s3) ** 2])
    return sqrt(a.sum()), a.max() / a.sum()


for name, s, cell, x, e, two in (("the printed deviations of Glaze's centred row", (135000, 29000, 60000), 0, .842, 4.52, 124), ("its nonces alone", (135000, 29000, 60000), 4092, .849, 4.46, 128),
                                 ("the printed deviations of the joined form", (135000, 31000, 60000), 0, .815, 4.84, 106), ("its nonces alone", (135000, 31000, 60000), 4092, .820, 4.77, 109)):
    bj, wj = row(*s, cell=cell)
    ej = brentq(lambda F: rests(F, bj, wj, cuts=np.arange(7.8, 8.2, .05)) - 133, 2, 12, xtol=1e-5)
    check(f"{name}: {x:.3f} b0, 133 attempts from F = {e}, rounded up", abs(bj / b0 - x) < .001 and 0 <= e - ej < .01, f"{bj / b0:.3f}, {ej:.3f}")
    y = rests(4.395, bj, wj)
    check(f"two blocks there: {two}, rounded down", two <= y < two + 1, f"{y:.1f}")
# The error for a pass on Glaze's centred row 12: its level is in specs/glaze-centred.md, and Q_a(Z - 1) at Q_a = 2^72 in glaze_centred_rows.out.
HERE = Path(__file__).resolve().parent
found = lambda path, pattern: float(re.search(pattern, (HERE / path).read_text(), re.M).group(1).replace(",", ""))
nats = found("../../../specs/glaze-centred.md", r"^\| 12 \| \| 17 of 25 \| 17 \| 135,000 \| 29,000 \| 60,000 \| \S+ \| (\S+) \|") / 1000
block, each = exp(nats) / (1 - exp(-3.5)), found("glaze_centred_rows.out", r"^12 \| \d+; \d+ \| (\S+) \|") / 2.0 ** 72 * EPS * 2.0 ** 64
check("Glaze calls one attempt in 388 and charges 2^-74 for each, which is 2^-65.5 a pass", round(block) == 388 and abs(log(each * block, 2) + 65.5) < .05, f"{block:.1f}, 2^{log(each, 2):.1f}, 2^{log(each * block, 2):.1f}")
for name, cell, printed in (("printed deviations", 0, 57), ("nonces alone", 4092, 59)):
    about(f"this row on its own key (F = 2.40, one score), {name}: about {printed}", rests(2.40, *row(135000, 29000, 60000, 7.2, 1.475, cell), "score", True, eps=each * block, cuts=np.arange(7.8, 8.8, .05)), printed, .01)


def cut(b):
    err = lambda lg: exp(lg + log_ndtr(b - (k := (b * b / 2 - lg) / b))) - 2 * exp(lg / 2 - b * b / 8 + log_ndtr(b / 2 - k)) + exp(log_ndtr(-k)) - EPS * exp(lg)
    return exp(-brentq(err, -9.6 * b - 1, -3 * b))
for F, a, c in ((2.21, 82, 43), (3.60, 302, 130), (4.40, 575, 224)):
    about(f"the cut on whole rests of one length, F = {F}", cut(T * b0 * sqrt(F)), a)
    about("the same at 0.86 b0", cut(.86 * T * b0 * sqrt(F)), c)
keys = [(F, eq, s) for s in (1, .86) for F, eq in ((2.209, 1), (3.598, 1), (4.395, 0))]
slopes = [log(cut(s * T * b0 * sqrt(F))) / (s * T * b0 * sqrt(F)) for F, _, s in keys]
check("on these three keys the slope of the cut is 8.5 to 8.8", 8.5 <= min(slopes) < 8.55 and 8.75 < max(slopes) <= 8.8, f"{min(slopes):.2f} to {max(slopes):.2f}")
over = [cut(s * T * b0 * sqrt(F)) / rests(F, s * b0, wb, equal=eq) for F, eq, s in keys]
check("there the cut over the count is 1.3 to 1.8 at b0, and 1.2 to 1.6 at 0.86 b0", [round(f(x), 1) for x in (over[:3], over[3:]) for f in (min, max)] == [1.3, 1.8, 1.2, 1.6], ", ".join(f"{x:.3f}" for x in over))
print("All hard pairs")
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, .83), (16, .455)]
def line(x):
    L = [(log(a), log(b)) for a, b in HARD]
    i = min(max(0, sum(x >= q[0] for q in L) - 1), len(L) - 2)
    return L[i][1] + (L[i + 1][1] - L[i][1]) * (x - L[i][0]) / (L[i + 1][0] - L[i][0])
xs = np.unique(np.concatenate([np.arange(log(.5), log(1.2), .05), np.arange(log(1.2), log(1.7), .003), np.arange(log(1.7), log(4), .05)]))
cells = [(shift(exp(line(xs[0])), 0)[0], .2), (shift(0, exp(xs[-1]))[0], 1 / 6)]
cells += [(shift(exp(line(b)), exp(a))[0], max(shift(exp(line(a)), exp(a))[1].max(), shift(exp(line(b)), exp(b))[1].max())) for a, b in zip(xs[:-1], xs[1:])]
low = min(min(rests(lo, b, w, top=hi, cuts=(1, 3, 5, 6, 7, 7.5) if lo > 3 else (7.9, 8.0, 8.05, 8.1)) for lo, hi in ((2.2, 2.21), (2.21, 2.4), (2.4, 3.1), (3.1, 2.0 ** 12), (2.0 ** 12, 2.0 ** 40))) for b, w in cells)
at_least("any hard pair, from F = 2.20", low, 60)

print("Tests on the signers' draws, on seeds for groups")
AL = {2: [89.37, 238.4, 2360, 2360, 5898, 2360, 2360, 337.1, 84.26], 3: [91.68, 201.2, 738.8, 4969, 6211, 1657, 2485, 709.8, 29.58],
      4: [84.2, 184.8, 678.5, 1318, 6587, 2635, 2635, 188.2, 94.09]}
held = {2: (4.74, 364, 156, 243, 113, 4.49, 310, 136, 149, 74), 3: (3.43, 151, 73, 93, 49, 3.26, 133, 66, 62, 35), 4: (2.84, 96, 50, 51, 29, 2.70, 86, 45, 37, 22)}
for h, pr in held.items():
    B = sum(comb(m - 1, z - 1) * (1 if z <= h else h // gcd(z, h)) / AL[h][z - 1] for z in range(1, m + 1)) * (1.1 if CONTROLS else 1)
    F1, Fk, F = 1 / B, ((T - 1) / B + 1 / (B + T * (m - 1) / AL[h][0])) / T, m / h
    check(f"h = {h}: first level of the printed key {pr[0]}, or {pr[5]} if the key is read", 0 <= F1 - pr[0] < .01 and 0 <= Fk - pr[5] < .01, f"{F1:.3f}, {Fk:.3f}")
    bud = lambda k: sum(comb(k, z) * (1 if z <= h else z // gcd(z, h)) / AL[h][z - 1] for z in range(1, k + 1))
    d, g = bud(m), bud(m - 1)
    Fw = ((T - 1) / (d - g) + 1 / (d + (T - 1) * g)) / T
    about(f"h = {h}: the whole first level of the printed key", level(Fw, b0, W, d / (d - g), 1 / ((d - g) * T * Fw)), {2: 35, 3: 37, 4: 39}[h], .03)
    Fa = F * ((T - 1) / T) ** 2
    mu = np.linspace(0, 1, 2001)
    inv = max(2, ((1 + mu[1:]) * np.minimum(1 / np.maximum(mu[:-1], 1e-9), T * Fa - (T - 1) ** 2 / (T * (1 + mu[1:])))).max())
    for s, i in ((1, 0), (.86, 1)):
        at_least(f"h = {h}, printed key, {s} b0", level(F1, s * b0, W, F1, 1 / T), pr[1 + i])
        at_least(f"h = {h}, any key on such seeds, {s} b0", level(F, s * b0, W, F + 1, 1 - (T - 1) / (T * (F + 1))), pr[3 + i])
        at_least(f"h = {h}, printed key, key read, {s} b0", level(Fk, s * b0, W, 1 / B, 1 / (T * B * Fk)), pr[6 + i])
        at_least(f"h = {h}, any key on such seeds, key read, {s} b0", level(Fa, s * b0, W, inv, min(1, inv / (T * Fa))), pr[8 + i])

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
