"""Constants and prices of progress for robust Frazil as specified (proofs/frazil-robust-progress.md).

Run:  python3 frazil_robust_progress.py              (about four minutes on four cores)

1. The bound p+ on the chance of a pass given the nonce (Lemma 8, which writes varsigma for tau, beta for t and a bar over g), with samples of its steps.
2. The chances by row. 3. The queue and the stock, by a search over all moves (Lemma 5).
4. Tails and means of Theorem 3. 5. Prices until f are out. 6. Sizes of the terms.
7. The test on the rate (Lemma 10): its constants, and short runs of it on sampled keys.
"""
import hashlib
import sys
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, cosh, exp, expm1, log, log2, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.stats import binom, nbinom

from _moulin_tables import CAPS, FILTER, Consts, Key, Q, rd, star, times
from names_tables_costs import B as COSTS, dead, dispute, row

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


LEVELS = (718184876, 725564251, 743771059, 788874764, 901316350, 1183131647, 1892486559, 3684158919)      # section 1 of the specification, less 392e9
FIRST = (2, 3, 5, 6, 7, 9, 10, 12)      # the panels T_1 there
V1, G, P = 8 / 3, 128, 60392640 * Q + 1
D1 = 12 * 43 * Q / 2 ** 17
L, B = 2 ** 17 / (V1 * D1), 3140 / (sqrt(V1) * D1)
LAM, EPS_T = 9.13 * B, 2 ** -42.4
g = -expm1(-L / G) * G / L

print("1. The chance of a pass given the nonce")
unit = 49 / (256 * V1 * D1 ** 2)
m1, m2, top = unit * 256 * CAPS[0], unit ** 2 * 256 * (CAPS[0] ** 2 + 2 * CAPS[1]), unit * (CAPS[0] + 16 * sqrt(CAPS[1]))
s = 130 * log(2)
tau2 = m1 + 2 * sqrt(m2 * s) + 2 * top * s
lift = 1 + tau2 * (cosh(16 * sqrt(tau2)) - 1) / (256 * tau2)
plus = exp(-LAM) * (g + 2 ** -40) * (1 + EPS_T) * lift + 2 ** -30
print("   L %.4f, level %.5f, g %.5f; sum, sum of squares and largest of the eigenvalues %.6f, %.3e, %.3e; tau^2 <= %.5f, mean of cosh <= %.5f, p+ <= %.5f" % (L, LAM, g, m1, m2, top, tau2, lift, plus))
check("exp(-level) g is under 0.58396, tau^2 under 0.01533 with a mean under 0.00234, the mean of cosh under 1.0106 and p+ under 0.591",
      exp(-LAM) * g < 0.58396 and G / P < 2 ** -40 and tau2 < 0.01533 and m1 < 0.00234 and 1 + (cosh(16 * sqrt(0.01533)) - 1) / 256 < 1.0106 and 0.58396 * 1.0106 * (1 + 2 ** -38) + 2 ** -30 < 0.591)
PLUS = 0.591
rng, C = np.random.default_rng(1), Consts(3, 8, 12, 17, comb(25, 8))
while True:
    key = rng.integers(-4, 5, 2816)
    gam = (star(key[:1280], key[:1280]) + 12 * star(key[1280:], key[1280:]))[:128]
    if gam[0] <= CAPS[0] and (gam[1:] ** 2).sum() <= CAPS[1]:
        break
spectrum = np.fft.fft(np.concatenate([gam, [0], -gam[:0:-1]]) * np.exp(1j * np.pi * np.arange(256) / 256)).real
check("on a sampled key the eigenvalues sum to 256 Gamma_0 and keep the bound on the largest (%.0f <= %.0f)" % (spectrum.max(), gam[0] + 16 * sqrt((gam[1:] ** 2).sum())),
      abs(spectrum.sum() / (256 * gam[0]) - 1) < 1e-9 and 0 <= spectrum.min() and spectrum.max() <= gam[0] + 16 * sqrt((gam[1:] ** 2).sum()))
cs, tried = [], 0
while len(cs) < 20000:
    c = np.zeros(256, np.int64)
    c[rng.choice(256, 49, replace=False)] = 1 - 2 * rng.integers(0, 2, 49)
    auto, tried = star(c, c)[:128], tried + 1
    if (auto[1:] ** 2).sum() <= FILTER:
        cs.append((c, auto[0] * gam[0] + 2 * auto[1:] @ gam[1:]))
cm, shift = np.array([c for c, _ in cs]), np.array([q for _, q in cs]) / (2 * V1 * D1 ** 2)
share = len(cs) / tried
none = (1 - share) ** 16
print("   admitted share %.3f, so no pick with %.0e" % (share, none))
worst, ratio, sizes = 0, [], []
for _ in range(300):
    x = np.concatenate([C.tab[0].draw(rng, 1280), C.tab[1].draw(rng, 1536)])
    u = star(x[:1280], key[:1280]) + 2 * star(x[1280:], key[1280:])
    t, t2 = (cm @ u) * L / 2 ** 17, 49 * (u @ u) / 256 * (L / 2 ** 17) ** 2
    ratio.append((t * t).mean() / t2)
    sizes.append(t2)
    worst = max(worst, (np.cosh(t) * np.exp(-shift)).mean())
print("   over 300 nonces: tau^2 from %.4f to %.4f, mean of t^2 over tau^2 from %.3f to %.3f, largest mean of exp(theta) %.5f" % (min(sizes), max(sizes), min(ratio), max(ratio), worst))
check("the mean of t^2 over admitted challenges is tau^2, within the error of the sample", 0.96 < min(ratio) and max(ratio) < 1.04 and abs(np.mean(ratio) - 1) < 0.005)
check("sampled nonces lie under both bounds", max(sizes) < tau2 and worst < lift)
x = np.clip(times(cm[0], key) * -1, -1, 1) * np.repeat([13, 26], [1280, 1536])
u = star(x[:1280], key[:1280]) + 2 * star(x[1280:], key[1280:])
check("control: a nonce along c s passes the bound on tau^2 (%.2f), so the exception is needed" % (49 * (u @ u) / 256 * (L / 2 ** 17) ** 2), 49 * (u @ u) / 256 * (L / 2 ** 17) ** 2 > tau2)

print("\n2. By row: margin, the pass in the mean, the pass on the worst kit, the estimated share that Verify accepts on the panels of the specification, p_s at 2^-14 under the rate")
SET, PS, ETA = [(3 * f + 1, f) for f in range(1, 9)], {}, {}
for N, f in SET:
    ETA[f] = (392e9 + LEVELS[f - 1]) / 2 ** 40 * L - LAM
    fit = COSTS["chances"](COSTS["THREE"][0], N, f, FIRST[f - 1], 2 * f + 1, 11 if f == 1 else 12, 0)[1]
    least = exp(-LAM - 2 * ETA[f]) * g * (1 - 2 ** -27)
    PS[f] = least * fit - 2 ** -14
    print("   f = %d: %.5f, %.4f, %.4f, %.3f, %.4f" % (f, ETA[f], exp(-LAM - ETA[f]) * g, least, fit, PS[f]))
check("the margins are those of the formula, rounded up", all(0 <= ETA[f] - L * (10.9 * sqrt(comb(N, f)) * 2.0 ** -22 + 25 * (comb(N, f) + 1) / P) < 1e-9 for N, f in SET))
check("the worst kit costs under 0.41 per cent", all(exp(ETA[f]) < 1.0041 for f in ETA))
print("   releases that one cheater spoils in the mean, at most, with 1, 2, 4, 8 of 36 audited:", ["%.1f" % (ceil(10 * PLUS * (36 - a) / a) / 10) for a in (1, 2, 4, 8)])

print("\n3. The queue of the coordinator, with blame on several holders at once and a batch of all active holders after each move")


def search(f, s, honest, strike=True):
    """The most events, and whether each batch in stock always has exactly the active holders left. Holders under f cheat."""
    N, T = 3 * f + 1, 2 * f + 1

    @lru_cache(None)
    def go(queue, stays, named, stock):
        best, same = 0, True
        active = frozenset(range(N)) - named - {j for j, _ in queue}
        free = [j for j in range(f) if j not in named]
        for k in range(1, len(free) + 1):
            for who in combinations(free, k):
                for marks in range(2 ** k):
                    name = frozenset(j for i, j in enumerate(who) if marks >> i & 1)
                    late = [j for j in who if j not in name and j in active]
                    if not name and not late: continue
                    nm, st = named | name, list(stays)
                    q = [e for e in queue if e[0] not in nm]
                    for j in late + [None]:
                        while len(q) > f - len(nm):
                            q.pop(min(range(len(q)), key=lambda i: (q[i][1], i)))
                        if j is not None:
                            st[j] += 1
                            q.append((j, st[j]))
                    now = frozenset(range(N)) - nm - {j for j, _ in q}
                    kept = frozenset(b for b in ((b - set(who) if strike else b - nm) for b in stock) if len(b) >= T)
                    more = go(tuple(q), tuple(st), nm, kept | {now})
                    best, same = max(best, more[0] + len(set(who) & active)), same and more[1] and kept <= {now}
        return best, same
    start = frozenset(range(N)) - set(range(f, f + honest))
    return go(tuple((j, s) for j in range(f, f + honest)), (0,) * f, frozenset(), frozenset([start]))


found = {(f, s, h): search(f, s, h) for f in (1, 2, 3) for s in (1, 2, 3) for h in range(f + 1)}
for f in (1, 2, 3):
    print("   f = %d: most events with no honest holder late %d; with one, at 1, 2, 3 stays %s" % (f, found[f, 1, 0][0], [found[f, s, 1][0] for s in (1, 2, 3)]))
check("at most f events, or sf", all(v[0] <= (s * f if h else f) for (f, s, h), v in found.items()) and all(found[f, s, f][0] == s * f for f in (1, 2, 3) for s in (1, 2, 3)))
check("each batch that stays in stock has exactly the active holders left", all(v[1] for v in found.values()))
check("control: with no strike of late holders this fails", not search(2, 1, 0, strike=False)[1])

print("\n4. Theorem 3 among 25 at a launch, batches of 36 with one audited, lists of nine, at a cap of 2^40 attempts and 2^80 calls, with the advantages put to zero")
f, b, a, n1, ps, p0 = 8, 36, 1, 9, PS[8], 8e-9
check("no pick has a chance under 8e-9, and 0.6 times this is under 2^-27", none < p0 and 0.6 * p0 < 2 ** -27)


def eta(qh, q):
    """eta of Theorem 3 at 2^qh calls, a cap of 2^q and at most 2^64 batches. 2^-100 stands for the oracle terms of eps_1, which lie far under it."""
    one = 2.0 ** -100
    two = 2.0 ** (qh - 127) + 7 * 2.0 ** (2 * qh - 512) + (2.0 ** 64 + 3) * 2.0 ** (qh - 256) + f * 2.0 ** -63 + 2.0 ** (qh - 326)
    return one + two + 2.0 ** (q + qh - 375) + 2.0 ** (qh - 320) + 2.0 ** (q - 129) + 2.0 ** -184


E40 = eta(80, 40)


def least(test, lo=0, hi=10 ** 9):
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if test(mid) else (mid + 1, hi)
    return lo


for n in (1, 100, 10 ** 4, 10 ** 6):
    e = 2.0 ** -42
    v = least(lambda v: nbinom.sf(v, f, a / b) <= e)
    y = least(lambda y: binom.sf(y, f * (b - a) + v, PLUS) <= e)
    z = least(lambda z: binom.sf(z, 3 * n + 5000, n1 * p0) <= e)
    t = least(lambda t: binom.cdf(n + f + y + n1 * z, t, ps) <= e)
    t0 = least(lambda t: binom.cdf(n - 1, t, ps) <= 4 * e)
    one = f * (PLUS * (b - a) + PLUS * (b - a) / a)
    means = [ceil((n + one + (PLUS - ps) * w + 2 * 2.0 ** 40 * E40) / (ps - n1 * n1 * p0 - 2.0 ** -58)) for w in (b - a + n1, 64 * (b - a))]
    tail = binom.cdf(n + f + y + n1 * z, t, ps) + binom.sf(y, f * (b - a) + v, PLUS) + nbinom.sf(v, f, a / b) + binom.sf(z, t, n1 * p0) + t * 2.0 ** -58 + E40
    print("   n = %d: %d attempts with chance 2^%.1f (v %d, y %d, z %d; %d with no cheater); mean at most %d under the rule on starts, %d beside 64 batches; n/p_s %.1f" % (n, t, log2(tail), v, y, z, t0, *means, n / ps))
    assert t < 3 * n + 5000
    if n == 100:
        check("all terms of the tail at 100 signatures sum to under 2^-40", tail < 2.0 ** -40)

print("   listed attempts by part (e) of the proof under the rule on starts: %.2f n + %.0f; for passes at 0.56: %.2f s + %.0f; p+ - p_s from %.3f to %.3f" % (
    1 / ps, (f + f * PLUS * (b - a) / a + (f + 1) * (b - a + n1) * (PLUS - ps)) / ps + f * n1, 1 / 0.56, (f + (f + 1) * (b - a + n1) * (PLUS - 0.56)) / 0.56 + f * n1, PLUS - max(PS.values()), PLUS - min(PS.values())))

print("\n5. MB sent; received; core-minutes until f are out, at a launch: each event on a list of six | of nine | of 16 | on a batch | on a batch after false noise, one audited | four audited")


def events(N, f, kind, n1=9, out=None, **k):
    up = down = cpu = 0
    for left in range(f) if out is None else out:
        x = row(N, f, N - left, **k)
        ps, kept = PS[f], x["size"] - x["rho"]
        cost = 1 + PLUS * (n1 - 1) if kind == "list" else PLUS * kept * (1 + (kind == "noise") / x["rho"])
        more, lost = cost / ps, n1 if kind == "list" else kept      # attempts outside the audited set, and those among them that no later list names
        end = dispute(N, f, n1) if kind == "list" else dead(x, N, N - left, f)
        up += (more * (x["any"] - x["after"]) + (more - lost) * x["after"]) / x["a"] + (kind == "list") * n1 / x["bodies"] * x["after"] + end[0]
        down += more * x["down"] / x["a"] + end[1]
        cpu += more * x["secs"] / x["a"] + end[2]
    return up / 1e3, down / 1e3, cpu / 60


show = lambda v: "%.2f; %.1f; %.3g" % v
T = {}
for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6), (25, 8)):
    T[N] = [events(N, f, "list", 6), events(N, f, "list", 9), events(N, f, "list", 16), events(N, f, "batch"), events(N, f, "noise"), events(N, f, "noise", rho=4)]
    print("  ", (N, f), " | ".join(map(show, T[N])))
check("among 25 a batch for each event stays under 9.1 MB and false noise under 15.1; lists of nine pass 1.3", T[25][3][0] < 9.1 and T[25][4][0] < 15.1 and T[25][1][0] > 1.3)
print("   the stock that is left adds, in attempts and in MB sent among 25 in calm and with eight out: under the rule on starts, and beside 64 batches:",
      ["%.1f, %.2f, %.2f" % ((PLUS / PS[8] - 1) * w, *((PLUS / PS[8] - 1) * w * row(25, 8, M)["any"] / row(25, 8, M)["a"] / 1e3 for M in (25, 17))) for w in (44, 64 * 35)])
print("   one event while 2f + 1 prepare, MB sent: on a batch, after false noise; each batch that idles, and 64 of them:",
      ["%.1f, %.1f; %.1f, %.0f" % (events(N, f, "batch", out=[f])[0], events(N, f, "noise", out=[f])[0], idle, 64 * idle)
       for N, f in ((4, 1), (25, 8)) for x in [row(N, f, N - f)] for idle in [(PLUS / PS[f] * 35 * x["any"] - 35 * x["after"]) / x["a"] / 1e3]])



def both(N, f, batch, noise, new, **k):
    """The model of the proof, where an event can lose a batch, a release and a list of six: as Table 3 there charges it, and by Theorem 3. MB sent."""
    up = 0
    for left in range(f):
        x = row(N, f, N - left, **k)
        kept = x["size"] - x["rho"]
        lost = 6 + batch * kept
        more = (1 + PLUS * (lost - 1 + noise * kept / x["rho"])) / PS[f] if new else (1 + noise * x["test"] * kept / x["rho"]) * x["a"] + lost
        up += (more * (x["any"] - x["after"]) + (more - lost + 3) * x["after"]) / x["a"] + dispute(N, f)[0] + batch * dead(x, N, N - left, f)[0]
    return up / 1e3


ROWS = ((0, 0, {}), (1, 0, {}), (1, 1, {}), (1, 1, dict(rho=4)))
print("   the model of the proof among 25, MB sent as Table 3 charges them and by Theorem 3:", ["%.1f, %.1f" % tuple(both(25, 8, b, n, new, **k) for new in (0, 1)) for b, n, k in ROWS])
rise = [[100 * (both(N, f, b, n, 1, **k) / both(N, f, b, n, 0, **k) - 1) for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (19, 6), (25, 8))] for b, n, k in ROWS]
print("   per cent more by Theorem 3, least and most over the groups:", ["%.1f to %.1f" % (min(r), max(r)) for r in rise])
check("the charges return 1.3, 9.1, 15.1 and 10.9, and Theorem 3 adds under 3 per cent", [round(both(25, 8, b, n, 0, **k), 1) for b, n, k in ROWS] == [1.3, 9.1, 15.1, 10.9] and max(map(max, rise)) < 3)

print("\n6. Base-2 logarithms of terms at 2^qh calls, 2^q attempts and 2^(q - 5) batches: tags; the coordinator's bytes; audits and (Z1); the coin; the exception of Lemma 8; short names")
for qh, q in ((80, 40), (100, 50), (128, 64)):
    print("   (%d, %d): %.0f; %.0f; %.0f; %.0f; %.0f; %.0f" % (qh, q, qh - 127, qh - 256 + log2(2 ** (q - 5) + 3), 3 - 63, q + qh - 375, q - 129, q - 5 - 58))
f = 8
print("   eta, and the attempts that 2 Q eta adds to the mean:", ["(%d, %d): 2^%.1f, %.3g" % (qh, q, log2(eta(qh, q)), 2.0 ** (q + 1) * eta(qh, q) / PS[8]) for qh, q in ((80, 40), (80, 64), (100, 50))])

print("\n7. The test on the rate")
check("25 members at 2^-88.4 each, twice, stay under 2^-82", 2 * (expm1(25 * 2 ** -88.4) + 2 ** -200) < 2 ** -82)
check("Hoeffding's bound at 2^36 draws and a gap of 2^-15 - 2^-82 is under 2^-184", 2 * 2 ** 36 * (2 ** -15 - 2 ** -82) ** 2 / log(2) > 184)
check("the mean over D of exp(-L gap) misses g by less than 2^-40", 2 * (G + 1) * -expm1(-L / G) / P < 2 ** -40)


def draws(job):
    """The mean of P^-, counted if Pick gives c and the stock verifier accepts, over m attempts on the sums of Lemma 10 (floats stand for the samplers)."""
    f, seed, m = job
    T1, T2, r, rng = FIRST[f - 1], 2 * f + 1, 11 if f == 1 else 12, np.random.default_rng(seed)
    K, k = Consts(3, f, T1, T2, comb(3 * f + 1, f), r), Key(rng)
    mu = hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + b"\0\0m").digest(64)
    far, top, out = (G - 6) * L / G - LAM - 2 * ETA[f] - 2 ** -14, LAM + 4 * L / G - 2 ** -14, np.zeros(m)
    for i in range(m):
        x, hid = K.nonce(rng), rng.integers(0, Q, 1280)
        y = np.rint(K.d1 * x[:1280] + sqrt(T1 * K.V1) * rng.standard_normal(1280)).astype(np.int64)
        d = rng.integers(0, Q, (T2, 1536))
        d[-1] = (np.rint(K.d2 * x[1280:] + sqrt(T2 * K.V2) * rng.standard_normal(1536)).astype(np.int64) + k.A.times(hid) - d[:-1].sum(0)) % Q
        w = rd(((Q * (2 * ((d << r) // Q).sum(0) + T2) + 2 ** r) // 2 ** (r + 1) + k.A.times((y - hid) % Q)) % Q)
        got = k.pick(mu, w, rng.bytes(32))
        if got is not None:
            nu = times(got[3], k.s)
            theta = K.theta(x, nu)
            if -far <= theta <= top and k.finish(b"m", y + nu[:1280] + got[0], *got[1:4]):
                out[i] = exp(-LAM - 2 * ETA[f] + min(theta, LAM - 2 ** -14)) * (g - 2 ** -40) * (1 - EPS_T)
    return out.mean(), out.std() / sqrt(m)


with Pool(4) as pool:
    runs = pool.map(draws, [(f, 100 * f + i, 2000) for f in (1, 8) for i in range(6)], 1)
for f, got in ((1, runs[:6]), (8, runs[6:])):
    means, err = np.array([x for x, _ in got]), max(e for _, e in got)
    print("   f = %d, six keys, 2,000 draws each: means %s, standard error %.4f at most, mean of all %.4f" % (f, " ".join("%.3f" % x for x in means), err, means.mean()))
    check("   each mean lies within four standard errors of the estimate %.4f" % PS[f], abs(means - PS[f]).max() < 4 * err)
sys.exit(1 if bad else 0)
