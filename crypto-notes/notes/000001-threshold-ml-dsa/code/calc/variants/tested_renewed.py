"""Does a rejection test pay on a key that is renewed? Bytes per signature, tested against untested, on f + 1 groups.

A cut at k deviations on a shift b is priced by Renyi divergence at 192 bits, with the best coin for the simulator.
Both sides lose 1.3 bits per key. Run: python3 tested_renewed.py
"""
from functools import cache
from math import exp, log, log2, pi, sqrt

import numpy as np
from scipy.special import erfcx, ndtr

from _majority_rows import GAP, Q, TAU, best, life, outage

HID, HINT = (0, 18000, 21372, 22369, 23116, 23747, 26000), (.001, .005, .041, .077, .119, .166, .5)
rime = lambda h: np.where(h >= 26000, 1.0, np.exp(np.interp(h, HID, np.log(HINT))))  # failures under Rime's steering
nilas = lambda g: np.where(g > 18000, 1.0, np.exp(np.interp(g, list(GAP), [log(x / 100) for x in GAP.values()])))  # 16 offsets
tail = lambda x: ndtr(-x)
BS, KS, LQ = np.geomspace(.004, .6, 50), np.linspace(-3, 9.5, 626), np.arange(2, 34.01, .25)
HS, BW, ZS = np.arange(17000, 25001, 500.), np.arange(7, 12.01, .125), np.geomspace(4e3, 125e3, 36)
BUD = np.geomspace(700, 4e8, 260)
LIFE = np.array([life(x) for x in BUD])


def loss(b, log_attempts):
    """Bits lost at each cut in KS over the given numbers of attempts, and the pass rate at each cut."""
    g = np.exp(-(KS * b + b * b / 2))
    d = np.maximum(g * tail(KS) - tail(KS + b), 0)
    per = [(0, np.log1p(d))]
    for al in 2 ** (np.arange(6, 60) / 3):
        m = np.exp(-KS * KS / 2) * erfcx((KS + al * b) / sqrt(2)) / 2
        per.append((192 / al, np.log1p(np.maximum(g * np.expm1(np.log1p(m - tail(KS)) / al) + d, 0))))
    c0, c1 = np.array([x for x, _ in per])[:, None], np.array([y for _, y in per]) / log(2)
    return [(c0 + 2**e * c1).min(0) for e in log_attempts], g - d


@cache
def table(bits):
    out = np.full((len(BS), len(LQ)), -50.0)
    for i, b in enumerate(BS):
        lost, p = loss(b, LQ)
        for j, x in enumerate(lost):
            a = np.argmax(x <= bits)
            if x[a] <= bits:
                t = (log(x[a - 1]) - log(bits)) / (log(x[a - 1]) - log(x[a])) if a else 1
                out[i, j] = np.log(p[a - 1]) * (1 - t) + np.log(p[a]) * t
    return out


def ln_pass(bits, b):
    return np.stack([np.interp(np.log(b), np.log(BS), table(bits)[:, j] / BS, right=-1e3) * b for j in range(len(LQ))], -1)


def wide(p, budget, n):
    s2 = p * p * (1 + np.sqrt(budget / TAU))
    return np.sqrt(n * (budget / (1 / p**2 - 1 / s2) + 4 + TAU * s2))


def front(x, lasts, a):
    o = np.argsort(x)
    x, lasts, a = x[o], lasts[o], a[o]
    keep = lasts > np.maximum.accumulate(np.r_[0, lasts[:-1]])
    return x[keep], lasts[keep], a[keep]


def full(n, share, var=(20 / 3, 20 / 3), kind=False):
    """A test on both parts of a stock key: one attempt per batch, bits first, free format. kind: in turn, shaped nonces."""
    h, bw, z = (x.ravel() for x in np.meshgrid(HS, BW, ZS))
    v2 = h**2 / n - (Q / 2**bw) ** 2 / 12
    b = np.sqrt(TAU * (var[0] * 1280 * n / z**2 + var[1] * 1536 / np.maximum(v2, 1)))
    h, bw, z, b = (x[b < .55] for x in (h, bw, z, b))
    comb = ((1 - rime(h)) * (1 - 2 * tail(524092 / z)) ** 1280)[:, None]
    lp = ln_pass(1.3, b)
    a = (sum(np.exp(-i * .915 * lp) for i in range(1, n + 1)) / n if kind else np.exp(-n * lp)) / comb
    x = share * (a * 192 * bw[:, None] + 160 * (np.log2(z / sqrt(n)) + 2.15)[:, None] / comb)
    return front(x.ravel(), (2.0**LQ / a).ravel(), a.ravel())


def cheapest(n, share, bits=1.3):
    """A test on a stock s2 only, s1 flooded under the ledger, groups that test in turn, shaped nonces (0.915 ln M)."""
    h, bw = (x.ravel() for x in np.meshgrid(HS, BW))
    b = np.sqrt(TAU * 20 / 3 * 1536 / np.maximum(h**2 / n - (Q / 2**bw) ** 2 / 12, 1))
    h, bw, b = (x[b < .55] for x in (h, bw, b))
    comb, out = (1 - rime(h))[:, None], []
    for part in (.05, .1, .2, .3, .45, .6):  # the share of the loss that goes to s1
        p1 = sqrt(-log((2 ** (part * bits / 1280) - 1) / 2) * 81 / (2 * pi * pi))
        lp = .915 * ln_pass(round(bits * (1 - part), 3), b)
        a = sum(np.exp(-i * lp) for i in range(1, n + 1)) / n / comb
        lasts = 2.0**LQ / a
        z = wide(p1, np.exp(np.interp(np.log(np.maximum(lasts / comb, 1)), np.log(np.maximum(LIFE, 1e-9)), np.log(BUD), right=69)), n)
        ok = np.maximum((1 - 2 * tail(524092 / z)) ** 1280, 1e-9)
        x = share * (a * 192 * bw[:, None] + 160 * (np.log2(z / sqrt(n)) + 2.15) / comb) / ok
        out.append(front(x.ravel(), (lasts * ok).ravel(), a.ravel()))
    return front(*map(np.concatenate, zip(*out)))


def first_alone(n, share, bits=1.3, fail=rime, var=20 / 3, post=None):
    """A test on a stock s1 only, s2 flooded under the ledger, groups that test in turn, shaped nonces."""
    z, bw = (x.ravel() for x in np.meshgrid(np.geomspace(1150 * sqrt(n), 125e3, 60), BW))
    out = []
    for part in (.25, .4, .6, .75, .9, .95):  # the share of the loss that goes to s1
        p2 = post or sqrt(-log((2 ** ((1 - part) * bits / 1536) - 1) / 2) * 81 / (2 * pi * pi))
        lp = .915 * ln_pass(bits if post else round(bits * part, 3), np.sqrt(TAU * var * 1280 * n) / z)
        a = sum(np.exp(np.minimum(-i * lp, 600)) for i in range(1, n + 1)) / n
        shown = 2.0**LQ / a
        d = wide(p2, np.exp(np.interp(np.log(np.maximum(shown, 1)), np.log(np.maximum(LIFE, 1e-9)), np.log(BUD), right=69)), n)
        ok = np.maximum((1 - fail(np.sqrt(d**2 + n * (Q / 2 ** bw[:, None]) ** 2 / 12))) * (1 - 2 * tail(524092 / z[:, None])) ** 1280, 1e-9)
        x = share * (a * 192 * bw[:, None] + 160 * (np.log2(z / sqrt(n)) + 2.15)[:, None]) / ok
        out.append(front(x.ravel(), (shown * ok).ravel(), (a / ok).ravel()))
    return front(*map(np.concatenate, zip(*out)))


def tested(c, fixed, key, most=1e18):
    t = c[0] + fixed + key / np.minimum(c[1], most)
    return t.min(), c[2][t.argmin()], c[1][t.argmin()]


def untested(n, share, fixed, key, fail, most=1e18, post=(6, 6)):
    """No test, posterior widths of 6 (1.26 bits), Nilas's ledger."""
    bw, (w, dev) = np.arange(7, 13.5, .05)[None, :], (wide(p, BUD, n)[:, None] for p in post)
    ok = np.maximum((1 - fail(np.sqrt(dev**2 + n * (Q / 2**bw) ** 2 / 12))) * (1 - 2 * tail(524092 / w)) ** 1280, 1e-9)
    t = (share * (192 * bw + 160 * (np.log2(w / sqrt(n)) + 2.15)) + fixed) / ok + key / np.clip(LIFE[:, None] * ok, 1e-9, most)
    t = np.where((ok > .3) & (LIFE[:, None] >= 1), t, 1e18)
    return t.min(), (LIFE[:, None] * ok).ravel()[t.argmin()]


def level(c, n, share, fixed, key, fail):
    """The least price of a root at which the test draws level, in MB (inf: none up to 20 GB)."""
    return next((r / 1e6 for r in np.geomspace(2e5, 2e10, 240) if tested(c, fixed, key + r)[0] < untested(n, share, fixed, key + r, fail)[0]), np.inf)


b0 = sqrt(TAU * 20 / 3 * (40 + 1536) / 222.8e6)
KS = np.linspace(-3, 12, 751)
lost, p = loss(b0, [70.6])
print(f"control: over 2^70.6 attempts at 0.65 bit the model gives ln M = {-log(p[np.argmax(lost[0] <= .65)]):.3f}, under the proved row's 0.479")
KS = np.linspace(-3, 9.5, 626)
at = lambda e: exp(ln_pass(1.3, np.array([.1]))[0, int((e - 2) * 4)])
print(f"control: the pass rate at b = 0.1 falls by under 3% from 2^8 to 2^9 attempts: {at(8):.3f}, {at(9):.3f}")
print(f"control: the loosest cut must fail over 2^8 attempts at b = 0.1: it loses {loss(.1, [8])[0][0][np.argmax(KS >= 0)]:.0f} bits")
print(f"control: the shared model and this script on Nilas at 17: {best(1 / 17, [(17, 1)], 1, 112, 7837, post=(6, 6), coded=1 / 17)['bytes']:.0f}, {untested(17, 1, 112, 7837, nilas)[0]:.0f}")
groups = lambda f, s: (f + 1, s, 48 + 64 * s + 32 * f, 4480 * s + 48 + 3309 * (f + 1) / 17)
turns = lambda t, f: (f + 1, (f + 1) / t, (112 + 32 * (t - f - 1)) * (f + 1) / t, 7837 * (f + 1) / t)
print("\nCells: vouches, roots at 0.36 and 3.4 MB at the best life, these roots on keys of a day. Then the levels in MB,")
print("against Rime's steering and against 16 offsets. In brackets: commitments per signature and life.")
for name, (n, s, fixed, key) in [(f"17 signers, f = {f}, disjoint groups", groups(f, s)) for f, s in ((1, 1 / 8), (2, 1 / 5), (3, 1 / 4), (4, 1 / 3))] + [
        (f"{f + 1} of {t} in turn, mean", turns(t, f)) for t, f in ((3, 1), (5, 2), (9, 4), (17, 8), (25, 12))]:
    cols = ((0, 1e18), (363e3, 1e18), (3.41e6, 1e18), (363e3, 1440), (3.41e6, 1440))
    print(name)
    for text, c in (("full test", full(n, s)), ("full test, in turn, shaped", full(n, s, kind=True)), ("s2 alone, in turn, shaped", cheapest(n, s)),
                    ("s1 alone, in turn, shaped", first_alone(n, s))):
        print(f"  {text}:", " | ".join("%.0f (%.2f, %d)" % tested(c, fixed, key + r, m) for r, m in cols), "| level",
              *(f"{level(c, n, s, fixed, key, x):.3g}" for x in (rime, nilas)))
    for text, fail in (("no test, Rime's steering", rime), ("no test, 16 offsets", nilas)):
        print(f"  {text}:", " | ".join("%.0f (%d)" % untested(n, s, fixed, key + r, fail, m) for r, m in cols), flush=True)
n, s, fixed, key = groups(1, 1 / 8)
print("\nrung 3 on both sides (pieces of deviations 7.5 and 1.5), f = 1, root at 3.4 MB: full test, no test at Rime's steering:",
      f"{tested(full(n, s, (56.2, 2.25)), fixed, key + 3.41e6)[0]:.0f}, {untested(n, s, fixed, key + 3.41e6, rime, post=(7.5, 1.5))[0]:.0f}")
print(f"the test on s1 alone in that cell: on rung 3 {tested(first_alone(n, s, var=56.2, post=1.5), fixed, key + 3.41e6)[0]:.0f}, on rung 2 with 16 offsets {tested(first_alone(n, s, fail=nilas), fixed, key + 3.41e6)[0]:.0f}")
lasts = untested(n, s, fixed, key + 3.41e6, rime)[1]
more = [tested(tuple(x[c[1] >= lasts * 2**e] for x in c), fixed, key + 3.41e6)[0] for e in (1, 2, 3) for c in [cheapest(n, s, 1.3 + e)]]
print(f"the same cell on rung 2 if each doubling of the life past the untested one earns a bit: {min(more):.0f}")
for n in (2, 9):
    gap = np.sqrt(wide(6, BUD, n) ** 2 + n * (Q / 2**12) ** 2 / 12)
    print(f"longest life with no test at 1% failed, {n} groups, 16 offsets and Rime's steering:", *(int(LIFE[x(gap) <= .01].max()) for x in (nilas, rime)))
print("noise that floods s2 for 100 signatures, as a share of the variance at 22,400, on 2 and 9 groups:", *(f"{wide(6, np.interp(100, LIFE, BUD), n) ** 2 / 22400**2:.4f}" for n in (2, 9)))
for f, s, root in ((1, 1 / 8, 2400), (2, 1 / 5, 11800)):
    n, s, fixed, key = groups(f, s)
    print(f"outages, f = {f}, no test: under vouches, the signer with groups as root, packed Moulin from stock and fresh:",
          *(f"{best(1 / n, [(n, s)], s, fixed, key + r, coded=1 / n, post=(6, 6), loss=outage(17))['bytes']:.0f}" for r in (0, root, 363e3, 1048e3)))
# A test that hides the share 1 - x of the shift, on a key that lives 1/r times as long as with no test (the model of ../rime/partial.py).
# Each response shows the rest, so for a posterior of width 6 the key is drawn wider by 1 / sqrt(1 - x^2 / r).
part = lambda r: min(((1 - x) * 6 / sqrt(1 - x * x / r) / sqrt(20 / 3), 1 - x, 1 / sqrt(1 - x * x / r)) for x in np.arange(0, sqrt(r), 1e-4))
print("a test on part of the shift that doubles the life: %.2f times the whole shift of a stock key, for the share %.2f of the shift of a key %.2f times as wide as the posterior" % part(1 / 2))
print("the same at 4 and 1,024 times the life: %.2f and %.2f times; control, with no longer life nothing is left to hide: %.2f" % (part(1 / 4)[0], part(2.0**-10)[0], part(1)[0]))
