"""Numbers for proofs/lower-bounds/reject-capped.md: local tests under a cap, for proofs that keep the level.

Run:  python3 reject_capped.py              prints the tables and checks
      python3 reject_capped.py --controls   shortens the attained shift by a fifth, bends the lemma's weight the other
                                            way and drops the discount; the checks on them must then fail
T of T sign, w open, Gaussian pieces and key parts in two blocks (five polynomials on s1, six on s2). Q counts responses.
Each count is the theorem at the best cut-off K and direction, against the key, the split of hints and the order that a
proof would choose on a grid. The proof covers all key parts but a mass delta = beta_0 = 2^-20 / Q. The cut is a test at order
infinity on shifts of one length. The last parts price it on screened keys, on nearly all keys and under an exact split.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize
from scipy.special import gammainccinv, gammaln, log_ndtr, ndtr, ndtri

CONTROLS = "--controls" in sys.argv
np.seterr(over="ignore")
TAU, N, Q_MOD, G2, LEVEL = 49, 256, 8380417, 261888, 204
D, H = np.array([1280.0, 1536.0]), np.array([1280.0, 1536.0]) / (2 * TAU)
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63)]
PAIRS = np.array([[r1 ** (1 - u / 12) * s1 ** (u / 12), r2 ** (1 - u / 12) * s2 ** (u / 12)]
                  for (r2, r1), (s2, s1) in zip(HARD, HARD[1:]) for u in range(13)])
lt = lambda x: log_ndtr(-x)
hazard = lambda x: np.exp(-x * x / 2 - 0.5 * math.log(2 * math.pi) - lt(x))
discount = lambda s: np.exp((gammaln(H) - gammaln(H - s)) / s) / H
KS = np.arange(0.05, 9.6, 0.02)
seen = []


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name)


def least_mass(kind, q, level=LEVEL):
    """ln of the least real mass of a set of simulated mass Phibar(k), for k in KS; and eta, beta0 of the counter."""
    g = np.exp(lt(KS))
    if kind[0] == "H":
        e = math.sqrt(kind[1] / q)
        return 2 * np.log(np.maximum(np.sqrt(g) * (1 - e) - e, 1e-300)), 0.0, 0.0, 1 / (1 - e) ** 2
    bits, a = kind[1], kind[2]
    b0 = 2.0**-20 / q
    if a == math.inf:
        m, need = -np.expm1(np.log1p(-g) + bits * math.log(2) / q), bits * math.log(2)
    else:
        lam = math.log(2.0 ** min(a * bits - level, 900) + b0) + max(a * bits - level - 900, 0) * math.log(2)
        lo, hi = np.zeros_like(g), np.ones_like(g)
        for _ in range(60):
            mid = (lo + hi) / 2
            over = g * mid**a + np.expm1(a * np.log1p(-g * mid) + (1 - a) * np.log1p(-g)) > math.expm1(lam / q)
            lo, hi = np.where(over, mid, lo), np.where(over, hi, mid)
        m, need = g * lo, (lam - math.log(b0)) / (a - 1)
    r = math.sqrt(2 * need / q)
    return np.log(np.maximum(m - 2 * b0, 1e-300)), r / (1 - r), 2 * b0, 1.0


def party(energy, wide, used, q, table):
    """-ln of what one party keeps, for arrays of keys. energy: squared hard shifts by block; wide: beta of the key;
    used: beta of the Gaussian summand that the bound reads (inf in wide: any rest of the key)."""
    lm, eta, _, more = table
    e = energy * (1 + used)
    d = np.sqrt(more * D * (1 + used) * (1 - 1 / (1 + wide)) / q)
    s = np.sqrt(1 + np.maximum(np.max((1 + used) * (1 - 1 / (1 + wide)), axis=1, keepdims=True), 64) / q)
    scale = np.sqrt(e / (1 + TAU * e / D))
    net = np.maximum(scale * np.sqrt(discount(0.15)) - d, 0)
    size = np.sqrt((net**2).sum(axis=1, keepdims=True))
    u = net / np.maximum(size, 1e-300)
    k = KS[None, ::4]
    x = (u * scale).sum(axis=1, keepdims=True) + 0 * k
    half = np.minimum(x * hazard(k + x) / 2, 12.0)  # at least kappa_0 / 2; each block reads its weight times this
    w = u * scale / np.maximum((u * scale).sum(axis=1, keepdims=True), 1e-300)
    x = sum(u[:, [b]] * scale[:, [b]] * np.sqrt(np.exp((gammaln(H[b]) - gammaln(H[b] - sb)) / sb) / H[b])
            for b in (0, 1) for sb in [np.maximum(half * np.minimum(w[:, [b]] * 1.05, 1), 1e-6)])
    sim = s * k + (s * (u * d).sum(axis=1, keepdims=True) + s - 1) / np.sqrt(ndtr(s * k))
    gain = np.interp(sim, KS, lm, right=-700) - lt(k + x)
    return np.maximum(gain.max(axis=1) - math.log((1 + eta) / (1 - eta)), 0)


def keys(t, q, widths, scale, rest, share=(1.0, 1.0), pairs=PAIRS):
    en = TAU * D * (pairs * scale) ** 2 * t / (np.array(widths) ** 2 * np.array(share))
    if rest == "none":
        return en, 0 * en, 0 * en
    if rest == "any":
        return en, en * 0 + np.inf, 0 * en
    r = np.minimum(D / (q * en * discount(0.15)), 0.995)
    out = []
    for f1 in (0.6, 0.8, 1, 1.25, 1.6, 4, np.inf):
        for f2 in (0.6, 0.8, 1, 1.25, 1.6, 4, np.inf):
            wide = r / (1 - r) * np.array([f1, f2])
            out.append((en, wide, np.minimum(wide, 60)))
    return [np.concatenate(z) for z in zip(*out)]


def tables(kind, q, level=LEVEL, factors=(1.5, 2, 3, 5, 10, 30)):
    if kind[0] == "H":
        return [least_mass(kind, q)]
    return [least_mass(("R", kind[1], a), q, level) for a in [a * level / kind[1] for a in factors] + [math.inf]]


def bound(t, lq, kind, widths, scale=1.0, rest="gauss", level=LEVEL, pairs=PAIRS):
    q = 2.0**lq
    best = min((party(*keys(t, q, widths, scale, rest, pairs=pairs), q, tb).min(), tb[2]) for tb in tables(kind, q, level))
    return 1 / min(1, math.exp(-t * best[0]) + t * best[1])


def cut_one(x, q, bits):
    """-ln of the pass rate of the cut on a shift x whose lost mass costs bits in Q responses (array)."""
    x = np.maximum(x, 1e-9)
    lo, hi = x * 0 - 12, x * 0 + 12
    for _ in range(60):
        k = (lo + hi) / 2
        lost = np.exp(lt(k)) - np.exp(x * k + x * x / 2 + lt(k + x))
        over = -np.log1p(-np.minimum(lost, 1 - 1e-12)) * q > bits * math.log(2)
        lo, hi = np.where(over, k, lo), np.where(over, hi, k)
    return np.maximum(x * hi + x * x / 2 - np.log1p(-lost), 0) * (x > 1e-8)


def net_shift(t, q, widths, scale, partial, share=(1.0, 1.0), disc=1.0, pairs=PAIRS):
    en = TAU * D * (pairs * scale) ** 2 * t / (np.array(widths) ** 2 * np.array(share))
    return math.sqrt(np.maximum(disc * en - partial * D / q, 0).sum(axis=1).min())


def cut(t, lq, bits, widths, scale=1.0, partial=True, pairs=PAIRS):
    q = 2.0**lq
    return math.exp(t * float(cut_one(np.array(net_shift(t, q, widths, scale, partial, pairs=pairs) * (0.8 if CONTROLS else 1)), q, bits)))


def envelope(f, grid):
    lam = np.concatenate([[0], np.geomspace(1e-3, 1.5, 60)])
    return max(max((f + l1 * (grid[:, None] - 1) + l2 * (grid[None, :] - 1)).min() for l1 in lam for l2 in lam), 0)


def uneven(t, lq, bits, widths, theorem=False):
    """The lower convex envelope over unequal shares of both variances, of the cut or of the theorem."""
    q = 2.0**lq
    if not theorem:
        grid = np.geomspace(0.3, 3.2, 41)
        return math.exp(t * envelope(cut_one(np.array([[net_shift(t, q, widths, 1.0, True, (a, b)) for b in grid] for a in grid]), q, bits), grid))
    grid = np.sort(np.append(np.geomspace(0.3, 4.5, 17), 1.0))
    return math.exp(t * min(envelope(np.array([[party(*keys(t, q, widths, 1.0, "gauss", (a, b), PAIRS[0:40:3]), q, tb).min() for b in grid] for a in grid]), grid)
                            for tb in tables(("R", bits), q, factors=(8,))))


def psi_norm(k):
    dens = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
    below = quad(lambda y: math.exp(2 * log_ndtr(y)) / dens(y), -12, k, points=[0, k / 2, k - 0.3], epsrel=1e-9)[0]
    rest, upper = quad(lambda y: math.exp(2 * log_ndtr(-y) + y * y / 2) * math.sqrt(2 * math.pi), k, k + 12, epsrel=1e-9)[0], ndtr(-k)
    return math.sqrt(below + upper / dens(k) ** 2 - 2 * (dens(k) - k * upper) / dens(k) + rest)


NORMS = [(k / 20, psi_norm(k / 20)) for k in range(8, 190)]


def theorem13(t, lq):
    """Theorem 13 of reject-gap.md at the error 1/Q, with the norm of psi by quadrature."""
    x = [(k, (1 + math.sqrt((k + 1 / k) * math.sqrt(2 * math.pi) * math.exp(k * k / 2))) * 2 ** (-lq / 2) + math.sqrt(704 / 2.0**lq) * (1 + n)) for k, n in NORMS]
    return math.exp(max([0] + [t * (min(2, (k + k / (k * k + 2)) * math.sqrt(t * 0.96465) * 0.020277) + 2 * math.log(1 - v)) for k, v in x if v < 1]))


def lost(m, x, a=1):
    k = m / x - x / 2
    return np.exp(lt(k)) - np.exp(a * x * k + a * a * x * x / 2 + lt(k + a * x))


def printed(t, lq, hints):
    """The theorem of reject-gauss.md and Theorem 13 of reject-gap.md, with the closed bound on psi."""
    q, best = 2.0**lq, 0.0
    for k in np.arange(2.5 if hints else 0.4, 9.5, 0.01):
        ph = math.exp(-k * k / 2) / math.sqrt(2 * math.pi)
        x = (1 + math.sqrt((k + 1 / k) / ph)) / math.sqrt(q)
        if hints:
            x += math.sqrt(2816 / 4 / q) * (1 + math.sqrt(1 + (2 + 3 / k**2) / (k * ph)))
        if x < 1:
            best = max(best, t * ((k + k / (k * k + 2)) * math.sqrt(t * 0.96465) * 0.020277 + 2 * math.log(1 - x)))
    return math.exp(best)


REF, ROOMY = (124000, 24500), (136000, 30000)
line = lambda r2: math.exp(np.interp(math.log(r2), [math.log(a) for a, b in HARD], [math.log(b) for a, b in HARD]))
GATES = [(1.40, 7.9), (1.45, 7.43), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65)]  # the line of pairs of _rime_capped.py, level with a stock key at 0.6 bit lost
EVEN = np.array([[r1 ** (1 - u / 6) * s1 ** (u / 6), r2 ** (1 - u / 6) * s2 ** (u / 6)] for (r2, r1), (s2, s1) in zip(GATES, GATES[1:]) for u in range(7)])
level = lambda bits: 1 + 0.0315 * (bits - 0.6)
LOSSES = (0.6, 0.8, 1, 1.25, 1.5, 2, 3)
CAPS = (18, 19, 20, 21, 22, 24, 26, 30, 40, 44, 64)
show = lambda v: " ".join("%8.4g" % x for x in v)
R = {}
print("attempts for one pass at caps 2^k:".ljust(48) + show(CAPS))
for t in (9, 13, 17):
    for name, widths in (("ref", REF), ("roomy", ROOMY)):
        print("T = %d, widths %d and %d" % ((t,) + widths))
        forms = [("printed: key-free", lambda c: printed(t, c, False)), ("printed: Theorem 13, hints", lambda c: theorem13(t, c)),
                 ("key-free, Hellinger 1/Q", lambda c: bound(t, c, ("H", 1), widths, rest="none")),
                 ("split, Hellinger 1/Q, Gaussian key", lambda c: bound(t, c, ("H", 1), widths)),
                 ("split, Hellinger 1/Q, log-concave key", lambda c: bound(t, c, ("H", 1), widths, rest="any")),
                 ("split, Hellinger 133/Q, Gaussian key", lambda c: bound(t, c, ("H", 133), widths)),
                 ("split, 8 bits lost, Gaussian key", lambda c: bound(t, c, ("R", 8), widths)),
                 ("split, 2 bits lost, log-concave key", lambda c: bound(t, c, ("R", 2), widths, rest="any")),
                 ("split, 2 bits lost, Gaussian key", lambda c: bound(t, c, ("R", 2), widths)),
                 ("cut on the partial shift, 2 bits", lambda c: cut(t, c, 2, widths)),
                 ("cut on the whole shift, 2 bits", lambda c: cut(t, c, 2, widths, partial=False))]
        if name == "roomy":
            forms = forms[7:] + [("level: split, best loss", lambda c: min(bound(t, c, ("R", b), widths, level(b), pairs=EVEN) for b in LOSSES) if c in (20, 22, 24, 30, 40, 44) else math.nan),
                                 ("level: cut, best loss", lambda c: min(cut(t, c, b, widths, level(b), pairs=EVEN) for b in LOSSES))]
        for label, f in forms:
            R[t, name, label] = dict(zip(CAPS, (f(c) for c in CAPS)))
            print("  " + label.ljust(46) + show(R[t, name, label].values()), flush=True)
ROWS = json.loads((Path(__file__).resolve().parent / "_rime_capped_rows.json").read_text())["rows"]
print("level, at the widths of the rows of rime_capped_costs.py: T, cap, widths, bound, cut")
for t, c in ((9, 24), (13, 24), (17, 20), (17, 24), (9, 30), (13, 30), (17, 30)):
    sa, sb, nb, s1 = ROWS["rung 3|%d" % t][c - 18][4:]
    w = (s1, (((1536 - nb) / sa**2 + nb / sb**2) / 1536) ** -0.5)
    print("  %d, 2^%d, %d and %d: %.4g; %.4g" % (t, c, *w, min(bound(t, c, ("R", b), w, level(b), pairs=EVEN) for b in LOSSES), min(cut(t, c, b, w, level(b), pairs=EVEN) for b in LOSSES)), flush=True)
print("unequal shares, 2 bits lost: envelope of the cut; cut on equal pieces")
for t, name, widths, caps in ((9, "ref", REF, (19.75, 20, 20.5)), (13, "ref", REF, (19, 19.25, 19.5, 20)), (17, "ref", REF, (18.75, 19, 19.5, 20)), (13, "roomy", ROOMY, (19.5, 20, 20.5)), (17, "roomy", ROOMY, (19.25, 19.5, 20))):
    print("  T = %d, %s: " % (t, name) + " | ".join("2^%g: %.3g; %.3g" % (c, uneven(t, c, 2, widths), cut(t, c, 2, widths)) for c in caps), flush=True)
print("the same on the theorem: " + " | ".join("T = %d, 2^%g: %.3g; %.3g" % (t, c, uneven(t, c, 2, w, True), bound(t, c, ("R", 2), w)) for t, c, w in ((17, 19, REF), (17, 20, REF), (17, 24, REF), (17, 30, REF), (13, 20, ROOMY))), flush=True)
fine = np.array([[line(r2), r2] for r2 in np.geomspace(1, 4, 400)])
print("log-concave key, T = 17, 2^20, on 400 pairs: %.3f" % bound(17, 20, ("R", 2), REF, rest="any", pairs=fine))
print("2 bits lost at the levels 204, 100 and 64, T = 17, caps 2^20, 2^24, 2^30, 2^64: " + " | ".join(show(bound(17, c, ("R", 2), REF, level=lv) for c in (20, 24, 30, 64)) for lv in (204, 100, 64)))
print("largest fall from the level 204, over the caps 2^19 to 2^64 of the first table: %.1f%% at 100 and %.1f%% at 64" % tuple(100 * max(1 - bound(17, c, ("R", 2), REF, level=lv) / R[17, "ref", "split, 2 bits lost, Gaussian key"][c] for c in CAPS[1:]) for lv in (100, 64)))
print("the same at the level 20 + log2 Q: " + show(bound(17, c, ("R", 2), REF, level=20 + c) for c in (20, 24, 30)))
refused = lambda w: (1 - 2 * ndtr(-524091 / w)) ** -1280


def best_width(f):
    """The least over first widths of the larger of the bound and the verifier's refusals on z."""
    lo, hi = 124000, 200000
    for _ in range(9):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > refused(mid) else (lo, mid)
    return max(refused(lo), f(hi))


print("at the best first width, T = 17, 2 bits, 2^20, 2^24, 2^30, 2^64: " + show(best_width(lambda w: bound(17, c, ("R", 2), (w, 24500), pairs=PAIRS[:30])) for c in (20, 24, 30, 64))
      + " | level, second width 30,000, 2^24, T = 9, 13, 17: " + show(best_width(lambda w: min(bound(t, 24, ("R", b), (w, 30000), level(b), pairs=EVEN) for b in (1, 1.5, 2))) for t in (9, 13, 17)), flush=True)
print("eta times sqrt(Q) at 2 bits, largest over orders and caps: %.2f" % max(tb[1] * 2 ** (c / 2) for c in (20, 24, 30, 44, 64) for tb in tables(("R", 2), 2.0**c)))

# The plain cut at the Hellinger error 1/Q, and the bits that it loses at level 204.
x0 = 0.020277 * math.sqrt(17)
plain = {}
for c in (20, 24, 30):
    k = brentq(lambda k: math.log(ndtr(-k) - 2 * math.exp(x0 * k / 2 + x0 * x0 / 8 + lt(k + x0 / 2)) + math.exp(x0 * k + x0 * x0 / 2 + lt(k + x0))) + c * math.log(2), 0, 6)
    m = k * x0 + x0 * x0 / 2
    plain[c] = ((ndtr(k) / math.exp(m) + ndtr(-k - x0)) ** -17, min(2.0**c * (a * lost(m, x0) - lost(m, x0, a)) / (a * math.log(2)) + LEVEL / a for a in np.geomspace(2, 200, 300)))
print("plain cut, T = 17: " + " | ".join("2^%d: %.1f attempts, %.1f bits lost" % ((c,) + v) for c, v in plain.items()))

# Tests beside the class. Shifts come from 3,000 keys at the pair (1.41, 6.3) and 200 uniform challenges.
rng, twist = np.random.default_rng(11), np.exp(1j * np.pi * np.arange(N) / N)
spectrum = lambda a: np.abs(np.fft.fft(a * twist, axis=-1)) ** 2
ch = np.zeros((200, N))
for row in ch:
    row[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
cs, us = spectrum(ch), spectrum(rng.standard_normal((3000, 11, N)))
blocks = lambda c: [x / (N * TAU * d) for x, d in ((us[:, :5].sum(1) @ c.T, D[0]), (us[:, 5:].sum(1) @ c.T, D[1]))]
even, odd = [x / x.mean() for x in blocks(cs)], spectrum(np.arange(N) < TAU)
E0, short = TAU * D * np.array([6.3, 1.41]) ** 2 * 17 / np.array(REF) ** 2, 0.8 if CONTROLS else 1


def screened(lq, bits, x):
    """A signer keeps its key part with chance (1 - lost)^Q, of mean 2^-bits, and thins its passes to one rate."""
    f = lambda m: math.log(np.mean(np.exp(np.maximum(2.0**lq * np.log1p(-lost(m, x).mean(axis=1)), -700))) + 1e-300) + bits * math.log(2)
    return math.exp(17 * brentq(f, 1e-3, 3, xtol=1e-6))


one = lambda lq, x: math.exp(17 * float(cut_one(np.array(x), 2.0**lq, 2)))
side, net = (20, 22, 24, 30, 44, 64), lambda c: E0 - D / 2.0**c
scr = {b: [screened(c, b, short * np.sqrt(net(c)[0] * even[0] + net(c)[1] * even[1])) for c in side] for b in (2, 8)}
draws = sum(E0[b] / (TAU * D[b]) * v * rng.chisquare(2 * m, 60000) for b, m in ((0, 5), (1, 6)) for v in odd[1:129])
bad = [screened(c, 2, np.sqrt(draws)[:, None]) for c in side]
edge = lambda c: (lambda e: math.sqrt(e.sum() * gammainccinv(e.sum() ** 2 / (2 * (e * e / D).sum()), 2.0 ** (-20 - c)) * 2 * (e * e / D).sum() / e.sum() ** 2))(net(c))
root = np.sqrt(cs / TAU).ravel()[::5]
blocks_of = lambda c: min((np.array([e[b] * min((1 + be) * np.mean(np.maximum(root - math.sqrt(D[b] / (2.0**c * e[b]) * be / (1 + be)), 0) ** 2) for be in np.geomspace(1e-3, 30, 40)) for b in (0, 1)]) / np.mean(root**2)
                            for e in TAU * D * PAIRS[8:24] ** 2 * 17 / np.array(REF) ** 2), key=sum)
exact = lambda c: blocks_of(c).sum()
stretch = lambda e, ld: gammainccinv(e.sum() ** 2 / (2 * (e * e / D).sum()), 2.0**ld) * 2 * (e * e / D).sum() / e.sum() ** 2
print("T = 17, reference widths, caps 2^k:".ljust(48) + show(side))
for label, v in (("screened keys, uniform challenges, 2 bits", scr[2]), ("the same, 8 bits", scr[8]), ("screened keys, c = 1 + X + ... + X^48, 2 bits", bad), ("all keys but a mass 2^-20 / Q, norm alone, 2 bits", [one(c, edge(c)) for c in side])):
    print("  " + label.ljust(46) + show(v))
print("  cut under an exact split at each challenge, 2^19, 2^20, 2^21, 2^22, 2^24: " + show(one(c, math.sqrt(exact(c))) for c in (19, 20, 21, 22, 24)))
wide_caps = (19, 20, 22, 24, 30, 44, 64)
inside = {ld: [one(c, math.sqrt(e.sum() * stretch(e, ld or -20 - c))) for c in wide_caps for e in [blocks_of(c)]] for ld in (0, -204)}
for ld, v in inside.items():
    print("  the same for all keys but a mass %s, 2^19 to 2^64: " % ("2^-204" if ld else "2^-20 / Q") + show(v) + " | over the bound: " + show(a / R[17, "ref", "split, 2 bits lost, Gaussian key"][c] for a, c in zip(v, wide_caps)))
print("  whole shift over the exact split, 2^20 and 2^22: " + show(R[17, "ref", "cut on the whole shift, 2 bits"][c] / one(c, math.sqrt(exact(c))) for c in (20, 22)))
lam = np.outer([E0[0] / D[0]] * 5 + [E0[1] / D[1]] * 6, cs[:10].ravel()).reshape(11, 10, N).transpose(1, 0, 2).reshape(10, -1)
spread = np.sqrt(np.random.default_rng(2).chisquare(1, (2000, lam.shape[1])) @ (lam / lam.sum(axis=1, keepdims=True)).T)
print("  deviation over mean of the share of keys in the tail set, K = 3.7, 4.3, 5.3, 7, 8.8: " + show((ndtr(-k / spread).std(axis=0) / ndtr(-k / spread).mean(axis=0)).mean() for k in (3.7, 4.3, 5.3, 7, 8.8)))
print("  K'^2 / 1024 at 2^20, 2^24, 2^30, 2^64: " + show(brentq(lambda k: lt(k) - math.log(k * 2 * math.log(2) / (math.sqrt(net(c).sum()) * 2.0**c)), 0.5, 12) ** 2 / 1024 for c in (20, 24, 30, 64)))
print("  largest |c(zeta)|^2 over tau: median %.1f on uniform challenges, %.1f at 1 + X + ... + X^48" % (np.median(cs.max(axis=1)) / TAU, odd.max() / TAU), flush=True)

g = lambda t, n, l: R[t, n, l]
check("the printed key-free rows return: 37.3, 108, 401 and 60,900 at T = 17",
      all(abs(g(17, "ref", "printed: key-free")[c] / v - 1) < 0.01 for c, v in ((20, 37.3), (24, 108.4), (30, 401.1), (64, 60940))))
check("the printed row for hints returns by its closed form within 12%%: %.3g and %.4g for 82.3 and 32,880" % (printed(17, 30, True), printed(17, 64, True)),
      0.88 < printed(17, 30, True) / 82.28 <= 1 and 0.88 < printed(17, 64, True) / 32880 <= 1)
check("our key-free Hellinger row lies between the printed bound and the printed plain cut (50.7, 142, 523, 83,700)",
      all(lo <= g(17, "ref", "key-free, Hellinger 1/Q")[c] <= hi for c, lo, hi in ((20, 37.3, 50.7), (24, 108.4, 142), (30, 401, 523), (64, 60940, 83680))))
check("Theorem 13 returns 8.1, 82 and 32,880 at T = 17", all(abs(g(17, "ref", "printed: Theorem 13, hints")[c] / v - 1) < 0.01 for c, v in ((24, 8.122), (30, 82.28), (64, 32880))))
check("the plain cut returns 50.7, 142 and 523", all(abs(plain[c][0] / v - 1) < 0.01 for c, v in ((20, 50.7), (24, 142), (30, 522.8))))
check("on uniform challenges the screened cut lies above the bound", all(v >= g(17, "ref", "split, %d bits lost, Gaussian key" % b)[c] for b in (2, 8) for c, v in zip(side, scr[b])), True)
check("at c = 1 + X + ... + X^48 it lies under the bound from 2^30 on", all(v < g(17, "ref", "split, 2 bits lost, Gaussian key")[c] for c, v in zip(side, bad) if c >= 30))
gap = [g(t, n, "cut on the partial shift, 2 bits")[c] / g(t, n, "split, 2 bits lost, Gaussian key")[c] for t in (9, 13, 17) for n in ("ref", "roomy") for c in CAPS if c >= 21]
check("the cut lies above the bound, by %.2f to %.2f times from 2^21 on" % (min(gap), max(gap)), min(gap) >= 1 and max(gap) < 1.32, True)

# The lemma on a weight exp(psi) with psi convex: the density at each quantile is at most the normal one.
y = np.linspace(-36, 36, 144001)
rng, worst = np.random.default_rng(1), 0.0
for _ in range(200):
    psi = sum(rng.uniform(0, 1) * np.logaddexp(0, rng.uniform(0.3, 4) * (y - rng.normal())) for _ in range(3)) + rng.normal() * y
    f = (-psi if CONTROLS else psi) - y * y / 2
    f = np.exp(f - f.max())
    f /= f.sum() * (y[1] - y[0])
    c = (np.cumsum(f) - f / 2) * (y[1] - y[0])
    m = (c > 1e-6) & (c < 1 - 1e-6)
    worst = max(worst, (f[m] / (np.exp(-ndtri(c[m]) ** 2 / 2) / math.sqrt(2 * math.pi))).max())
check("the density at a quantile is at most the normal one: largest ratio %.3f" % worst, worst < 1.002, True)

# The real mass: on the most uneven spectrum that step 4 allows, the mean tail stays under the bound with its discount.
en, kk, u = np.array([0.003, 0.0045]), 4.5, np.array([0.63, math.sqrt(1 - 0.63**2)])
mu = np.stack([en[b] / (2 * H[b]) * rng.chisquare(2 * H[b], 400000) for b in (0, 1)], axis=1)
half = (u * np.sqrt(en)) * hazard(kk + u @ np.sqrt(en)) / 2
x0 = u @ np.sqrt(en * (1 if CONTROLS else np.exp((gammaln(H) - gammaln(H - half)) / half) / H))
ratio = np.exp(lt(kk + np.sqrt(mu) @ u)).mean() / math.exp(lt(kk + x0))
check("the mean tail over the bound is %.4f" % ratio, ratio <= 1, True)

# Bytes for one attempt.
h2 = lambda e: -e * math.log2(e) - (1 - e) * math.log2(1 - e)
eps = 55 / 1536
print("bytes per attempt, T = 9, 13, 17")
anyb = [192 * (math.log2(Q_MOD / (2 * G2 + 2000)) - h2(eps) - eps + math.log2(t) / 2) for t in (9, 13, 17)]
print("  any public opening, m = 1,000: " + show(anyb))
normal = lambda t, geo: 192 * math.log2(Q_MOD * math.sqrt(t / (2 * math.pi * math.e)) / geo)
for label, lv in (("one level, 22,000", [(1, 22000)]), ("two levels, 40,000 and 15,000 on 15%", [(0.85, 40000), (0.15, 15000)]),
                  ("three levels, 60,000, 28,000, 16,000", [(0.57, 60000), (0.315, 28000), (0.115, 16000)])):
    geo = math.exp(sum(w * math.log(s) for w, s in lv))
    print("  %s (geometric mean %d, harmonic %d): " % (label, geo, sum(w / s**2 for w, s in lv) ** -0.5)
          + show(192 * math.log2(Q_MOD * math.sqrt(t / (2 * math.pi * math.e)) / geo) for t in (9, 13, 17)))
for label, geo, harm in (("two levels, with Table 2", 34527, 30000), ("three levels, at their own harmonic width", 40539, 31476)):
    print("  kB at 2^24 on the level row, %s: " % label + show(normal(t, geo) / 1e3 * min(bound(t, 24, ("R", b), (136000, harm), level(b), pairs=EVEN) for b in (1, 1.5, 2, 3)) for t in (9, 13, 17)))
check("any public opening sends about 1,020, 1,070 and 1,110 B", all(abs(a / b - 1) < 0.01 for a, b in zip(anyb, (1020, 1070, 1110))))
bits = lambda s, n: n * math.log2(s * math.sqrt(2 * math.pi * math.e / 17))
print("  entropy of y at T = 17: %d bits; bits that fix its image within the noise: %d" % (bits(136000, 1280), 1536 * math.log2(Q_MOD) - bits(34500, 1536)))

# The widest second width of any public opening: least Fisher information of a random rounding with mu hints.
n, s0 = 96, math.sqrt(TAU * 2**26 / 12)
x = (np.arange(3 * n) + 0.5) / n * 2 * G2 - 3 * G2
inside = ndtr((G2 - x) / s0) - ndtr((-G2 - x) / s0)


def rounding(lam):
    def cost(v):
        e = np.exp(v.reshape(3, n) - v.reshape(3, n).max(axis=0))
        a = (e / e.sum(axis=0)).ravel()
        r = np.sqrt(a + 1e-14)
        dr = np.diff(np.concatenate([[0], r, [0]]))
        fish, miss = 4 * (dr**2).sum() * n, (a * (1 - inside)).sum() / n
        ga = 4 * n * (dr[:-1] - dr[1:]) / r + lam * (1 - inside) / n
        ga, a3 = ga.reshape(3, n), a.reshape(3, n)
        return fish + lam * miss, (a3 * (ga - (a3 * ga).sum(axis=0))).ravel(), fish, miss
    v = minimize(lambda v: cost(v)[:2], -((x / 60000) ** 2) / 2, jac=True, method="L-BFGS-B", options={"maxiter": 4000, "maxfun": 8000}).x
    return 1536 * cost(v)[3], 2 * G2 / math.sqrt(cost(v)[2])


pts = sorted(rounding(lam) for lam in np.geomspace(2000, 60000, 16))
wide = [float(np.interp(mu, *zip(*pts))) for mu in (44, 47, 50, 55)]
print("widest harmonic second width at 44, 47, 50 and 55 hints in the mean: " + show(wide))
check("about 51,000, 58,000, 63,000 and 70,000", all(abs(a / b - 1) < 0.05 for a, b in zip(wide, (51000, 58000, 63000, 70000))))
for w2 in (63000, 70000):
    print("bound at widths 136000 and %d, 2 bits lost, caps 2^24, 2^30, T = 9, 13, 17: " % w2 + " | ".join(show(bound(t, c, ("R", 2), (136000, w2)) for c in (24, 30)) for t in (9, 13, 17)))

# Further challenges: images saved by a factor 1 + k cost k / (M - 1) untested responses for each release.
print("one more accept bit on a released nonce, in untested responses; the budget r on the larger block; T = 17, roomy widths")
en = TAU * D * PAIRS**2 * 17 / np.array(ROOMY) ** 2
en = en[en.sum(axis=1).argmin()]
for c in (20, 22, 24):
    m, r = cut(17, c, 2, ROOMY, partial=False) ** (1 / 17), (D / (2.0**c * en)).max()
    print("  2^%d: M = %.3f, a bit costs %.2f, r = %.3f, r (M - 1) = %.3f" % (c, m, 1 / (m - 1), r, r * (m - 1)))
print("  largest M of a cut at T = 17: %.3f at 2^44, %.3f at 2^64" % tuple(g(17, "ref", "cut on the whole shift, 2 bits")[c] ** (1 / 17) for c in (44, 64)))
good = sum(a for a, c in seen if c or not CONTROLS)
total = sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
