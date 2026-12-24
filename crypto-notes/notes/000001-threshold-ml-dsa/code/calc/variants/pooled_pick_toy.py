"""A toy of the pooled pick (ideas/test-hidden/glaze-pooled-pick.md): one nonce, many challenges and one hidden point, for a stock ML-DSA-65 verifier.

Run: python3 pooled_pick_toy.py   (about three minutes)

Part 1 signs at 17 of 17 on a dealt key, at widths and a line of its own. Latents are uncut and have no pad, and the pick runs in plain arithmetic on the summed values, with the shifts of its masks.
No engine, proof, MAC or centred row runs, and draws are in floating point. Part 2 draws the honest scores alone, beside fixed scores and extreme shifts of cheaters.
It forms no response: a release stands for the honest latent along a challenge, the part of a response that the weight moves. Its unit is R/1,000 or R/600 for R/2^15, its honest variance is that of
many signers, and its two keys differ by 30% where the challenges of part 1 differ by 2%, so that effects show in millions of nonces. "No term in gamma" is a fixed polynomial in the score.
"""
import sys
from math import exp, sqrt

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from numpy.polynomial.hermite_e import hermegauss, hermeval
from scipy.optimize import linprog
from scipy.special import ndtr

import _fips204 as ML

rng, ok = np.random.default_rng(11), []
He = lambda n, x, v: v ** (n / 2) * hermeval(x / np.sqrt(v), [0] * n + [1])
poly = lambda a, x, v: sum(a[n] * He(n, x, v) for n in range(len(a)))


def say(name, holds):
    ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)


def envelope(v, degree, top, margin, spread):
    """Coefficients a_n with sum a_n He_n(x; v') >= exp(x - v'/2) + margin up to top, for v' within spread of v."""
    x, grid = np.linspace(-1.3 * top, top, 600), [v * (1 + s * spread) for s in (-1, -.5, 0, .5, 1)]
    rows = np.vstack([-np.array([He(n, x, g) for n in range(degree + 1)]).T for g in grid])
    need = np.concatenate([-(1.002 * np.exp(x - g / 2) + margin) for g in grid])
    aim = np.array([(n == 0) + 3e-4 * (He(n, np.array(top), v) + He(n, np.array(-top), v)) for n in range(degree + 1)])
    return linprog(aim, A_ub=rows, b_ub=need, bounds=[(None, None)] * (degree + 1)).x


def pick(weight, length, unit, cells, point_low, mask_low, start=19, guard_low=8.0, always=False, near=None):
    """Rows of weights W and of interval lengths P. Gives k (-1 low, -2 high, -3 guarded, and -4 for high with a failed guard if the guard always runs) and whether the offset lies under W.
    point_low and mask_low are the sums of the parties' low inputs, in units: below 17 for the point, below 17/16 for each mask. start is S_0 in units.
    guard_low is the cheaters' part of the guard's low input, in its cells of R/32. near keeps only the points in the first cells of the line, to count more of them at the first challenge."""
    n, count = weight.shape
    ends = start + np.concatenate([np.zeros((n, 1)), np.cumsum(length, 1)], 1) / unit
    point = rng.integers(0, near or cells, n) + point_low
    quotient = np.floor(point[:, None] - ends + rng.integers(0, 16, ends.shape) / 16 + mask_low)  # one fresh mask for each boundary, read only on the path
    row, low, high = np.arange(n), np.full(n, -1), np.full(n, count)
    while (high - low > 1).any():
        mid = (low + high) // 2; live = high - low > 1; up = quotient[row, np.maximum(mid, 0)] >= 0
        low, high = np.where(live & up, mid, low), np.where(live & ~up, mid, high)
    wrapped = quotient[:, count] % (2 * cells) < cells                      # the first test reads a circle of 2R, and the guard one of 4R
    fails = np.floor((point - ends[:, count] - 0.75 * cells) / (cells / 32) + guard_low + rng.random(n)) % 128 < 64
    k = np.where(wrapped, np.where(always & fails, -4, -2), np.where(fails, -3, low))
    offset = unit * (quotient[row, np.maximum(k, 0)] + rng.random(n))
    return k, (k >= 0) & (offset < weight[row, np.maximum(k, 0)])


# ---- Part 1
T, S1, S2, CELL, OM2, K, HASHED, FLIPS, R, CELLS = 17, 115000, 20000, 4092, 0.066, 32, 128, 10, 144.0, 2 ** 13
tw = np.exp(1j * np.pi * np.arange(256) / 256)
F, G = (lambda a: np.fft.fft(a * tw)), (lambda a: (np.fft.ifft(a) / tw).real)
SIG = np.sqrt(np.repeat([S1 ** 2 / T, S2 ** 2 / T - CELL ** 2 / 12], [5, 6]))[:, None]
image = lambda v: ML.intt(ML.mat(ahat, ML.ntt(v)))
times = lambda c, v: np.rint(G(F(c) * F(v))).astype(np.int64)
x = np.rint(rng.standard_normal((T, 11, 256)) * np.repeat([7.2, 1.475], [5, 6])[:, None]).astype(np.int64)
seed = rng.bytes(32); ahat = ML.expand_a(seed); s = x.sum(0)
t1, t0 = ML.power2round((image(s[:5]) + s[5:]) % ML.Q); pk = ML.pk_encode(seed, t1)
xh = F(x) / SIG; need = (abs(xh) ** 2).sum(1) / (1 - OM2); CAP = 2.8e-4  # the public mean of Gamma
assert need.mean(1).max() < CAP
gam = need + (CAP - need.mean(1))[:, None]; kappa = np.sqrt(gam); un = xh / kappa[:, None]; nn = (abs(un) ** 2).sum(1); beta = (1 - np.sqrt(1 - nn)) / nn
V, UNIT = 49 * T * CAP, R / CELLS
A4 = envelope(V, 4, V + 9.3 * sqrt(V), 3.1 * UNIT, 0.12)
moves = np.zeros((64, 5, 256), np.int64); moves[np.arange(64), 0, np.arange(64)] = 1; shifts = image(moves).reshape(64, 1536); t0h = F(t0)


def challenges(mu, a):
    """The best of 1,024 offsets, flips of the places nearest an edge, and the K challenges that need the fewest hints."""
    a = (a[None, None] + shifts[:32, None] + shifts[None, 32:]).reshape(1024, 1536) % ML.Q
    lowpart = ML.centre(a, 2 * ML.G2); best = (np.maximum(62000 - (ML.G2 - abs(lowpart)), 0.) ** 2).sum(1).argmin()
    a, lowpart = a[best], lowpart[best]; w1 = ML.high_bits(a); near = np.argsort(-abs(lowpart))[:FLIPS]
    bits = (np.arange(HASHED)[:, None] * 7 >> np.arange(FLIPS)) & 1
    many = np.repeat(w1[None], HASHED, 0); many[:, near] = (many[:, near] + bits * np.sign(lowpart[near])) % 16
    rest = np.repeat(lowpart[None], HASHED, 0); rest[:, near] -= bits * np.sign(lowpart[near]) * 2 * ML.G2
    ct = [ML.challenge(mu, m) for m in many]; c = np.array([ML.sample_in_ball(h) for h in ct])
    y = rest + G(F(c)[:, None] * t0h).reshape(HASHED, 1536)
    order = np.argsort((ndtr((y - ML.G2) / S2) + ndtr((-y - ML.G2) / S2)).sum(1))[:K]
    return moves[best // 32] + moves[32 + best % 32], many[order], [ct[i] for i in order], c[order]


def combine(w1, ct, c, z):
    r = (image(z % ML.Q) - times(c, t1) * 2 ** 13).reshape(-1) % ML.Q; hb = ML.high_bits(r); h = hb != w1
    r0 = ML.centre(r, 2 * ML.G2); r0 = np.where(r - r0 == ML.Q - 1, r0 - 1, r0)
    fits = (np.where(h, (hb + np.where(r0 > 0, 1, -1)) % 16, hb) == w1).all()
    return ML.sig_encode(ct, z, h.reshape(6, 256)) if fits and h.sum() <= 55 and abs(z).max() < ML.G1 - ML.BETA else None


def verify(msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except InvalidSignature:
        return False


log, spread, count = dict(nonces=0, found=0, passed=0, over=0, wrong=0), [], 100
good = bad = 0
for m in range(count):
    msg = b"m %d" % m; mu = ML.message_rep(pk, msg)
    while True:
        g, w = F(rng.standard_normal((T, 256))), F(rng.standard_normal((T, 11, 256)))
        y = np.rint(SIG * G(un * g[:, None] + w - (beta * (un.conj() * w).sum(1))[:, None] * un)).astype(np.int64); latent = G(kappa * g).sum(0)
        cells = ((image(y[:, :5]) + y[:, 5:]) % ML.Q // CELL).sum(0).reshape(-1)
        offset, w1, ct, c = challenges(mu, (cells * CELL + T * CELL // 2) % ML.Q)
        xi, v = -c @ latent, (abs(F(c)) ** 2 * gam.sum(0)).mean(1); weight, length = np.exp(xi - v / 2), poly(A4, xi, v)
        k, b = pick(weight[None], length[None], UNIT, CELLS, rng.random(T).sum(), rng.random((K + 1, T)).sum(1) / 16); k = k[0]
        log["nonces"] += 1; log["found"] += k >= 0; spread += list(v / V); log["over"] += (length < weight + 3.1 * UNIT).any() or length.sum() > R - 19 * UNIT or k == -3
        if b[0]:
            log["passed"] += 1; z = offset + y[:, :5].sum(0); sig = combine(w1[k], ct[k], c[k], z + times(c[k], s[:5]))
            log["wrong"] += bool(combine(w1[k], ct[k], c[k], z + times(c[k], s[:5]) - y[0, :5]))
            if sig:
                good += verify(msg, sig); bad += verify(msg + b"x", sig); break
due = K / R
print("17 of 17: v = %.3f (%.2f to %.2f of it over challenges), K = %d, R = %.0f, degree 4, mean of the envelope %.3f" % (V, min(spread), max(spread), K, R, A4[0]))
print("  %.2f nonces for a pass (R/K = %.2f), %.2f of the passes fit the format, %.2f nonces and %.2f searches for a signature; the envelope covers one weight up to %.0f"
      % (log["nonces"] / log["passed"], R / K, count / log["passed"], log["nonces"] / count, log["found"] / count, exp(9.3 * sqrt(V) + V / 2)))
say("the stock verifier accepts %d of %d, and %d on another message" % (good, count, bad), good == count and bad == 0)
say("the rate of passes is within three standard errors of K/R", abs(log["passed"] / log["nonces"] - due) < 3 * sqrt(due * (1 - due) / log["nonces"]))
say("no weight passes its interval and no sum passes R; control, one nonce piece left out signs %d times" % log["wrong"], log["over"] == 0 and log["wrong"] == 0)

# ---- Part 2
K2, VH, VC, UNIT2, N2 = 8, 0.15, 0.10, 0.05, 1500000
frame = rng.standard_normal((K2, 40)); frame /= np.linalg.norm(frame, axis=1)[:, None]  # overlaps near 0.16
others = sqrt(VC) * rng.standard_normal(K2); lean = 0.3 * (-1) ** np.arange(K2)
lows = (np.arange(K2 + 1) % 3 == 0) * 0.999  # sixteen cheaters give all or nothing to a mask


def run(sign, degree, form, lean=lean, cells=1000, begin=15.999, n=N2, **how):
    """Counts of (k, outcome), and the released latent along the picked challenge (mean and square), along the earlier ones, and along the first if it is picked, in standard errors."""
    vec = frame * np.sqrt(VH * (1 + sign * lean))[:, None]; gram = vec @ vec.T; v = VC + gram.diagonal()
    a = envelope(VH + VC, degree, 6.2 * sqrt(VH + VC), 3.1 * UNIT2, 0.2); table = np.zeros(2 * K2 + 4); stat = np.zeros((4, 3))
    for _ in range(n // 250000):
        p = rng.standard_normal((250000, 40)) @ vec.T; xi = others - p; weight = np.exp(xi - v / 2)
        if form == "first":
            hit = rng.random(p.shape) < weight / 12; b = hit.any(1); k = np.where(b, hit.argmax(1), -2)
        else:
            length = poly(a, xi, v if form != "no gamma" else np.full(K2, VH + VC)) + (form == "no gamma") * 0.2
            k, b = pick(weight, length, UNIT2, cells, begin + rng.random(len(p)), lows + rng.random((len(p), K2 + 1)) / 16, **how)
            b = b if form != "one stage" else k >= 0
        table += np.bincount(np.where(k < 0, 2 * K2 - 1 - k, 2 * k + b), minlength=2 * K2 + 4)
        z = (p[b] + gram[k[b]]) / np.sqrt(gram.diagonal()); own = z[np.arange(len(z)), k[b]]
        early = (z * (np.arange(K2)[None] < k[b][:, None])).sum(1)      # one sum for each release, so that its terms need not be independent
        for i, t in enumerate((own, own ** 2 - 1, early, own[k[b] == 0])):
            stat[i] += t.sum(), (t * t).sum(), len(t)
    mean = poly(a, others, VC); wc = np.exp(others - VC / 2); length = cells * UNIT2
    ideal = np.stack([mean + UNIT2 * (lows[:-1] - lows[1:]) - wc, wc], 1).reshape(-1) / length
    foot = (how.get("start", 19) - begin - lows[0] - 0.5) / cells           # low: from the start of the point to the shifted S_0, in the mean over the honest low part
    return table, stat[:, 0] / np.sqrt(stat[:, 1]), np.concatenate([ideal, [foot, 1 - ideal.sum() - foot]])


excess = lambda chi, df: (chi - df) / sqrt(2 * df)
apart = lambda a, b: excess(((a - b) ** 2 / np.maximum(a + b, 1)).sum(), (a + b > 0).sum() - 1)
pairs = lambda degree, **how: [(run(1, degree, "whole", n=1000000, **how), run(-1, degree, "whole", n=1000000, **how)) for _ in range(3)]      # three runs under each key
pooled = lambda ps: (sum(apart(a[0], b[0]) for a, b in ps) / sqrt(len(ps)), apart(sum(a[0] for a, _ in ps), sum(b[0] for _, b in ps)))     # over the runs, and on the summed counts
print("scores alone: 8 challenges, honest variance 0.15 (1 +- 0.3) by challenge, mirrored on a second key; the point starts at 16 units; standard errors")
for degree in (2, 4):
    ps = pairs(degree); ideal = ps[0][0][2]; a, b = (sum(p[i][0] for p in ps) for i in (0, 1)); sa, sb = (sum(p[i][1] for p in ps) / sqrt(3) for i in (0, 1))
    fit = max(excess(((t[:-2] - 3e6 * ideal) ** 2 / (3e6 * ideal)).sum(), 2 * K2 + 1) for t in (a, b)) + 99 * (a[-2:].sum() + b[-2:].sum())
    print("  degree %d, three runs: released mean %+.1f %+.1f, square %+.1f %+.1f, earlier challenges %+.1f %+.1f; two keys apart %+.1f over the runs, %+.1f on the sums; against the key-free masses %+.1f"
          % (degree, sa[0], sb[0], sa[1], sb[1], sa[2], sb[2], *pooled(ps), fit))
    say("degree %d: a release is centred, and the outcomes follow the key-free masses under both keys" % degree, max(abs(sa).max(), abs(sb).max(), *pooled(ps), fit) < 4)
_, s1, _ = run(1, 2, "one stage", n=500000)
say("control, no second stage: released mean %+.0f, square %+.0f" % (s1[0], s1[1]), max(abs(s1[:2])) > 10)
(a, sa, _), (b, *_) = run(1, 2, "no gamma", n=250000), run(-1, 2, "no gamma", n=250000)
say("control, no term in gamma: releases stay centred (%+.1f), and the opened k sets two keys %+.0f apart" % (sa[0], apart(a, b)), abs(sa[0]) < 4 and apart(a, b) > 10)
_, s2, _ = run(1, 2, "first", n=500000)
say("control, the first pass under independent coins: earlier challenges %+.0f" % s2[2], abs(s2[2]) > 10)
short = lambda start: sum((t[1] - N2 * i[1]) / sqrt(2 * N2 * i[1]) for t, _, i in (run(1, 4, "whole", cells=600, start=start) for _ in range(2)))
x19, x17 = short(19), short(17)
say("passes at the first challenge against the key-free mass: %+.1f at S_0 = 19 units; control at 17, %+.1f" % (x19, x17), abs(x19) < 4 and x17 < -6)
even = dict(lean=0.3 * np.ones(K2), cells=600, guard_low=3.0)              # two keys whose honest variances differ in all challenges
ps = pairs(4, **even); guarded = sum(x[0][-2] for p in ps for x in p); (c, *_), (d, *_) = (run(s, 4, "whole", n=250000, always=True, **even) for s in (1, -1))
say("the guard after not above, three runs: %d guarded, two keys apart %+.1f over the runs, %+.1f on the sums; control, the guard on every nonce, %+.0f" % (guarded, *pooled(ps), apart(c, d)), guarded == 0 and max(pooled(ps)) < 4 and apart(c, d) > 10)
_, s4, _ = run(1, 4, "one stage", n=500000)
say("control, no second stage at degree 4: released mean %+.0f, square %+.0f" % (s4[0], s4[1]), max(abs(s4[:2])) > 5)
node, mass = hermegauss(20); v0 = 0.144      # the row 65, 17 of 17, with all signers honest
off = lambda w: [(mass * w * t).sum() / (mass * w).sum() for t in (sqrt(v0) - node, (sqrt(v0) - node) ** 2 - 1)]
row, true = off(poly([1.035, 1.021, 0.564, 0.174, 0.107], node * sqrt(v0), v0)), off(np.exp(node * sqrt(v0)))
say("  the same by quadrature on the envelope of the row 65, 17 of 17: mean %.3f deviations, square %.3f, which is five standard errors after 2^%.0f releases; under the true weight %.3f and %.3f"
    % (*row, np.log2(50 / row[1] ** 2), *np.abs(true)), min(row) > 0.003 and max(np.abs(true)) < 1e-9)
(a, sa, _), (b, *_) = run(1, 4, "no gamma", n=250000), run(-1, 4, "no gamma", n=250000)
opened = lambda t: np.concatenate([t[:2 * K2].reshape(K2, 2).sum(1), t[2 * K2:]])      # k alone, with no verdict of the exact test
say("control, no term in gamma at degree 4: releases stay centred (%+.1f), and k alone sets two keys %+.0f apart" % (sa[0], apart(opened(a), opened(b))), abs(sa[0]) < 4 and apart(opened(a), opened(b)) > 10)
head = lambda t: np.array([t[0], t[1], t[2 * K2], t.sum() - t[0] - t[1] - t[2 * K2]])      # fail and pass at the first challenge, low, and all else
for start in (19, 17):
    (a, sa, _), (b, sb, _) = (run(s, 4, "whole", n=3000000, cells=600, start=start, near=150) for s in (1, -1))
    say("S_0 = %d units: outcomes at the first challenge set two keys %+.1f apart, and its releases have the means %+.1f and %+.1f" % (start, apart(head(a), head(b)), sa[3], sb[3]),
        apart(head(a), head(b)) < 4 and (max(abs(sa[3]), abs(sb[3])) < 4 if start == 19 else max(sa[3], sb[3]) < -5))
tilt = lambda lost, vh, w: lost * sqrt(vh) / (w - lost)      # under the weight W less a constant, the mean of a release in deviations
due = [-tilt(UNIT2 / 2, VH * (1 + s * lean[0]), exp(others[0] - VC / 2)) * sqrt(t[1]) for s, t in ((1, a), (-1, b))]
say("half a unit of lost weight gives %+.1f and %+.1f; at the unit R/2^15, R = 91, v = 0.144 and one honest signer of 17 it gives one standard error after 2^%.0f such releases"
    % (*due, -2 * np.log2(tilt(91 / 2 ** 16, 0.144 / 17, 1))), max(abs(sa[3] - due[0]), abs(sb[3] - due[1])) < 3)
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
