"""Plays for the rules of proofs/glaze-pooled-pick.md. Each move runs with its rule dropped and under the rule.

Run: python3 pooled_pick_drops.py   (about two minutes)
Part 1 runs on messages at the prime of 72 bits, on the parties of pooled_engine_checks_toy.py and pick_hard_toy.py, where the engine and the batch proof are ideal. The play on the store has a load of its own.
Part 2 gives masses by quadrature over the honest scores of two challenges, at the row 87, 17 of 25 with nine honest signers. The other intervals stand at their mean, and there is no rounding.
Part 3 runs in the ring of degree 256 in floating point, on challenges that are drawn and not hashed, with the pick in plain arithmetic. Part 4 reads the two models of _pooled_pick.py."""
import hashlib
import random
from math import log, log2, sqrt

import numpy as np
from numpy.polynomial.hermite_e import hermegauss
from scipy.special import logsumexp, ndtr

import _pick_hard_nonce_plays as hard
import _pooled_engine_checks as engine
import _pooled_pick as model
import pooled_engine_checks_toy as toy
from _inputs_kit import Net, Refused
from _pooled_engine_checks import CV, CX, P, Signer, weights

good, SIZE = [], toy.SIZE


def check(text, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", text, flush=True)


# ---- Part 1
class OnGrid(random.Random):
    def gauss(r, mu, sd): return round(super().gauss(0, 1.5)) * CX if sd > CX else super().gauss(mu, sd)


class Changed(Signer):
    """The signer of the toy with four more rules that a play can drop."""

    def __init__(s, net, *a):
        super().__init__(net, *a)
        s.moved = [z["verdict"]["phi"] for z in s.k["searches"]]
        if not s.keeps("fine dither"):
            s.rnd = OnGrid(net.rng.bytes(16))

    def check(s, **m):
        engine.weights = weights if s.keeps("late weights in step 5") else lambda label, view, n: weights(label, s.id, n)
        out = super().check(**m)
        engine.weights = weights
        return out

    def fill(s):
        super().fill()
        if not (s.mine or s.keeps("no test on scores")) and any(x[0] == 0 for f in s.k["fronts"] for x in f["x"]):
            raise Refused("zero")

    def reveal(s, **m):
        out = super().reveal(**m)
        if out and not s.keeps("one kit"):      # the phi of step 13 lies in the spare, and its keys lie in the search of the same number
            s.k["searches"][m["search"]]["verdict"]["phi"] = s.moved[m["spare"]]
        return out

    def next(s, **m):
        out = super().next(**m)
        if out and out["stage"] == "checks":
            s.spares[s.nonces[m["nonce"]]["spare"]] = "spent"
        return out


toy.Signer = Changed


def left_keys(net):
    """A true check on search 0 and spare 1, and then a false nonce on search 1, where the coordinator reports the sums of the first check."""
    a = toy.going(d := toy.ready(net, 3, 24), 0, 0, "checks", spare=1)
    seen = a.sums[:4]
    for n in range(a.n + 1, 24):
        b = toy.Run(d, n, 1, spare=2 + n)
        if b.until("digit 6"):
            return b.go(toy.times(b.sums, 0, 4)) and b.go(seen + b.sums[4:]) and b.stage == "verdict" and b.shows()
    raise AssertionError("no search")


def grid_dither(net):
    """The masked score of a true nonce, less the dithers of the cheaters, is split into steps of both grids for each value of the mask."""
    r = toy.going(d := toy.ready(net, 3, 12), 0, 0, "exp")
    K, k, gap = d.row.K, d.all[SIZE].nonces[r.n]["k"], 2**16 * CV - CX
    mine, found = [net.sealed[d.id, p] for p in (1, 2)], set()
    for j in range(2**13):
        t = (r.sums[0] - d.row.C0 - ((j * P + 2**12) >> 13) - sum(x[r.n * (K + 1) + K] for x in mine) + P // 2) % P - P // 2
        low = (t + CV // 2) % CV - CV // 2
        if low % gap == 0 and abs(low // gap) < 2**15:
            found.add(((CX * (-low // gap) - t) // CV - d.row.V0) / (2 * (1 + (k - 1) % 3)) - sum(x[-5] for x in mine))
    return found == {net.sealed[d.id, 0][-5]}


def zero_test(net):
    """The cheaters name zero shares of the masks. On thirty pools the refusal is held against a zero among the summed scores."""
    seen = []
    for _ in range(30):
        d = toy.Desk(net, 3, (32, 1, 1))
        for i, m in enumerate(d.kits.total["masks"]):
            for p in d.all:
                p.k["masks"][i] = (m[0] * (p.place == 0),) + p.k["masks"][i][1:]
        taken, K = d.pool(), d.row.K
        seen.append((taken, all(sum(net.sealed[d.id, p][i] for p in range(SIZE)) for i in range(32 * (K + 1)) if i % (K + 1) < K)))
    return all(a == b for a, b in seen) and len(set(seen)) == 2


def false_gamma(net):
    """The weights of the check are known from the start. Errors on four inputs and on the opening of Gamma less G would cancel if each opening had a weight of its own."""
    d = toy.Desk(net, 3, (1, 1, 1))
    w, sums = weights("check", d.id, 5), toy.add(d.ask("input"))
    for i, e in zip((0, 1, 2, 3, -5), toy.kernel([[x[c] for x in w] for c in range(4)])):
        sums[i] = (sums[i] + e) % P
    c = d.ask("pledge", report=toy.add(d.ask("check", ts=d.ask("prove", sums=sums)[:SIZE])))
    o = d.ask("open", pledges=d.mend(c))
    return d.ask("finish", openings=o[:SIZE - 1] + [d.last]) is not None


def all_seeds(net):
    """Before Commit the coordinator names all seeds and the sum, and computes the challenges."""
    w, br = hard.ready(net, hard.SMALL)
    sid, seeds = br[0].p["sid"], {h: bytes(32) for h in w.S}
    cells, picked = next((c, p) for t in range(99) for c in [hard.uniform(w.core.n, hard.CELLS, "sum", t)] for p in [w.picks(sid, 0, b"m", c, seeds)] if p)
    w.commit(br, 0)
    w.reveal({1: br[1]}, 0, b"m", {h: hard.H("pad-commit", sid, h, 0, seeds[h]) for h in w.S}, cells)
    return bool(br[1].scores(n=0, round=2, seeds=seeds)) and all((a == b[2]).all() for a, b in zip(hard.at(br[1], 0)["c"], picked[1]))


def writer(net):
    """A writer of the store, who cannot read it, sets values of the rest and sees the reason of each refusal. The sizes are the test on thin rests of a load: a quarter of the mean for each polynomial, and half of it over all."""
    rest = np.rint(net.rng.standard_normal((5, 256)) * 40).astype(np.int64)
    true, mean, tag = abs(rest[0]), 256 * 1600, hashlib.sha256(rest.tobytes()).digest()

    def load():
        sq = (rest ** 2).sum(1)
        tests = [("digest", hashlib.sha256(rest.tobytes()).digest() == tag), ("sizes", sq.min() >= mean // 4 and sq.sum() >= 5 * (mean // 2))]
        return next((why for why, holds in (tests[::-1] if "digest first" in net.drop else tests) if not holds), "loaded")

    def fill(j, x):
        rest[j] = 0
        for i in range(12):
            rest[j, i] = int(x ** .5)
            x -= int(rest[j, i]) ** 2

    def squares():
        low, high = mean // 4, 3 * mean
        while low < high:
            fill(1, mid := (low + high) // 2)
            low, high = (mid + 1, high) if load() == "sizes" else (low, mid)
        return -low

    [fill(j, mean // 4) for j in (2, 3, 4)]
    got, last = [], squares()
    for i in range(256):
        rest[0, i] = 30
        got.append(round(max(last - (now := squares()) + 900, 0) ** .5))
        last = now
    return (np.array(got) == true).all()


print("1. Moves on messages: how many of three work with the rule dropped, and under the rule")
for make, rules, text, play, wanted in (
        (toy.make, ["one kit"], "phi and its keys in two kits: a verdict shows on a false nonce", left_keys, 3),
        (toy.make, ["fine dither"], "a dither on the grid of the scores: the masked score gives the honest part of Gamma", grid_dither, 3),
        (toy.make, ["no test on scores"], "a test on zero at the take of a pool: the refusal says whether a summed score is zero", zero_test, 3),
        (Net, ["own seed", "own commitment"], "no test of the own seed and commitment: the challenges are known before Commit", all_seeds, 3),
        (Net, ["digest first"], "sizes before the digest, on repeated loads: the sizes of all 256 values of one polynomial of the rest", writer, 3),
        (toy.make, ["late weights in step 5"], "no play: early weights in step 5, with errors on Gamma less G and on four other inputs", false_gamma, 0)):
    gone, kept = (sum(bool(play(make(seed, drop))) for seed in range(3)) for drop in (rules, ()))
    check("%s: %d, and %d" % (text, gone, kept), (gone, kept) == (wanted, 0))
signs = lambda rule: sum(r.until("answer") and r.opened() for d in [toy.ready(toy.make(1, (rule,)), 3, 16)] for r in [toy.Run(d, n, n) for n in range(16)])
check("  honest runs on equal numbers of search and spare still open their seeds with each of three changes: %d, %d and %d of 16 nonces" % (runs := tuple(map(signs, ("one kit", "fine dither", "late weights in step 5")))), min(runs) > 3)
full = sum(toy.kernel([[x[c] for x in weights("check", t, 4)] + [0] for c in range(4)]) == [0, 0, 0, 0, 1] for t in range(500))
check("  the check of step 5 reads four values in four equations, and only zero errors solve them: %d of 500 draws" % full, full == 500)

# ---- Part 2
R, K, V, TAU, T, STEP = 68, 32, .087, 60, 17, 2.**-12
A4 = 80 * 2**54 * 4 * R / (P - 1)
A = (253227 * 2**46 * 4 * R / (P - 1), 1003772 * 2**44 * 4 * R / (P - 1), 2087518 * 2**42 * 4 * R / (P - 1), 2 * A4 * 33454 / 2**15, A4)      # Table 2a
UNIT, VH, VC, XC = R / 2**15, V * 9 / T, V * 8 / T, (.2, -.1)
env = lambda x, v: sum(a * model.He(i, x, v) for i, a in enumerate(A))
g1, (g2, w2) = np.linspace(-11, 11, 44001)[:, None], hermegauss(24)
mass = np.exp(-g1 * g1 / 2) * w2 / (np.exp(-g1 * g1 / 2).sum() * w2.sum())


def under(key, f):
    """The mass of the weight f(W, P, S) and the mean of the release along its challenge, in deviations. A key has the honest variances VH (1 + 0.3 key) and VH (1 - 0.3 key), with a correlation of 0.1."""
    v1, v2 = VH * (1 + .3 * key), VH * (1 - .3 * key)
    x1, x2 = sqrt(v1) * g1, sqrt(v2) * (.1 * g1 + sqrt(.99) * g2)
    p1, p2 = env(XC[0] + x1, VC + v1), env(XC[1] + x2, VC + v2)
    w = mass * f(np.exp(XC[0] + x1 - (VC + v1) / 2), p1, lambda j: 19 * UNIT + p1 + (p2 + (j - 2) * A[0]) * (j > 1))
    return w.sum(), ((w * x1).sum() / w.sum() - v1) / sqrt(v1)


bits = lambda y: "2^%.0f" % log2(y) if y < 2**72 else "over 2^72"
def apart(f): (a, _), (b, _) = under(1, f), under(-1, f); return 32 * a / max((a - b) ** 2, 1e-300)
def lean(f): return 16 / max(under(1, f)[1] ** 2, 1e-300)


def path(W, p, S): return np.prod([S(j) / R for j in (32, 16, 8, 4, 2, 1)], 0) * (1 - 19 * UNIT / R)


print("2. Nonces that set two keys four standard errors apart, or releases that show a mean off its centre: with the rule dropped; under the rule")
for text, count, gone, kept in (
        ("a false opening moves a boundary by 1.2, and the verdict shows: nonces", apart, lambda W, p, S: np.maximum(p - 1.2, 0) / R, lambda W, p, S: p / R),
        ("a free dither of one nat: releases", lean, lambda W, p, S: np.minimum(np.e * W, p), lambda W, p, S: np.minimum(1.016 * W, p)),
        ("a second point after high: nonces", apart, lambda W, p, S: (1 - S(K) / R) * W / R, lambda W, p, S: W / R),
        ("  the same: releases", lean, lambda W, p, S: (1 - S(K) / R) * W / R, lambda W, p, S: W / R),
        ("a fresh point for each boundary, the path to k = 1: nonces", apart, path, lambda W, p, S: p / R),
        ("a known fraction, at 0.05 units: releases", lean, lambda W, p, S: np.ceil(W / UNIT - .05), lambda W, p, S: W),
        ("an exact test of 24 bits in place of 49, at a shift of 1.5 cells: releases", lean, lambda W, p, S: W + 1.5 * R * 2.**-23, lambda W, p, S: W + 1.5 * R * 2.**-48),
        ("a failure shows whether o / W is under 1.03: nonces", apart, lambda W, p, S: np.minimum(p - W, .03 * W) / R, lambda W, p, S: (p - W) / R),
        ("a short path for the part of a weight under 0.8: releases", lean, lambda W, p, S: np.minimum(W, .8), lambda W, p, S: W)):
    check("%s %s; %s" % (text, bits(count(gone)), bits(count(kept))), count(gone) < 2**48 and count(kept) > 2**72)

# ---- Part 3
rng, tw = np.random.default_rng(4), np.exp(1j * np.pi * np.arange(256) / 256)
F, G = (lambda a: np.fft.fft(a * tw)), (lambda a: (np.fft.ifft(a) / tw).real)


def drawn(n, tau=TAU):
    """Admissible challenges among n draws."""
    c = np.zeros((n, 256))
    np.put_along_axis(c, rng.random((n, 256)).argsort(1)[:, :tau], rng.choice((-1., 1.), (n, tau)), 1)
    e = abs(F(c)) ** 2
    return c[(np.sqrt(((e - tau) ** 2).mean(1)) <= 1.05 * tau) & (e.max(1) <= 6 * tau)]


print("3. Moves in the ring, at 17 signers with sixteen cheaters and flat spectra unless a line says otherwise")
C, one, N = drawn(2**16), sqrt(V / TAU / T), 400
passes = lambda scores: int((19 * UNIT + env(scores, V).sum(0) > R).sum())
cheat, own, fair = 4 * one * rng.standard_normal((256, N)), one * rng.standard_normal((256, N)), rng.integers(0, len(C), (K, N))
scores = lambda latent, rows: -np.take_along_axis(C @ latent, rows, 0)
named, kept = passes(scores(cheat + own, (C @ cheat).argsort(0)[:K])), passes(scores(cheat + own, fair))
check("the coordinator names the 32 best of %d admissible challenges: the intervals pass the line on %d of %d nonces, and on %d under the rule" % (len(C), named, N, kept), named > .9 * N and kept == 0)
check("equal indices under one shift: the intervals pass the line on %d of %d nonces, and on %d under the rule" % (same := passes(scores(4 * cheat + own, fair)), N, kept), same > .3 * N)
more = scores(cheat * (1 + 16 * 16 * 1.6 * STEP / np.linalg.norm(cheat, axis=0)) + own, fair).var() / scores(cheat + own, fair).var()
wider = lambda v, tau: (1 + 16 * 1.6 * STEP / sqrt(v / tau)) ** 2
check("noise of 1.6 steps at its mean length, laid along the latent of the cheaters: the variance of scores grows by %.2f, and by %.2f to %.2f on the parameter rows at T = 17" % (more, wider(.319, 49), wider(.086, 60)), abs(more / wider(V, TAU) - 1) < .02)


def common(t0, root):
    """The ranking by expected hints on seven rows of ML-DSA-87 with uniform low parts and no offset. Gives the mean size of the common part of the 32 picks at a root, in deviations."""
    out, g2, flips = [], 261888, (np.arange(260)[:, None] >> np.arange(9)) & 1
    for _ in range(60):
        low = rng.uniform(-g2, g2, 7 * 256)
        near, c = np.argsort(-abs(low))[:9], C[rng.choice(len(C), 260, replace=False)]      # 68% of 12K strings are admissible
        y = low + G(F(c)[:, None] * F(t0)).reshape(260, -1)
        y[:, near] -= flips * np.sign(low[near]) * 2 * g2
        out.append(abs(F(c[(ndtr((y - g2) / 24000) + ndtr((-y - g2) / 24000)).sum(1).argsort()[:K]])[:, root].mean()) / sqrt(TAU / 2))
    return float(np.mean(out))


wave = G(128. * ((np.arange(256) == 40) | (np.arange(256) == 217))) + np.zeros((7, 1))      # places k and 1 - k hold conjugate roots
true, false = common(rng.integers(-4095, 4097, (7, 256)), 40), max(common(np.rint(y * wave), 40) for y in (250, 500, 1000, 2000))
check("a false t0 on one root: the picks share %.2f deviations at this root, and %.2f under a true t0, where 32 unranked picks give %.2f" % (false, true, sqrt(np.pi / 2 / K)), false > 3 * true)


def direction(cap):
    """One honest signer on the widths of pooled_pick_toy.py, at 128 roots. Gamma is scaled to the mean cap, and the nonce keeps no negative variance. Gives the mean squared cosine between
    the leading direction of released responses and the first five parts of the rest."""
    sig = np.sqrt(np.repeat([115000**2 / T, 20000**2 / T - 4092**2 / 12], [5, 6]))[:, None]
    x = (F(rng.standard_normal((11, 256)) * np.repeat([7.2, 1.475], [5, 6])[:, None]) / sig)[:, 1:129]
    need = (abs(x) ** 2).sum(0) / (1 - .066)
    gam = need * cap
    un = x / np.sqrt(gam)
    nn, cov, normal = (abs(un) ** 2).sum(0), 0, lambda *a: (rng.standard_normal(a) + 1j * rng.standard_normal(a)) * sqrt(128)
    for _ in range(20):
        g, w, c = normal(2000, 128), normal(2000, 11, 128), F(C[rng.integers(0, len(C), 2000)])[:, 1:129]
        y = un * g[:, None] + w - ((1 - np.sqrt(np.maximum(1 - nn, 0))) / nn * (un.conj() * w).sum(1))[:, None] * un
        weight = np.exp(-(c.conj() * np.sqrt(gam) * g).real.sum(1) / 128 - (abs(c) ** 2 * gam).mean(1) / 2)
        z = (y + c[:, None] * x)[rng.random(2000) < weight / 2, :5]
        cov = cov + np.einsum("nir,njr->rij", z, z.conj())
    top = np.linalg.eigh(cov)[1][:, :, -1]
    return float((abs((top.conj() * x[:5].T).sum(1)) ** 2 / (abs(x[:5]) ** 2).sum(0)).mean())


check("a rest that needs 1.4 times the cap: about 20,000 responses give its direction at each root with a squared cosine of %.2f, and %.2f within the cap" % (past := direction(.7), within := direction(1)), past > .8 and within < .3)

psi = pow(3, (P - 1) // 512, P)
roots = [pow(psi, 2 * i + 1, P) for i in range(256)]
ring = lambda a, b: [sum(a[j] * b[(i - j) % 256] * (1 if j <= i else -1) for j in range(256)) % P for i in range(256)]
size = lambda a: [log2(max(1, min(y % P, -y % P))) for y in a]
spectrum = lambda: (lambda y: np.roll(np.concatenate([y, y[::-1]]), 1) / y.mean() * one**2)(rng.gamma(11, 1, 128))
kappa, g = [int(y) for y in np.rint(G(np.sqrt(spectrum())) * 2**28)], [int(y) for y in np.rint(rng.standard_normal(256) * 2**14)]
at = {i: sum(y * pow(roots[i], j, P) for j, y in enumerate(kappa)) % P for i in (7, 248)}
flip = [(y - 2 * pow(256, -1, P) * sum(a * pow(roots[i], -j, P) for i, a in at.items())) % P for j, y in enumerate(kappa)]
mirror = lambda a: all((a[j] + a[256 - j]) % P == 0 for j in range(1, 256))
check("a root with its sign flipped in one pair of slots modulo P has the same square and is its own conjugate; entries of kappa g have a median size of 2^%.0f, and 2^%.0f for the short root" %
      tuple(np.median(size(ring(k, g))) for k in (flip, kappa)), ring(flip, flip) == ring(kappa, kappa) and mirror(flip) and mirror(kappa) and min(size(ring(flip, g))) > 55 > max(size(ring(kappa, g))))


def rounded(grid, h):
    """log2 of the error of a weight, as a root mean square over challenges, and the growth in bits of the loss of Lemma 8 if each pass of 2^68 nonces bears it."""
    gap = sum(F(np.rint(G(np.sqrt(y)) * 2**grid) / 2**grid).real ** 2 - y for y in (spectrum() for _ in range(h)))
    e = sqrt(((abs(F(C[:2000])) ** 2 * gap).mean(1) ** 2).mean()) / 2
    loss = lambda e: min(.51 * a * (2**-10.2 + 2**-10.3 + e * sqrt(2**68 * K / R)) ** 2 + 192 * log(2) / a for a in 2 ** np.linspace(1, 13, 200)) / log(2)
    return log2(e), loss(e) - loss(0)


(e1, b1), (e9, b9), (f1, c1), (f9, c9) = (rounded(grid, h) for grid in (28, 36) for h in (1, 9))
check("the rounded root in latent and nonce, at one and nine honest signers: on the grid 2^-28 weights err by 2^%.1f and 2^%.1f, and the loss grows by over %d bits; control, on 2^-36 by 2^%.1f and 2^%.1f, and %.1f and %.1f bits"
      % (e1, e9, 192, f1, f9, c1, c9), min(b1, b9) > 192 and .5 < c1 < c9 < 8)


# ---- Part 4
def lack(v, K, a, R, mu=model.MU, room=model.ROOM, n=600):
    """log2 of twice the mean excess of the sum of the intervals over R, in the first model, for a common part of mu sixteenths."""
    s, rho, g0, G = sqrt(v), np.linspace(.8, 2.1, 14), np.arange(-2., 13), 1.7 * R
    lr, lg, w, x = 99 * np.log(rho) - 100 * rho, -g0 * g0 / 2, v * (1 + model.DELTA), np.linspace(-16 * s, 16 * s, 1025)
    p = np.array([sum(a[i] * model.He(i, x, y) for i in range(5)) for y in w])
    j = np.minimum(p / (G / n), n - 1.001)
    lo = np.floor(j).astype(int)
    f, tot, over = j - lo, np.zeros(n), 0
    for r, l in zip(rho, lr - logsumexp(lr)):
        for g, m in zip(g0, lg - logsumexp(lg)):
            u2 = (x[None] - mu / 16 * s * g) ** 2 / (room * w[:, None] * r * 256)
            lw = np.where(u2 < 1, 126.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
            q = np.exp(lw - logsumexp(lw, axis=1)[:, None] + model.LMASS[:, None])
            pm, o = model.power(np.bincount(lo.ravel(), (q * (1 - f)).ravel(), n) + np.bincount(lo.ravel() + 1, (q * f).ravel(), n), q[p > G - G / n].sum(), K, n)
            tot, over = tot + np.exp(l + m) * pm, over + np.exp(l + m) * o
    return log2(2 * ((tot * np.maximum(np.arange(n) * G / n - R, 0)).sum() + over * 2 * G) / R)


print("4. The model of the line on the parameter rows: log2 of the lack on high at the listed length; with a common part of 0.24; with the noise of part 3")
ROWS = (("65, 7 of 10", .051, 16, 32, (1.022, 1.017, .517, .168, .069)), ("65, 13 of 19", .190, 64, 182, (1.054, 1.024, .609, .174, .130)), ("65, 17 of 17", .144, 32, 91, (1.035, 1.021, .564, .174, .107)),
        ("65, 17 of 25", .319, 128, 560, (1.166, 1.054, .835, .198, .215)), ("87, two blocks", .166, 64, 164, (1.047, 1.023, .582, .176, .117)), ("87, fours", .104, 32, 73, (1.029, 1.018, .538, .171, .090)),
        ("87, triples", .118, 32, 79, (1.031, 1.019, .546, .171, .096)), ("87, 17 of 25", .086, 32, 67, (1.027, 1.018, .529, .170, .083)))
for name, v, k, r, a in ROWS:
    tau = 49 if name[:2] == "65" else 60
    base, lent, noisy = lack(v, k, a, r), lack(v, k, a, r, mu=16 * .24), lack(v, k, a, r, room=model.ROOM * wider(v, tau))
    check("%s: %.0f; %.0f; %s" % (name, base, lent, "%.0f" % noisy if name not in ("65, 7 of 10", "65, 13 of 19") else "T is under 17"), base < -74 < lent)
last = [model.peak(.086, 32, a, 1.7 * 67, share=y) for y in (3, 4.5, 8)]
check("87, 17 of 25, second model: the least length at 3, 4.5 and 8 times the mean share of t0 at the peak is %.1f, %.1f and %.1f, against the listed 68" % tuple(last), last[0] <= 68 < last[2])
print("%d of %d checks hold" % (sum(good), len(good)))
raise SystemExit(0 if all(good) else 1)
