#!/usr/bin/env python3
"""A toy of the second nonce on a grid (proofs/glaze-grid-nonce.md), at full size, for a stock ML-DSA-87 verifier.
Run: python3 glaze_grid_toy.py   (from code/calc/variants; needs numpy, scipy, numba and cryptography; a few minutes)

Seventeen signers hold rests of variance 2.4 at the widths (0.7, 0.5), and the key is their sum. The latent is widened. The toy has floating
point, an ideal exponential and uncut latents, and no pads, proofs, cheaters or centred steering. Part 1 takes a coarse grid, where faults show,
with three widths. Part 2 signs. Part 3 compares doubles with words of 64 bits. Each claim has a control that must fail, but for the mean and the caps of the weights, and for the offset of the opened sum, which follows from the indices alone.
"""
import os
from math import sqrt

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np

from _few import rime

_steer, ML = rime("_steer"), rime("_mldsa")
Q, Z, ps = ML.Q, ML.ZETAS, ML.SETS[87]
_steer.FILTER.update({87: 1507})
rng, T, OM, WIDE, ok = np.random.default_rng(11), 17, 0.047, 0.0005, []
TURN = np.exp(1j * np.pi * np.arange(256) / 256)
F = lambda a: np.fft.fft(a * TURN)
G = lambda a: (np.fft.ifft(a) / TURN).real
theta = lambda s: 2 * sum(np.exp(-2 * np.pi ** 2 * k * k * s) for k in (1, 2, 3))


def say(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def tree(mu, lam, base, n_cells, out, idx, form):
    """Centre and variance at the roots, in an order where k and k + n/2 are z and -z. It gives the residual at the roots."""
    n = mu.shape[-1]
    if n == 1:
        c, v, d, a = mu[:, 0].real, lam[:, 0], (Q - 1) // n_cells, np.arange(len(mu))
        u = (base[:, idx[0]] + c) % Q
        i = np.rint(u / d).astype(np.int64)[:, None] + np.arange(-9, 10)
        pos = i % n_cells * d + i // n_cells * Q
        most = 1 + theta(v / d ** 2)
        w = np.cumsum(np.exp(-(pos - u[:, None]) ** 2 / (2 * v[:, None])) * (d / np.sqrt(2 * np.pi * v) / most)[:, None], 1)
        coin = rng.random(len(c))
        miss = coin >= w[:, -1]
        k = (w <= np.where(miss, rng.random(len(c)) * w[:, -1], coin)[:, None]).sum(1)
        r = pos[a, k] - u
        out["cell"][:, idx[0]], out["y"][:, idx[0]] = i[a, k] % n_cells, np.rint(r + c)
        out["miss"] |= miss
        out["weight"] += np.log(w[:, -1] * most)
        out["cap"] += np.log(most)
        out["cos"] += np.cos(2 * np.pi * r / d)
        out["due"] += np.exp(-2 * np.pi ** 2 * v / d ** 2)
        return r[:, None].astype(complex)
    h = n // 2
    z, m = np.exp(1j * np.pi * (1 - 2 * np.arange(h)) / n), (lam[:, :h] + lam[:, h:]) / 2
    r0 = tree((mu[:, :h] + mu[:, h:]) / 2, m, base, n_cells, out, idx[0::2], form)
    shift = (lam[:, :h] - lam[:, h:]) / (2 * z * m) * r0 * (form != "flat")
    r1 = tree((mu[:, :h] - mu[:, h:]) / (2 * z) + shift, lam[:, :h] * lam[:, h:] / m if form != "flat" else m, base, n_cells, out, idx[1::2], form) + shift
    return np.concatenate([r0 + z * r1, r0 - z * r1], 1)


def first(u, g, sig):
    w, u1 = F(rng.normal(size=(len(g), 7, 256))), u[:, :7]
    s = (abs(u1) ** 2).sum(1)
    e = w - ((1 - np.sqrt(1 - s)) / s * (u1.conj() * w).sum(1))[:, None] * u1
    return np.rint(sig[:7] * G(u1 * F(g[:, :256])[:, None] * sqrt(1 + WIDE) + e)).astype(np.int64)


def draw(u, g, sig, cells, form="tree", y=None):
    """One try for each line: u = sqrt(1 + t) x / (sigma kappa) at the roots, g the latents."""
    y, gh, u1 = first(u, g, sig) if y is None else y, F(g[:, :256]) * sqrt(1 + WIDE), u[:, :7]
    s, acc = (abs(u1) ** 2).sum(1), (u1.conj() * (F(y / sig[:7]) - u1 * gh[:, None])).sum(1)
    ay = np.array([ML.mat_vec(ahat, a.ravel(), Z) for a in y]).reshape(len(g), 8, 256) % Q
    o = {k: np.zeros(len(g)) for k in ("weight", "cap", "cos", "due")}
    o["miss"], second, cell = np.zeros(len(g), bool), np.zeros((len(g), 8, 256), np.int64), np.zeros((len(g), 8, 256), np.int64)
    for j in range(8):
        uj, dev = u[:, 7 + j], sig[7 + j, 0]
        more = s + abs(uj) ** 2
        o["cell"], o["y"] = cell[:, j], second[:, j]
        r = tree((uj * gh - uj * acc / (1 - s)) * dev, (1 - more) / (1 - s) * dev * dev, ay[:, j], cells[j], o, np.arange(256), form)
        acc, s = acc + uj.conj() * (r / dev - uj * acc / (1 - s)), more
    return y, second, cell, ay, o


x = np.rint(rng.normal(size=(T, 15, 256)) * sqrt(2.4) * np.repeat([.7, .5], [7, 8])[:, None] * 64) / 64
x[0] += np.rint(x.sum(0)) - x.sum(0)
key, xh, seed = np.rint(x.sum(0)).astype(np.int64), F(x), rng.bytes(32)
ahat = ML.expand_a(ps, seed)


def shape(sig):
    kappa = np.sqrt((1 + WIDE) * (abs(xh / sig) ** 2).sum(1) / (1 - OM))
    return kappa, sqrt(1 + WIDE) * xh / sig / kappa[:, None]


print("1. A coarse grid, three widths, two keys")
sig = np.array([110000] * 7 + [22500] * 7 + [45000])[:, None] / sqrt(T)
kappa, u = shape(sig)
cells, n = [768, 768, 768, 768, 992, 1024, 1364, 528], 800
p, g = np.repeat([0, 1], n // 2), rng.normal(size=(n, 257))
y, second, cell, ay, o = draw(u[p], g, sig, cells)
step = np.array([(Q - 1) // c for c in cells])[:, None]
say("images lie on the grid; control, not on a finer step", ((ay + second - cell * step) % Q == 0).all() and ((ay + second - cell * (step - 1)) % Q != 0).any())
w = np.exp(o["weight"])
err, level = o["cos"].std() / sqrt(n), (w * o["cos"]).sum() / w.sum()
print("    sum of cos(2 pi r / d) over the leaves: due %.1f, levelled %.1f, not levelled %.1f, error %.1f" % (o["due"].mean(), level, o["cos"].mean(), err))
say("levelled, the residual has its due mean", abs(level - o["due"].mean()) < 4 * err * np.sqrt((w * w).mean()) / w.mean())
say("control: with no levelling it misses it", abs(o["cos"].mean() - o["due"].mean()) > 5 * err)
say("the product of the weights has mean one under both keys, and stays under the caps", all(abs(a.mean() - 1) < 4 * a.std() / sqrt(n / 2) for a in (w[p == 0], w[p == 1])) and (o["weight"] <= o["cap"]).all())


def along(second, y):
    """The variance of the nonce along the direction of the rest, given g, over its due value, as one plain mean over tries and roots."""
    a = abs((F(np.concatenate([y, second], 1) / sig) * u[p].conj()).sum(1) - (1 - OM) * sqrt(1 + WIDE) * F(g[:, :256])) ** 2 / 256 / ((1 - OM) * OM)
    return a.mean()


a, b = along(second, y), along(draw(u[p], g, sig, cells, "flat", y)[1], y)
print("    variance along the rest, over its due value: tree %.3f, places drawn one by one at the mean variance %.3f" % (a, b))
say("the nonce has its covariance; control, with no tree it has not", abs(a - 1) < 0.02 < abs(b - 1))
few = np.repeat(np.arange(8), 100)
again = np.exp(draw(u[p[few]], g[few], sig, cells, y=y[few])[4]["weight"]).reshape(8, 100)
ratio = again.mean(1).var(ddof=1) / (again.var(1, ddof=1).mean() / 100)
fresh = np.exp(draw(u[p[few]], g[few], sig, cells)[4]["weight"]).reshape(8, 100)
other = fresh.mean(1).var(ddof=1) / (fresh.var(1, ddof=1).mean() / 100)
print("    spread of the rate over eight latents, over its due value: y drawn again %.1f, y kept %.1f" % (other, ratio))
say("the rate reads no latent; control, with y kept it reads y", other < 3.5 < ratio)

print("2. Signatures")
sig = np.repeat([110000, 22500], [7, 8])[:, None] / sqrt(T)
kappa, u = shape(sig)
cells, ln_m = [1056, 1056, 1364, 1364, 1364, 1364, 1488, 2046], np.log(9 / 4)
step = np.array([(Q - 1) // c for c in cells])[:, None]
t1, t0 = ML.power2round((ML.mat_vec(ahat, key[:7].ravel(), Z) + key[7:].ravel()) % Q)
pk, tables = ML.pk_encode(seed, t1), _steer.Key(ps, ahat, t0, 22500, flips=6)
B = sqrt((60 * (kappa ** 2).mean(1) + 54.9 * (kappa ** 2).std(1)).max())
constant, stock, tries, kept, caps = 128.5 * np.log1p(WIDE) - B * B / 2 / (1 + WIDE), [[] for _ in range(T)], np.zeros(T), np.zeros(T), np.zeros(T)


def refill():
    p, g, todo = np.repeat(np.arange(T), 24), rng.normal(size=(24 * T, 257)), np.arange(24 * T)
    while len(todo):
        y, second, cell, _, o = draw(u[p[todo]], g[todo], sig, cells)
        keep = ~o["miss"] & (rng.random(len(todo)) < np.exp(o["cap"] - ln_m))
        caps[p[todo]] = o["cap"]
        np.add.at(tries, p[todo], 1)
        np.add.at(kept, p[todo], keep)
        for k in np.flatnonzero(keep):
            stock[p[todo[k]]].append((g[todo[k]], y[k], second[k], cell[k]))
        todo = todo[~keep]


scores = lambda kc, gs: -((kc * gs[:, :256]).sum(1) + np.sqrt(B * B - (kc ** 2).sum(1)) * gs[:, 256]) - WIDE / 2 * (gs ** 2).sum(1) + constant
log, lean, off = dict(attempts=0, called=0, signed=0, accepted=0), [], 0
while log["signed"] < 40:
    if not stock[0]:
        refill()
    a, msg = [s.pop() for s in stock], rng.bytes(16)
    opened = (sum(q[3] for q in a) % np.array(cells)[:, None] * step - (T - 1) // 2).ravel() % Q
    off = max(off, abs((opened - (sum(q[3] for q in a) * step).ravel() + Q // 2) % Q - Q // 2).max())
    shift, w1, ct, c = _steer.steer(tables, ML.message_hash(pk, b"", msg), opened)
    kc, gs = G(kappa * F(c)), np.array([q[0] for q in a])
    score = scores(kc, gs)
    nonce = np.array([np.concatenate([q[1], q[2]]) for q in a]) / sig
    for _ in range(24):
        other = np.zeros(256)
        other[rng.choice(256, 60, replace=False)] = rng.choice([-1, 1], 60)
        ko, v = G(kappa * F(other)), G(xh * F(other)) / sig
        if (ko ** 2).sum(1).max() < B * B:
            lean.append((((nonce + v) * v).sum((1, 2)) / np.sqrt((v * v).sum((1, 2))), np.exp(scores(ko, gs))))
    log["attempts"] += 1
    if 1.2 <= score.sum() + rng.exponential() < 4.7:
        log["called"] += 1
        sigma = _steer.combine(ps, ahat, t1, w1, ct, c, (shift + sum(q[1].ravel() for q in a) + ML.times(c, key[:7].ravel())) % Q)
        if sigma:
            log["signed"] += 1
            log["accepted"] += ML.stock_verify(ps, pk, b"", msg, sigma)
            last = msg, sigma
l, w = (np.concatenate(q) for q in zip(*lean))
print("    B %.4f; sums of caps by party %.2f to %.2f, under ln 2; %s" % (B, caps.min(), caps.max(), log))
print("    rate of kept tries by party %.2f to %.2f; lean along the shift of random challenges, weighted by exp(score) %.4f, unweighted %.4f, error %.4f" % ((kept / tries).min(), (kept / tries).max(), (l * w).sum() / w.sum(), l.mean(), 1 / sqrt(len(l))))
say("the opened sum is off by %d at most" % off, off <= 8)
say("a stock verifier accepts all; control, it refuses another message", log["accepted"] == log["signed"] and not ML.stock_verify(ps, pk, b"", last[0] + b"x", last[1]))
rate = lambda f: ((kept - tries * f) ** 2 / (tries * f * (1 - f))).sum()
say("each party keeps four tries in nine; control, not at its own sum of caps", caps.max() <= np.log(2) and rate(4 / 9) < 40 < rate(np.exp(-caps)))
say("no lean under the test; control, a lean without it", abs((l * w).sum() / w.sum()) < 3.5 / sqrt(len(l)) and l.mean() > 8 / sqrt(len(l)))

print("3. Precision")


def exponent(kind, uu, gg, yy, ss, dev):
    """The sum over all leaves of (point - centre)^2 / 2 v + ln(v) / 2 for a fixed nonce, in the arithmetic of kind."""
    pi = np.arccos(kind(-1))
    root = lambda a: np.cos(a) + 1j * np.sin(a)
    m = root(pi * np.outer(np.arange(256), 1 - 2 * np.arange(256)).astype(kind) / 256)
    f = lambda a: a.astype(kind) @ m
    xs = f(uu) / dev.astype(kind)
    us = xs / np.sqrt((abs(xs) ** 2).sum(0) / (1 - kind(OM)))

    def walk(e, lam):
        n = len(e)
        if n == 1:
            return e[0].real ** 2 / (2 * lam[0]) + np.log(lam[0]) / 2
        h = n // 2
        z, mean = root(pi * (1 - 2 * np.arange(h)).astype(kind) / n), (lam[:h] + lam[h:]) / 2
        e0 = (e[:h] + e[h:]) / 2
        return walk(e0, mean) + walk((e[:h] - e[h:]) / (2 * z) - (lam[:h] - lam[h:]) / (2 * z * mean) * e0, lam[:h] * lam[h:] / mean)
    e = f(np.concatenate([yy, ss])) / dev.astype(kind) - us * f(gg[:256]) * np.sqrt(1 + kind(WIDE))
    s, acc, total = (abs(us[:7]) ** 2).sum(0), (us[:7].conj() * e[:7]).sum(0), kind(0)
    for j in range(7, 15):
        more = s + abs(us[j]) ** 2
        total += walk(e[j] + us[j] * acc / (1 - s), (1 - more) / (1 - s))
        acc, s = acc + us[j].conj() * e[j], more
    return total


refill()
gap = [abs(float(exponent(np.longdouble, x[i], *stock[i][0][:3], sig) - exponent(np.float64, x[i], *stock[i][0][:3], sig))) for i in range(8)]
say("control: doubles err by about 2^%d in the summed exponent, and so miss the duty of 2^-51" % round(np.log2(max(gap))), 2.0 ** -45 < max(gap) < 2.0 ** -30)
print("%d of %d checks hold" % (sum(ok), len(ok)))
