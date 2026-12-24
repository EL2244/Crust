"""Glaze at 8 of 8: what shown latents give, beside a good signer, and what a known source gives.

Run: python3 randomness-glaze-copy.py   (about two minutes)
Models: key, key check, latents, padded scores, the joint test with its window, nonces and released sums at true sizes, as
values at the complex roots, in floats. The exponential is exact, challenges are random admissible ones, corrupt signers
score honestly, and the rounding of nonces and cells is normal noise of its variance. Proofs, links, masks and the dither of
a score are left out.
Part 1: six signers are corrupt, and each of the other two is copied in turn while the other one is good. Four proofs of one
block show kappa and the directions of a copied signer. code/experiments/attacks-glaze/tests/copies_proofs.rs plays this step
on the crate, and here the attacker starts from these values.
The last step rounds the second part and leaves out one polynomial, or solves for its least certain coefficients (_first_part.py).
Part 2: seven are corrupt, nothing is copied and no draw repeats, and the bytes and the own key of the last signer are known.
The attacker is handed what they fix on the first attempt of a block, the latent and the draw n0. It is not handed kappa.
Part 3 counts releases by a rule, tests the rule on two sizes, and counts the bytes of the sealed form.
Controls: no copy, so only the challenge is known; too few releases; draws n0 that stay unknown, as under a secret own key.
"""
from math import comb

import numpy as np
from scipy.optimize import least_squares

from _first_part import by_erasures, by_rounding
from _mldsa65 import *

T, DEV, B, LEVEL, WINDOW, CELL, RHO = 8, (115000, 20500), 0.089, 2.41, 3.5, 8184**2 / 12, (7.2, 1.475)
V0 = np.repeat([DEV[0]**2 / T - 256, DEV[1]**2 / T - CELL - 256], [5, 6])[:, None]
RESERVE = max(1200**2 / V0[-1, 0], 32 * 1183**2 / V0[0, 0])
TW = np.exp(-1j * np.pi * np.arange(256) / 256)
fft = lambda x: np.fft.fft(x * TW)[..., :128]  # one root of each conjugate pair
back = lambda x: (np.fft.ifft(np.concatenate([x, x[..., ::-1].conj()], -1)) / TW).real
rng = np.random.default_rng(11)
normal = lambda *shape: (rng.standard_normal((*shape, 128)) + 1j * rng.standard_normal((*shape, 128))) * 128**0.5
inner = lambda a, b: (a * b.conj()).real.sum(-1) / 128


def share():
    while True:
        s = np.rint(rng.standard_normal((11, 256)) * np.repeat(RHO, [5, 6])[:, None]).astype(np.int64)
        x = fft(s)
        gamma = (abs(x)**2 / V0).sum(0)
        kappa = np.sqrt(gamma / (1 - RESERVE))
        if 49 * (kappa**2).mean() + 44.76 * (kappa**2).std() <= B * B:
            return dict(s=s, x=x, kappa=kappa, phi=1 / kappa**2 / (1 + np.sqrt(1 - gamma / kappa**2)))


def challenges(count):
    out = []
    while len(out) < count:
        c = np.zeros((4000, 256))
        np.put_along_axis(c, rng.random((4000, 256)).argsort(1)[:, :TAU], rng.choice([-1.0, 1.0], (4000, TAU)), 1)
        f = fft(c)
        out += list(f[((abs(f)**2 - TAU)**2).mean(1) <= 44.76**2])
    return np.array(out[:count])


POOL = challenges(20000)


def attempts(honest, count):
    """Challenges, the honest latents with their last coordinates, the honest scores, and which attempts pass."""
    c = POOL[rng.integers(len(POOL), size=count)] * fft(np.eye(256))[rng.integers(256, size=count)]
    g, total = normal(len(honest), count), rng.exponential(size=count) + rng.normal(-B * B / 2, B, (T - len(honest), count)).sum(0)
    last, score = [], []
    for p, gi in zip(honest, g):
        kc = p["kappa"] * c
        last.append(rng.standard_normal(count))
        score.append(-inner(kc, gi) - np.sqrt(B * B - inner(kc, kc)) * last[-1] - B * B / 2)
        total += score[-1]
    return c, g, np.array(last), np.array(score), (LEVEL <= total) & (total < LEVEL + WINDOW)


def answers(honest, c, g):
    """The draw n0 of each honest nonce, and the sum of the honest responses as it shows."""
    z, fill = 0, []
    for p, gi in zip(honest, g):
        n0 = normal(len(c), 11) * np.sqrt(V0)
        pull = gi / p["kappa"] - p["phi"] * (p["x"].conj() * n0 / V0).sum(1)
        z = z + n0 + p["x"] * (pull + c)[:, None] + 16 * normal(len(c), 11)
        fill.append(n0)
    z[:, 5:] += normal(len(c), 6) * (len(honest) * CELL)**0.5
    return fill, z


def rest_from(honest, hit, count):
    """Least squares on releases: given the direction and kappa of one signer, given its score alone, and given the challenge alone."""
    top, bottom, done = 0, 0, 0
    while done < count:
        c, g, last, score, passed = attempts(honest, 4000)
        keep = np.flatnonzero(passed)[:count - done]
        c, g, last, score = c[keep], g[:, keep], last[hit, keep], score[hit, keep]
        z = answers(honest, c, g)[1]
        direction = g[hit] / np.sqrt(inner(g[hit], g[hit]) + last**2)[:, None] + normal(len(c)) / 4096 / 12**0.5  # it has 12 bits
        seen = direction * 256.5**0.5  # the mean radius
        r = np.array([seen / honest[hit]["kappa"] + c, c * (1 - (score + B * B / 2) / B**2)[:, None], c])
        top, bottom, done = top + np.einsum("ajr,nar->njr", z, r.conj()), bottom + (abs(r)**2).sum(1), done + len(keep)
    return back(top / bottom[:, None])


def share_from(c, g, n0, z):
    """The first part of the share. At each root z - n0 is u (g + k c - s u* n0 / V0) for u = x / kappa, k = kappa and s = phi kappa^2.
    A fit gives u closely and k within some percent. Then k u is rounded to integers and k is fitted to them, in turn."""
    scale, noise = np.sqrt(V0[:, 0]) / 4, 16 * np.sqrt(np.repeat([256, 256 + CELL], [5, 6]))
    u, k = np.zeros((11, 128), complex), np.zeros(128)
    for i in range(128):
        y = (z - n0)[:, :, i]
        linear = np.linalg.lstsq(np.concatenate([g[:, i, None], n0[:, :, i] / scale], 1), y, rcond=None)[0][0] / scale

        def miss(v):
            w = (v[:11] + 1j * v[11:22]) * scale
            e = (y - (g[:, i] + v[22] * B / 8 * c[:, i] - v[23] * (w.conj() * n0[:, :, i] / V0[:, 0]).sum(1))[:, None] * w) / noise
            return np.concatenate([e.real.ravel(), e.imag.ravel()])

        starts = (linear, np.where(np.arange(11) < 5, linear, 0))
        v = min((least_squares(miss, np.concatenate([a.real, a.imag, [1, 0.9]])) for a in starts), key=lambda f: f.cost).x
        u[:, i], k[i] = (v[:11] + 1j * v[11:22]) * scale, v[22] * B / 8
    for _ in range(40):
        k = (fft(np.rint(back(u[:5] * k))) * u[:5].conj()).real.sum(0) / (abs(u[:5])**2).sum(0)
    return np.rint(back(u[:5] * k)).astype(np.int64)


parts = [share() for _ in range(T)]
total = sum(p["s"] for p in parts)
key = Key(rng, total[:5], total[5:])
known = sum(p["s"] for p in parts[2:])
hidden_image = (key.t - apply(key.A, known[:5]) - known[5:]) % Q


def forged(found, step):
    s1 = step(key.A, hidden_image, found[5:])
    return s1 is not None and forges(key.pk, s1 + known[:5], rng)


hidden = lambda h: sum(p["s"] for p in parts[:h])[5:]
error = lambda found, h: (found[..., 5:, :] - hidden(h)).std((-1, -2))
slope = lambda found, h: (found[..., 5:, :] * hidden(h)).sum((-1, -2)) / (hidden(h)**2).sum()
runs = {count: sum(rest_from(parts[:2], hit, count) for hit in range(2)) for count in (8000, 3000, 1000)}
for kind, count, n, steps in (("event", 8000, 0, [by_rounding]), ("control", 3000, 0, [by_rounding]), ("event", 3000, 0, [by_erasures]),
                              ("control", 1000, 0, [by_rounding, by_erasures]), ("control", 8000, 2, [by_rounding, by_erasures])):
    found, what, how = runs[count][n], "no copy" if n else "each copied in turn", " or ".join(f.__name__.replace("_", " ") for f in steps)
    report(kind, f"two honest signers, {what}, {count} releases each: error {error(found, 2):.2f} on the second part, {how}",
           any(forged(found, f) for f in steps), ("forged", "not forged"))

p = parts[0]
for kind, seen, sets in (("event", True, 4), ("control", False, 1)):
    won = 0
    for _ in range(sets):
        c, g, _, _, passed = attempts([p], 600)
        c, g = c[passed][:14], g[:, passed][:, :14]
        fill, z = answers([p], c, g)
        x = share_from(c, g[0], fill[0] if seen else normal(14, 11) * np.sqrt(V0), z)
        won += forges(key.pk, x + total[:5] - p["s"][:5], rng)
    report(kind, f"one honest signer, 14 releases, draws n0 {'known' if seen else 'unknown'}: {won} of {sets} sets of releases", won == sets, ("forged", "not forged"))

kappa = np.sqrt(np.mean([(p["kappa"]**2).mean() for p in parts]))
rule = lambda h, count: DEV[1] * h / (T * count)**0.5 * np.array([kappa / 16, B / 7])
print("Releases for each signer until the error on the second part is 0.138, for h honest signers hit in turn:")
for h in (1, 2, 8):
    print("  h = {}: from latents {:.2g}, from scores alone {:.2g}".format(h, *(rule(h, 1) / 0.138)**2))
print("The error by this rule and as measured, and the slope of the estimate on the true value:")
for h, count in ((2, 1000), (2, 8000), (8, 250), (8, 1000)):
    found = (runs[count] if h == 2 else sum(rest_from(parts, hit, count) for hit in range(h)))[:2]
    got, lean = error(found, h), slope(found, h)
    assert (abs(got / rule(h, count) - 1) < 0.1).all() and (abs(lean - 1) < 4 * got / (hidden(h)**2).sum()**0.5).all()
    print("  h = {}, {} releases each: from latents {:.2f}, {:.2f} and {:.2f}; from scores alone {:.1f}, {:.1f} and {:.2f}".format(h, count, *np.array([rule(h, count), got, lean]).T.ravel()))

# The sealed form: 32 bytes for each other signer and request, and proofs filled to the most Merkle nodes that 27 of 8,192 leaves need.
filled = [2**d * (1 - comb(8192 - 2**(13 - d), 27) / comb(8192, 27)) for d in range(14)]
nodes = lambda o: 2 * o[0] + sum(o[1:13]) - o[13]
most, mean = nodes([min(27, 2**d) for d in range(14)]), nodes(filled)
assert most == 221 and nodes([1] * 14) == 13  # control: one leaf needs its path
print(f"Merkle nodes of a proof: at most {most}, {mean:.1f} in the mean, so the filling takes {48 * (most - mean):.0f} bytes")
# Rounds and kB sent per signature are those of ideas/test-hidden/glaze.md, and the format pass and the chain those of Table 3 of proofs/glaze.md.
# A pool takes chain + 14 sealed requests, five of them with a private part (proofs/resets-glaze-requests.md, section 5).
for t, n, rounds, passes, sent, chain in ((5, 7, 5.3, 0.98, 104, 12), (8, 8, 5.3, 0.97, 128, 13), (7, 10, 5.5, 0.95, 165, 14), (11, 15, 6.4, 0.81, 624, 18), (14, 20, 7.7, 0.67, 2492, 22)):
    calls = 1 / passes
    blocks = (rounds - 2 * calls) / 2
    more = ((rounds + blocks) * 32 * (t - 1) + calls * 48 * (most - mean)) / 1000
    up, down = 32 + (chain + 14) * (32 * (t - 1) + 1), (32 + 5 * 48) * t
    print(f"  {t} of {n}: {more:.1f} kB more per signature, {100 * more / sent:.1f}% of {sent}; for a pool {up / 1000:.1f} kB more sent and {down / 1000:.1f} more received")
