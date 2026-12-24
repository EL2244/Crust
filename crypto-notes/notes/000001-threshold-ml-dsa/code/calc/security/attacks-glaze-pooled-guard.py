"""The guard of the pooled pick, opened beside boundary K and not after it (proofs/glaze-pooled-pick.md, step 10).

Run: python3 attacks-glaze-pooled-guard.py   (about six minutes on four cores)

One signer is honest and T - 1 cheat. Nobody lies. With the rule dropped, the verdict of the guard shows also when the point u lies above S_K.
The mask of the guard has cells of R / 32. Let s be the low inputs of the cheaters and lo the low part of the opened value. Then the guard fails if u - S_K passes 3R/4 + lo - s - R/32.
For u uniform on the line that has chance (a - S_K)+ / R, with a = R/4 + R/32 + s - lo. Its mean over the honest latent reads the deviation of S_K, and so the honest Gamma.
The cheaters fix s before the toss, so that a lies as near the mean of S_K as T - 1 cells allow. They are given two spectra, weigh each verdict by the log ratio of its chances under a normal model, to first order, and add up.
Real: rows and envelopes of specs/glaze-pooled-pick.md, and for drawn keys Gamma from the program Design of specs/reference/glaze_pooled.py, on rests that are drawn at the variance of the row.
Ideal: no messages; scores in floating point with no rounding; challenges are drawn and filtered, not hashed and ranked, and one tuple of K serves many nonces; the cheaters take a flat Gamma.
The mirrored spectra are made up. They meet the caps on Gamma, but lie farther apart than those of drawn keys. Part 2 sums the point out, and only part 3 samples verdicts, on these spectra.
"""
import importlib
import random
import sys
from math import log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.special import ndtr

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
ref = importlib.import_module("glaze_pooled")
REST = {5: 1.66, 7: 1.86, 13: 2.246, 17: 2.402}      # the variance of a rest over the squared width
COS = np.cos(pi * np.outer(2 * np.arange(128) + 1, np.arange(128)) / 256)
TURN = np.exp(1j * pi * np.arange(256) / 256)
good = []


def check(text, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", text, flush=True)


def drawn(r, seed):
    """Gamma at the roots, for the first rest that passes the check of a key."""
    g = np.random.default_rng([r.number, seed])
    while True:
        rest = [np.rint(g.standard_normal(256) * w * sqrt(REST[r.T])).astype(np.int64) for w in [r.w1] * r.l + [r.w2] * r.k]
        gamma, _, mean, caps = ref.design(r, rest, 1000)
        if mean and caps:
            return (gamma[0] + 2 * COS[:, 1:] @ np.array(gamma[1:], float)) * 2.**-27


def mirrored(r):
    """Two spectra that lie on both sides of the mean, at the largest deviation that the check allows."""
    d = np.random.default_rng(1).standard_normal(128).clip(-1.5, 1.5)
    d = (d - d.mean()) / d.std()
    return [r.mean * 2.**-27 * (1 + .399 * s * d) for s in (1, -1)]


def tuple_(r, g):
    out = []
    while len(out) < r.K:
        c = np.zeros(256)
        c[g.choice(256, r.tau, replace=False)] = g.choice((-1., 1.), r.tau)
        f = np.fft.ifft(c * TURN)[:128] * 256
        e = abs(f) ** 2
        out += [f] * bool(sqrt(((e - r.tau) ** 2).mean()) <= 1.05 * r.tau and e.max() <= 6 * r.tau)
    return np.array(out)


def lot(job):
    """One tuple of challenges and many nonces. If sampled, each key has draws of its own and only verdicts count. Else the point is summed out, on common draws.
    Gives, by key, the weighed sums and their squares for the guard beside K, the verdict at K and the guard after not above, and then the variance of a weighed verdict in the model."""
    number, two, seed, count, sampled, aimed = job
    r, g = ref.Row(number), np.random.default_rng(seed)
    R, scale, al = float(r.R), 4 * r.R / (ref.P - 1), r.alpha * 2.**-15
    a0, a1, a2, a4, start, cell = r.A0 * scale, r.A1 * scale * 2**12, r.A2 * scale * 2**27, r.A4 * scale * 2**54, r.S0 * scale, R / 32
    env = lambda x, v: a0 + a1 * x + a2 * (x * x - v) + a4 * ((x * x - 3 * v + al * x) ** 2 - al * al * x * x - 6 * v * v)
    slope = lambda x, v: a1 + 2 * a2 * x + a4 * (2 * (x * x - 3 * v + al * x) * (2 * x + al) - 2 * al * al * x)
    c = tuple_(r, g)
    gram = lambda s: ((c * s) @ c.conj().T).real / 128
    ours, honest, out, model = gram((r.T - 1) * r.mean * 2.**-27), [gram(s) for s in two], np.zeros((2, 3, 2)), 0
    for key in range(2):
        if key == 0 or sampled:
            # What the cheaters hold and see, and the weights that they form from it.
            x = g.standard_normal((count, r.K)) @ np.linalg.cholesky(ours).T
            s = np.clip(start + r.K * a0 - R / 4 - cell / 2, 0, (r.T - 1) * cell) if aimed else g.random((count, r.T - 1)).sum(1) * cell
            mean, a = start + env(x, ours.diagonal()).sum(1), R / 4 + cell + s - g.random(count) * cell
            near = abs(a - mean) < 5 * sqrt(honest[0].sum())      # farther off both chances agree, and the nonce is left out
            x, mean, a = x[near], mean[near], a[near]
            d = slope(x, ours.diagonal())
            p = [((a - mean) * ndtr((a - mean) / y) + y * np.exp(-((a - mean) / y) ** 2 / 2) / sqrt(2 * pi)) / R for y in (np.sqrt(((d @ h) * d).sum(1)) for h in honest)]
            mid = np.maximum((p[0] + p[1]) / 2, 1e-9)
            w, e = (p[0] - p[1]) / (mid * (1 - mid)), g.standard_normal(x.shape)
            model += (w * w * mid * (1 - mid)).sum() / (1 + sampled)
        S = start + env(x + e @ np.linalg.cholesky(honest[key]).T, ours.diagonal() + honest[key].diagonal()).sum(1)
        u = g.random(len(S)) * R
        fails = (u - S - (R - a)) % (4 * R) < 2 * R
        seen = (fails, u > S) if sampled else (np.maximum(a - S, 0) / R, 1 - S / R)
        for i, (y, due) in enumerate(zip(seen, (mid, 1 - mean / R))):
            out[key, i] = (w * (y - due)).sum(), ((w * (y - due)) ** 2).sum()
        out[key, 2] = (fails & (u <= S)).sum(), (u <= S).sum()
    return out, model


def run(pool, number, two, lots, count, sampled=False, aimed=True):
    got = pool.map(lot, [(number, two, [number, sampled, aimed, lots, i], count, sampled, aimed) for i in range(lots)], 8)
    return np.array([x[0] for x in got]), sum(x[1] for x in got)


def needed(pool, number, two, aimed=True, lots=800):
    """log2 of the nonces on each key that set two keys four standard errors apart, by the gap with the point summed out, the error of this figure, and the count in the normal model. None if no nonce came near the edge."""
    count = 2**18 // ref.Row(number).K
    out, model = run(pool, number, two, lots, count, False, aimed)
    gaps = out[:, 0, 0, 0] - out[:, 1, 0, 0]
    return (log2(32 * model * lots * count / gaps.sum() ** 2), 2.9 * gaps.std() * sqrt(lots) / gaps.sum(), log2(32 * lots * count / model)) if model else None


def edge(n):
    """The guard in integers at the true prime, on the forms of the second program. Counts the draws on which its verdict is that of the edge."""
    g, P, G, agree = random.Random(1), ref.P, ref.G, 0
    for i in range(n):
        bits, s, own = g.randrange(128), g.randrange(16 * G), g.randrange(G)
        far = g.randrange(-P // 4, P // 4) if i % 2 else 3 * (P - 1) // 16 - s + g.randrange(-2 * G, 2 * G)      # u - S_K, where the line is (P - 1) / 4
        opened, t = (far - 3 * (P - 1) // 16 + G * bits + s + own) % P, g.randrange(1, P) ** 2 * 3 ** (bits >> 6)
        form = ref.F(opened // G % 64, 6)
        test = t * (form[0] + sum(x * (bits >> j & 1) for j, x in enumerate(form[1:]))) % P
        agree += ((opened // G >> 6 == 1) == ref.square(test)) == (far > 3 * (P - 1) // 16 + opened % G - s - G)
    return agree


if __name__ == "__main__":
    check("1. in integers the guard fails just past the edge: %d of 4000 draws, half of them within two cells" % (n := edge(4000)), n == 4000)
    print("2. Nonces on each key or spectrum that set two of them four standard errors apart, with the rule dropped")
    with Pool(4) as pool:
        bits, found = lambda x: "no nonce came near the edge" if not x else "2^%.1f (+- %.1f)" % x[:2] if 0 < x[1] < 1 else "not resolved (2^%.0f in the normal model)" % x[2], {}
        for number in (5, 7, 6, 2, 4, 1, 3):
            r = ref.Row(number)
            two = [drawn(r, 0), drawn(r, 1)]
            found[number] = a, b = [needed(pool, number, x, lots=800 if r.T > 5 else 200) for x in (two, mirrored(r))]
            print("     row %d (%d, %d of %d): two drawn keys, of deviations %.2f and %.2f, %s; two mirrored spectra %s" % (number, r.fm, r.T, r.N, *(s.std() / s.mean() for s in two), bits(a), bits(b)), flush=True)
        r, rule = ref.Row(5), found[5][1][0]
        print("     row 5, three further pairs of drawn keys: " + ", ".join(bits(needed(pool, 5, [drawn(r, i), drawn(r, i + 1)], lots=400)) for i in (2, 4, 6)))
        print("     row 5 beside corrupt signers who draw their low inputs as the text says: %s and %s" % tuple(bits(needed(pool, 5, two, False)) for two in ([drawn(r, 0), drawn(r, 1)], mirrored(r))))
        check("on rows 2, 5, 6 and 7 the counts lie within 2^27 to 2^31 for drawn keys and 2^24 to 2^26 for mirrored spectra", all(27 < found[i][0][0] < 31 and 24 < found[i][1][0] < 26 for i in (2, 5, 6, 7)))
        print("3. Sampled verdicts at row 5 on the mirrored spectra: standard errors between the spectra, against 4 sqrt(n / 2^%.1f)" % rule)
        lots = run(pool, 5, mirrored(r), 2**14, 2**13, True)[0]
        for n in (21, 23, 25, 27):
            out = lots[:2**(n - 13)].sum(0)
            z, due = [(out[0, i, 0] - out[1, i, 0]) / sqrt(out[0, i, 1] + out[1, i, 1]) for i in (0, 1)], 4 * 2 ** ((n - rule) / 2)
            print("     after 2^%d nonces on each: %+.1f against %.1f; control, the same weights on the verdict at K, %+.1f" % (n, z[0], due, z[1]), flush=True)
        check("at 2^27 the guard parts the spectra as part 2 predicts, and the verdict at K does not", z[0] > 5 and abs(z[0] - due) < 3 and abs(z[1]) < 3)
        print("     Under the rule the guard runs only after not above. There it failed on %d of %.1f million weighed nonces, as the edge lies above S_K." % (out[:, 2, 0].sum(), out[:, 2, 1].sum() / 1e6))
    print("%d of %d checks hold" % (sum(good), len(good)))
    sys.exit(0 if all(good) else 1)
