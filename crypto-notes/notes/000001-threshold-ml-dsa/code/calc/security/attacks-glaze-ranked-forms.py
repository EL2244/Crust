"""The ranked pick on Glaze: the three forms with loose joint scores (ideas/test-hidden/glaze-ranked-pick.md), beside the form with triangular pads as the control.

Run:  python3 attacks-glaze-ranked-forms.py   (about four minutes on four cores)

The rule: a nonce has J summed scores, one exponential and a hidden rank i, drawn with chance in proportion to e^cap(i). A challenge passes if its sum plus the exponential less cap(i) lies
in a window, and the pick is the i-th challenge that passes. A score is minus the inner product of a latent with (kappa c, pads), less B^2/2, as in proofs/glaze.md (Lemma 2).
Sizes are those of ML-DSA-65 at 17 of 17, with one integer piece for each party and nonces of deviations 125,000 and 25,500. One signer is honest, and sixteen cheaters commit kappa = 0.
Each honest score has the variance B^2. In form 3 and in the control the public Gram matrix is B^2 I, with B large enough for honest pads. The caps are fitted to independent scores at a lost mass of 2^-74.
Real: key, public key, challenges of weight 49 under Glaze's filter, the joint law of nonce, latent and scores, the window of 3.46 nats and the stock verifier.
Ideal: the exponential and the rank (exact draws), comparisons on shares (no circle and no masks), proofs, rotations and shells (a forced latent is standard normal). Challenges are drawn
and not hashed, 256 to 4,096 tuples serve many nonces each, and nonces are real numbers. There is no centred row and there are no blocks. In the protocol each release uses up a block.
The adversary reads nonce plus c times the piece on the second part, from the cells, the response and t. The script draws the scores of each nonce. The nonces that answer one challenge
enter the estimate only by their sum, so this sum is drawn at once, from its law given their scores, with a normal value for the rounding of the cells.
The game of part 2 reads picks alone. It shows that they depend on the key, and no more, since t already tells two known keys apart. Its control tests the scoring.
"""
import importlib
import sys
from math import lgamma, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from scipy.special import log_ndtr, logsumexp, ndtr, ndtri

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
ML = importlib.import_module("_fips204")
Q, T, TAU, OM2, WINDOW, CELL, good = ML.Q, 17, 49, .0518, 27.7 / 8, 4092, []
SIG = np.sqrt(np.repeat([125000 ** 2 / T, 25500 ** 2 / T - CELL ** 2 / 12], [5, 6]))[:, None]
TW = np.exp(1j * np.pi * np.arange(256) / 256)
half = lambda a: np.fft.fft(a * TW)[..., 1:129]      # one root of each conjugate pair
ring = lambda z: (np.fft.ifft(np.concatenate([z[..., :1].conj(), z, z[..., :0:-1].conj()], -1)) / TW).real
dot = lambda a, b: (a @ b.conj().T).real / 128
normal = lambda g, *shape: (g.standard_normal(shape) + 1j * g.standard_normal(shape)) * sqrt(128)


def check(text, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", text, flush=True)


def caps(b, J):
    """The least sum of e^cap at which a union bound on independent sums of deviation b loses 2^-74."""
    s = np.linspace(-2, 16 * b, 4000)
    tail = np.array([np.minimum(lgamma(J + 1) - lgamma(i + 1) - lgamma(J - i + 1) + i * log_ndtr(-(s + b * b / 2) / b), 0) + s for i in range(1, J + 1)])
    lost, low, high = np.logaddexp.accumulate(tail[:, ::-1], 1)[:, ::-1] + log(s[1] - s[0]), -20., 100.
    for _ in range(60):
        at = np.logaddexp(s, lost + (mid := (low + high) / 2)).argmin(1)
        low, high = (mid, high) if logsumexp(lost[np.arange(J), at]) - logsumexp(s[at]) > -74 * log(2) else (low, mid)
    return s[np.logaddexp(s, lost + high).argmin(1)]


g0 = np.random.default_rng(1)
PIECES = np.rint(g0.standard_normal((T + 1, 11, 256)) * np.repeat([7.2, 1.475], [5, 6])[:, None]).astype(np.int64)      # piece 0 is honest, and the last one is the second key of form 2
RHO, S = g0.bytes(32), PIECES[:T].sum(0)
AHAT = ML.expand_a(RHO)
image = lambda v: ML.intt(ML.mat(AHAT, ML.ntt(v)))
TT = (image(S[:5]) + S[5:]) % Q
PK = ML.pk_encode(RHO, ML.power2round(TT)[0])
SETS = {name: (B, caps(B * sqrt(T), J)) for name, J, B in ((16, 16, .13), (64, 64, .155), ("narrow", 64, .109))}      # the last is near the spread for one challenge: it leaves room for one pad, and not for triangular pads


def root(piece):
    x = half(piece) / SIG
    return x, np.sqrt((abs(x) ** 2).sum(0) / (1 - OM2))


def tuple_(g, J, B, *pieces):
    """J admissible challenges at the roots. Triangular pads must exist under these pieces."""
    while True:
        c = np.zeros((8 * J, 256))
        np.put_along_axis(c, g.random(c.shape).argsort(1)[:, :TAU], g.choice((-1., 1.), (8 * J, TAU)), 1)
        c = half(c)
        c = c[(abs(c) ** 2).std(1) <= 44.76][:J]
        if len(c) == J:
            assert all(np.linalg.eigvalsh(B * B * np.eye(J) - dot(k * c, k * c)).min() > 1e-4 for _, k in map(root, pieces))
            return c


def pick(g, total, tau):
    """The challenge that the rule picks for each nonce, or -1."""
    rank = g.choice(len(tau), len(total), p=np.exp(tau - logsumexp(tau)))
    x = total + (g.standard_exponential(len(total)) - tau[rank])[:, None]
    inside = (0 <= x) & (x < WINDOW)
    hit = inside & (inside.cumsum(1) == rank[:, None] + 1)
    return np.where(hit.any(1), hit.argmax(1), -1)


def pads(form, gram, B):
    """The honest pads as a matrix on J normal values."""
    rest = B * B * np.eye(len(gram)) - gram
    if form == "one pad":
        return np.sqrt(rest.diagonal())[:, None] * (np.arange(len(gram)) == 0)
    return np.diag(np.sqrt(rest.diagonal())) if form == "own pads" else np.linalg.cholesky(rest)


OVER = .8      # free pads put challenge 0 this far over the first cap


def signing(job):
    """Nonces on some tuples. Gives nonces, releases, lost mass, the sum of the released leans in deviations, and the two sums of least squares on the second part."""
    form, name, seed, tuples, each, top = job
    g, (B, tau), (x, kappa) = np.random.default_rng(seed), SETS[name], root(PIECES[0])
    J = len(tau)
    un, out = x / kappa, [tuples * each / top, 0, 0, 0, 0, 0]
    for _ in range(tuples):
        c = tuple_(g, J, B, *PIECES[:form != "one pad"])
        gram = dot(kappa * c, kappa * c)
        s = g.standard_normal((each, J)) @ np.linalg.cholesky(gram).T      # the inner products of kappa c_k with the latent
        total = -s - g.standard_normal((each, J)) @ pads(form, gram, B).T - T * B * B / 2
        if form == "free pads":      # each cheater holds a vector of length B times that of J normal values, and all turn it the same way
            reach, want = B * np.sqrt(g.chisquare(J, (each, T - 1))).sum(1), tau[0] + OVER + T * B * B / 2
            first = np.minimum(want / reach, 1)
            total += reach[:, None] * np.c_[first, np.repeat(-np.sqrt((1 - first ** 2) / (J - 1))[:, None], J - 1, 1)]
        else:      # the cheaters know their scores ahead, and the coordinator runs the share top of the nonces on which their mean is highest
            mean, apart = -ndtri(top * g.random((each, 1))), g.standard_normal((each, J))
            total += 4 * B * (mean if form == "one pad" else mean / sqrt(J) + apart - apart.mean(1, keepdims=True))
        out[2] += np.maximum(np.exp(-np.sort(-total, 1)) - np.exp(tau), 0).sum() / np.exp(tau).sum()
        k = pick(g, total, tau)
        for j in range(1) if form == "free pads" else range(J // 2 * (top < 1), J):      # it calls only challenge 0 beside free pads, and only late picks on chosen nonces
            e = c[:j].mean(0) if top < 1 else c[j]      # the estimate reads the response against the pick, or on chosen nonces against the mean of the challenges before it
            m = int((k == j).sum())
            if m:
                fresh, w = normal(g, 128) * sqrt(m), normal(g, 11, 128) * sqrt(m)
                latent = fresh + np.linalg.solve(gram, s[k == j].sum(0) - dot(kappa * c, fresh)) @ (kappa * c)
                z = un * latent + w - (1 - sqrt(OM2)) / (1 - OM2) * (un.conj() * w).sum(0) * un + m * c[j] * x
                out[1], out[3] = out[1] + m, out[3] + dot((e * x).ravel(), z.ravel()) / sqrt(dot((e * x).ravel(), (e * x).ravel()))
                out[4], out[5] = out[4] + e.conj() * (z[5:] * SIG[5:] + normal(g, 6, 128) * CELL * sqrt(m / 12)), out[5] + m * abs(e) ** 2
    return out


def run(pool, form, name, seed, tuples, each, top=1):
    n, m, lost, lean, top, below = (sum(x) for x in zip(*pool.map(signing, [(form, name, 1000 * seed + i, tuples // 32, each, top) for i in range(32)], 1)))
    guess, true = ring(top / below), PIECES[0, 5:]
    return dict(n=n, m=m, lost=lost / n, lean=lean / sqrt(m), guess=guess, cos=(guess * true).sum() / sqrt((guess ** 2).sum() * (true ** 2).sum()))


def forges(s2):
    """From s2 and t to s1, and from there to a signature on a message that nobody approved."""
    right, s1 = ML.ntt(TT - s2), np.zeros((5, 256), np.int64)
    for i in range(256):
        m = [[int(v) for v in AHAT[r, :, i]] + [int(right[r, i])] for r in range(5)]
        for r in range(5):
            m[r] = [v * pow(m[r][r], -1, Q) % Q for v in m[r]]
            m = [y if j == r else [(a - y[r] * b) % Q for a, b in zip(y, m[r])] for j, y in enumerate(m)]
        s1[:, i] = [y[5] for y in m]
    g, mu, t1 = np.random.default_rng(2), ML.message_rep(PK, b"never approved"), ML.ntt(ML.power2round(TT)[0] << 13)
    for _ in range(100):
        y = np.rint(g.standard_normal((5, 256)) * 1e5).astype(np.int64)
        w1 = ML.high_bits(image(y))
        ct = ML.challenge(mu, w1)
        c = ML.ntt(ML.sample_in_ball(ct))
        z = ML.centre(y + ML.intt(c * s1 % Q))
        h = ML.high_bits(image(z) - ML.intt(c * t1 % Q)) != w1
        try:
            if abs(z).max() < ML.G1 - ML.BETA and h.sum() <= ML.OMEGA and MLDSA65PublicKey.from_public_bytes(PK).verify(ML.sig_encode(ct, z, h), b"never approved") is None:
                return True
        except InvalidSignature:
            pass
    return False


ROOM = .5      # the probe puts two sums this far under the upper end of the window at the first cap


def probe(job):
    """One game. The honest signer holds one of two pieces, and the adversary knows both. On each tuple it leaves the two challenges alive on which the pieces differ most, and counts
    the picks of the second. No nonce is called. Gives, at each mark, whether it names the true piece."""
    form, seed, marks = job
    g, (B, tau) = np.random.default_rng(seed), SETS[16]
    both, held, score, out, done = PIECES[[0, T]], seed % 2, 0, [], 0
    some, chance = [tuple_(g, 16, B, *both) for _ in range(256)], np.exp(tau[0] - logsumexp(tau) - ROOM)
    for n in marks:
        for c in some:
            grams = [dot(k * c, k * c) for _, k in map(root, both)]
            j, k = np.unravel_index(abs(np.triu(grams[0] - grams[1], 1)).argmax(), (16, 16))
            due = [chance * (2 * ndtr(sqrt(2 * (B * B - x[j, k])) / 2) - 1) for x in grams]
            pad = pads(form, grams[held], B)
            each, at = (n - done) // 256, np.ix_((j, k), (j, k))
            total = np.full((each, 2), tau[0] + WINDOW - ROOM - B * B / 2) - g.standard_normal((each, 2)) @ np.linalg.cholesky((grams[held] + pad @ pad.T)[at]).T
            score += np.sign(due[0] - due[1]) * ((pick(g, total, tau) == 1).sum() - each * sum(due) / 2)
        done = n
        out.append((score < 0) == held)
    return out


if __name__ == "__main__":
    B, tau = SETS[16]
    print("; ".join("J = %d, B = %.3f: first cap %.2f, %.1f nonces for a pick" % (len(t), b, t[0], np.exp(logsumexp(t)) / len(t)) for b, t in SETS.values()))
    line = lambda r: "%.1f nonces for a pick that is called, lean %+.1f standard errors, cosine %+.2f between estimate and second part of the piece, on 2^%.1f releases" % (r["n"] / r["m"], r["lean"], r["cos"], log2(r["m"]))
    with Pool(4) as pool:
        print("1. One pad for all challenges, J = 64")
        share = 1 - TAU * (root(PIECES[0])[1] ** 2).mean() / SETS["narrow"][0] ** 2
        narrow, one, fixed = (run(pool, form, name, 1, 256, 2 ** 13)["lost"] for form, name in (("one pad", "narrow"), ("one pad", 64), ("triangular", 64)))
        check("lost mass of a nonce, on 2^21 nonces: 2^%.1f at B = 0.109, where the pad holds %.2f of an honest score's variance, and 2^%.1f at B = 0.155; control, triangular pads at B = 0.155: %g"
              % (log2(narrow), share, log2(one), fixed), min(narrow, one) > 2 ** -12 and fixed == 0)
        print("  The best 32nd of the nonces and the later half of the picks, read against the earlier challenges")
        for form, name, tuples in (("one pad", "narrow", 256), ("one pad", 64, 512), ("triangular", 64, 512)):
            r = run(pool, form, name, 6, tuples, 2 ** 15, 1 / 32)
            check("%s, B = %.3f: " % (form if form == "one pad" else "control, triangular pads", SETS[name][0]) + line(r), r["lean"] > 10 and r["cos"] > .15 if form == "one pad" else abs(r["lean"]) < 3 and abs(r["cos"]) < .08)

        print("2. One pad for each challenge, J = 16: games of 64 in which the adversary names the true one of two pieces")
        marks = (2 ** 16, 2 ** 18, 2 ** 20, 2 ** 22)
        own, fixed = (np.array(pool.map(probe, [(form, i, marks) for i in range(64)], 1)).sum(0) for form in ("own pads", "triangular"))
        check("own pads, after 2^16, 2^18, 2^20 and 2^22 nonces that are never called: %d, %d, %d, %d" % tuple(own), own[-1] >= 62 and own[0] < own[2])
        check("control, triangular pads: %d, %d, %d, %d" % tuple(fixed), all(20 <= x <= 44 for x in fixed))

        print("3. A public Gram matrix with free pads, J = 16")
        reach = lambda b: 16 * b * sqrt(2) * np.exp(lgamma(8.5) - lgamma(8))
        check("sixteen cheaters can add %.1f in the mean to one challenge, whose cap is %.1f; at B = 0.184, %.1f against %.1f" % (reach(B), tau[0], reach(.184), caps(.184 * sqrt(T), 16)[0]), reach(B) > tau[0] + 2)
        th = np.linspace(-6, 6, 2001) * B
        weight = np.exp(-th * th / (2 * B * B)) * -np.expm1(th + OVER - WINDOW)
        kept = 1 - (weight * th).sum() / weight.sum() / B ** 2      # the share of c times the piece that a release keeps, from public values
        free, fixed = run(pool, "free pads", 16, 3, 256, 2 ** 12), run(pool, "triangular", 16, 4, 256, 2 ** 16)
        check("free pads: " + line(free), free["lean"] > 50 and free["cos"] > .7)
        check("control, triangular pads: " + line(fixed), fixed["lost"] == 0 and abs(fixed["lean"]) < 3 and abs(fixed["cos"]) < .08)
        for each in (2 ** 11, 2 ** 13, 2 ** 15):
            r = run(pool, "free pads", 16, 5, 4096, each)
            got = np.rint(r["guess"] / kept).astype(np.int64)
            right, won = int((got == PIECES[0, 5:]).sum()), forges(got + PIECES[1:T, 5:].sum(0))
            check("2^%.1f releases: %d of 1,536 rounded values of the second part are right, %s" % (log2(r["m"]), right, "and the stock verifier takes a forgery" if won else "so rounding alone gives no key"), won == (each == 2 ** 15))
    print("%d of %d checks hold" % (sum(good), len(good)))
    sys.exit(0 if all(good) else 1)
