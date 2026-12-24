"""Glaze with one honest signer beside T - 1 cheaters, at the sizes of a row of proofs/glaze.md, for plays that read the key from releases.

Real: the rest (at N = T) and its key check, kappa, pad, score, window, integer nonces, the cells of the commitment, the first part of
the response, the public key with its low part t0 (public in specs/glaze.md, section 8), and the verifier of the package cryptography.
Ideal: a latent is standard normal (toss and shells), a nonce is a rounded normal vector, kappa is not rounded, a challenge is
uniform among the admissible ones, a proved score of a cheater is an honest draw, and a proof holds exactly for a true score.
Attempts are not grouped in blocks, so the counts of attempts are a little low. At N = T the rest is the share. At N > T the rest
is a normal vector of its variance, drawn apart from the share, and the cheaters get share less rest, as the proof hands it to them; run() also works without it.
The cheaters take their own shares, pads and masks out of each opened sum, so they see the honest cells, the honest score plus
the coin, and the honest response. A score reads the latent along one direction only. So most plays draw this coordinate
first and the other ones when an attempt is answered, which gives the same distribution.
"""
import hashlib
import multiprocessing

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa
from scipy.fft import fft, ifft
from scipy.special import ndtr

import _mldsa65 as m

Q, N, WINDOW = m.Q, 256, 3.5
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)
roots = lambda x: ifft((x[..., :128] + 1j * x[..., 128:]) * TWIST, norm="forward")  # one root of each conjugate pair
inner = lambda a, b: (a * b.conj()).real.sum(-1) / 128
normal = lambda rng, *shape: rng.standard_normal((*shape, 128, 2)).view(complex)[..., 0] * 128**0.5  # a standard normal polynomial, at the roots


def back(v):
    a = fft(v, norm="forward") / TWIST
    return np.concatenate([a.real, a.imag], -1)


def exact(v):
    """The integer polynomial with these values at the roots."""
    a = back(v)
    r = np.rint(a)
    assert np.abs(a - r).max() < 0.25
    return r.astype(np.int64)


class Row:
    """A row of Tables 3, 3b or 3e: format, signers, variance of a rest over rho^2, deviations, B, level and cells."""

    def __init__(s, form, T, spread, dev, B, level, cells):
        s.K, s.L, s.tau, s.beta, s.omega, s.hash, s.bound, smooth, rho, s.verifier = {
            65: (6, 5, 49, 196, 55, 48, 44.76, 1183, (7.2, 1.475), mldsa.MLDSA65PublicKey),
            87: (8, 7, 60, 120, 75, 64, 54.9, 941, (1.0, 0.663), mldsa.MLDSA87PublicKey)}[form]
        s.T, s.spread, s.B, s.level, s.cell = T, spread, B, level, (Q - 1) // cells
        s.rho = np.repeat(rho, [s.L, s.K])[:, None]
        s.V = np.repeat([dev[0]**2 / T, dev[1]**2 / T - s.cell**2 / 12], [s.L, s.K])[:, None]
        s.reserve = max(1200**2 / (s.V[-1, 0] - 256), 32 * smooth**2 / (s.V[0, 0] - 256))
        s.noise = dev[1] / T**0.5

    def piece(s, rng, times=1.0):
        """A discrete Gaussian on the integers, of variance parameter times * rho^2."""
        out = []
        for rho in s.rho[:, 0] * times**0.5:
            x = np.arange(-int(14 * rho) - 1, int(14 * rho) + 2)
            p = np.exp(-x * x / (2 * rho * rho))
            out.append(rng.choice(x, N, p=p / p.sum()))
        return np.array(out)

    def ball(s, ct):
        stream, c = hashlib.shake_256(ct).digest(600), np.zeros(N, dtype=np.int64)
        signs, at = int.from_bytes(stream[:8], "little"), 8
        for i in range(N - s.tau, N):
            while stream[at] > i:
                at += 1
            c[i], c[stream[at]] = c[stream[at]], 1 - 2 * (signs & 1)
            signs, at = signs >> 1, at + 1
        return c

    def challenges(s, rng, count):
        """Admissible challenges, at the roots."""
        out = []
        while sum(map(len, out)) < count:
            c = np.zeros((4000, N))
            np.put_along_axis(c, rng.random((4000, N)).argsort(1)[:, :s.tau], rng.choice([-1.0, 1.0], (4000, s.tau)), 1)
            c = roots(c)
            out.append(c[((abs(c)**2 - s.tau)**2).mean(1) <= s.bound**2])
        return np.concatenate(out)[:count]


class Public:
    """What everyone has: the matrix, the image of the key and the public key."""

    def __init__(s, row, rng, key):
        s.row, rho = row, rng.bytes(32)
        s.A = np.zeros((row.K, row.L, N), dtype=np.int64)
        for r in range(row.K):
            for c in range(row.L):
                b = np.frombuffer(hashlib.shake_128(rho + bytes([c, r])).digest(1008), dtype=np.uint8).astype(np.int64)
                v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
                s.A[r, c] = v[v < Q][:N]
        s.roots = np.ascontiguousarray(roots(m.centre(m.intt(s.A))).transpose(2, 0, 1))
        s.t = s.image(key)
        s.pk = rho + m.pack(m.power2round(s.t)[0], 10)
        s.pool, s.turns = row.challenges(rng, 20000), roots(np.eye(N))

    def image(s, v): return (m.apply(s.A, v[:s.row.L]) + v[s.row.L:]) % Q
    def times(s, y): return (s.roots @ roots(y).transpose(2, 1, 0)).transpose(2, 1, 0)  # A y at the roots, for many y
    def challenge(s, rng, n): return s.pool[rng.integers(len(s.pool), size=n)] * s.turns[rng.integers(N, size=n)]


class Signer:
    """The honest signer. It answers with its share and tests its rest. With flat, kappa is one public number."""

    def __init__(s, row, rng, flat=None):
        s.row = row
        while True:
            s.share = row.piece(rng, 1.0 if row.spread == 1 else 13.63)
            s.rest = s.share if row.spread == 1 else rng.standard_normal(s.share.shape) * row.rho * row.spread**0.5
            s.x = roots(s.rest)
            gamma = (abs(s.x)**2 / (row.V - 256)).sum(0)
            s.kappa = np.sqrt(gamma / (1 - row.reserve))
            check = lambda f: row.tau * f.mean() + row.bound * f.std()
            if flat and s.kappa.max() <= flat:
                s.kappa = np.full(128, flat)
                break
            if not flat and check(s.kappa**2) <= row.B**2 and check(gamma) <= row.B**2 - 0.016**2:
                break
        s.pull = 1 / s.kappa**2 / (1 + np.sqrt(1 - (abs(s.x)**2 / row.V).sum(0) / s.kappa**2))

    def scores(s, rng, n):
        """The coordinate of each latent along k, and the score."""
        u = rng.standard_normal(n)
        return u, -s.row.B * u - s.row.B**2 / 2

    def latent(s, rng, u, c):
        """A standard normal latent of 257 values whose coordinate along k = (kappa c, pad) is u, less its last value."""
        k = s.kappa * c
        g, pad = normal(rng, len(u)), np.sqrt(s.row.B**2 - inner(k, k))
        along = (inner(k, g) + pad * rng.standard_normal(len(u))) / s.row.B
        return g + ((u - along) / s.row.B)[:, None] * k

    def filling(s, rng, n):
        """Covariance Sigma - X kappa^-2 X^T, at the roots."""
        f = normal(rng, n, len(s.x)) * np.sqrt(s.row.V)
        return f - s.x * (s.pull * (s.x.conj() * f / s.row.V).sum(1))[:, None]

    def nonce(s, rng, g): return np.rint(back(s.filling(rng, len(g)) + s.x * (g / s.kappa)[:, None])).astype(np.int64)

    def messages(s, public, y, c):
        """The cells of the commitment, and the first part of the response."""
        L = s.row.L
        cells = (exact(public.times(y[:, :L])) + y[:, L:]) % Q // s.row.cell
        return cells, y[:, :L] + exact(roots(s.share[:L]) * c[:, None])


class World:
    def __init__(s, row, seed, flat=None):
        rng = np.random.default_rng(seed)
        s.row, s.signer = row, Signer(row, rng, flat)
        s.pieces = sum(row.piece(rng) for _ in range(row.T - 1))  # the cheaters' part of the key
        s.public = Public(row, rng, s.signer.share + s.pieces)
        s.image = m.centre(s.public.t - s.public.image(s.pieces))  # the image of the honest share, from public values
        s.known = s.signer.share - s.signer.rest  # zero at N = T

    def second_part(s, c, cells, z1):
        """The cheaters' step: y2 + c times the second part of the share, under the rounding of the cells, at the roots."""
        z2 = m.centre(cells * s.row.cell + s.row.cell // 2 - exact(s.public.times(z1) - roots(s.image) * c[:, None]))
        return roots(z2)

    def forged(s, x2):
        """The cheaters round the second part, solve for the first from all rows but one, and sign a message that nobody approved."""
        row, rng, message = s.row, np.random.default_rng(1), b"never approved"
        s2, t1 = np.rint(x2 + s.known[row.L:]).astype(np.int64), m.power2round(s.public.t)[0]
        mu = m.message_hash(s.public.pk, message)
        for out in range(row.K):
            rows = [r for r in range(row.K) if r != out]
            y = m.ntt(s.image[rows] - s2[rows])
            s1 = m.centre(m.intt(np.array([m.solve(s.public.A[rows, :, i], y[:, i])[0] for i in range(N)]).T)) + s.pieces[:row.L]
            for _ in range(200 if np.abs(s1).max() < 500 else 0):
                y = rng.integers(-m.GAMMA1 // 2, m.GAMMA1 // 2, (row.L, N))
                w1 = m.high(m.apply(s.public.A, y))
                ct = m.shake256(mu + m.pack(w1, 4), row.hash)
                c = row.ball(ct)
                z = y + m.zmul(c, s1)
                v = (m.apply(s.public.A, z) - m.mul(c, t1 << m.D)) % Q
                h = (m.high(v) != w1).astype(np.int64)
                if h.sum() > row.omega or (m.use_hint(h, v) != w1).any():
                    continue
                places = np.concatenate([np.flatnonzero(p) for p in h]).tolist()
                hint = bytes(places + [0] * (row.omega - len(places)) + np.cumsum(h.sum(1)).tolist())
                try:
                    row.verifier.from_public_bytes(s.public.pk).verify(ct + m.pack(m.GAMMA1 - z, 20) + hint, message)
                    return True
                except InvalidSignature:
                    return False
        return False


def cut_mean(mean, dev, low, high):
    """The mean of a normal value within [low, high]."""
    a, b = (low - mean) / dev, (high - mean) / dev
    mass = np.where(a > 0, ndtr(-a) - ndtr(-b), ndtr(b) - ndtr(a))
    return mean + dev * (np.exp(-a * a / 2) - np.exp(-b * b / 2)) / (2 * np.pi)**0.5 / np.maximum(mass, 1e-300)


def lean(row, mean):
    """If the view gives the honest score this mean, the response has the mean lean * c x. A sound test gives the mean B^2 / 2."""
    return 0.5 - mean / row.B**2


_job = None


def _part(i):
    world, play, seed, count = _job
    rng, top, bottom, attempts, done = np.random.default_rng([seed, i]), 0, 0, 0, 0
    for spent, c, r, cells, z1 in play(world, rng, count):
        z2, both = world.second_part(c, cells, z1), np.stack([r, c])
        top, bottom = top + np.einsum("anr,nkr->akr", both.conj(), z2), bottom + np.einsum("anr,bnr->abr", both.conj(), both)
        attempts, done = attempts + spent, done + len(c)
    return top, bottom, attempts, done


def run(world, play, count, seed, parts=16, given=True):
    """Runs a play until count attempts are answered. A play yields the attempts spent, challenges, the polynomial r that the cheaters
    form from their view, and the messages. Gives the estimates of x2 by regression on r and on c, attempts and releases.
    If share less rest is not given, one regression on r and c together gives the estimates of x2 and of this difference."""
    global _job
    _job = world, play, seed, -(-count // parts)
    with multiprocessing.get_context("fork").Pool(4) as pool:
        top, bottom, attempts, done = map(sum, zip(*pool.map(_part, range(parts), 1)))
    if not given:
        both = np.linalg.solve(bottom.transpose(2, 0, 1), top.transpose(2, 0, 1)).transpose(1, 2, 0)
        return back(both[0]), back(both[1]), attempts, done
    top = top - bottom[:, 1, None] * roots(world.known[world.row.L:])
    return back(top[0] / bottom[0, 0]), back(top[1] / bottom[1, 1]), attempts, done


def answers(world, rng, count, batch):
    """For plays on scores: batch() gives the attempts spent, the coordinates u of the answered attempts and the cheaters' weights."""
    while count > 0:
        spent, u, weight = batch()
        if len(u) > count:
            spent, u, weight = spent * count // len(u), u[:count], weight[:count]
        count -= len(u)
        for at in range(0, len(u), 400):
            c = world.public.challenge(rng, len(u[at:at + 400]))
            y = world.signer.nonce(rng, world.signer.latent(rng, u[at:at + 400], c))
            yield spent if at == 0 else 0, c, weight[at:at + 400, None] * c, *world.signer.messages(world.public, y, c)


def show(kind, text, world, play, count, leak, seed=7):
    """One line for a play. An event must forge and all others must not. With leak, the estimate must hold a share of x2 at five standard
    errors or more. With none, the share must lie under one half and within 3.5 errors of 0.
    Gives the error, and the judge's figures for the regression on c alone."""
    estimate, plain, attempts, done = run(world, play, count, seed)
    error, share, within = judge(world, estimate)
    seen = "leak" if share > 5 * within else "no leak" if abs(share) < min(0.5, 3.5 * within) else "open"
    m.report(kind, f"{text}, {done} releases in 2^{np.log2(attempts):.1f} attempts: error {error:.3f}, share of the second part {round(share, 2) + 0:.2f} +- {within:.2f}, {seen}",
             world.forged(estimate), ("forged", "not forged"))
    assert seen == ("leak" if leak else "no leak")
    return error, judge(world, plain)


def judge(world, estimate):
    """The error of an estimate of x2, and the share of x2 that it holds, with its standard error."""
    x2 = world.signer.rest[world.row.L:]
    share = (estimate * x2).sum() / (x2 * x2).sum()
    return (estimate - x2).std(), share, (estimate - share * x2).std() / (x2 * x2).sum()**0.5
