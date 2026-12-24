"""Glaze on a lasting engine key: from coins that show, or a Check that passes false values, to the signing key
(proofs/glaze-lasting-pool.md, section 9; specs/glaze-joined.md, row 207: 5 of 5, ML-DSA-87, centred row, widened score).

Run: python3 attacks-glaze-lasting-known-coins.py   (about four minutes on four cores)
A response has the mean c times the share times a factor that depends on the score. The engine key gives the value u of each coin,
and so E and the score. Four cheaters read the score and response of the honest party, and a reader with no share reads the sums
over all five. Scores may come before the last opening, so if false openings pass Check, the coordinator moves this opening for
attempts whose honest score plus E is low. Least squares give the second part, with an error that falls as the root of the summed
squares of the factors, and t gives the first part. At N > T a party tests on a rest, and share less rest enters with the factor 1.
No such key is played, and the last lines scale the measured error of a mean to three rows (142 and 147: specs/glaze-groups.md).
Real: a dealt key under the key check, shares of u, the opened value E - u and scores modulo P, the comb, the window, the widened
latent, the integer nonce on three widths, its image modulo q, cells of 11 bits, the response, and the verifier of the package
cryptography.
Ideal: the play starts where the engine key or the digits of a verifier's columns are known, so u is handed over and a flag lets
false openings pass. Otherwise Check passes true openings only. Coins are true, pools have no cap and no groups, and cheaters prove true scores. The key
check runs in real numbers. Normal values stand for shells, radius and rotation, and rounded ones for the samplers of a nonce.
A challenge is a listed admissible one times a monomial, with no steering. Pads, masks and the modulus of responses are left out,
and the last cell also holds q - 1, where the specification draws again. The score reads one coordinate of the latent and its length, so the rest of the latent, the
challenge and the nonce are drawn at Answer.
"""
import hashlib
import importlib
import sys
from functools import partial
from math import log, log2
from multiprocessing import Pool
from pathlib import Path

import numba
import numpy as np
from scipy import stats

from _glaze_signer import COMB, P, TURNS, UNIT, _reduce, back, centre, inner, intt, ntt, report, roots, times
from _mldsa65 import solve

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rime"))
ml, steer = importlib.import_module("_mldsa"), importlib.import_module("_steer")
PS, Q, T, BLOCK, CHAIN, CELL, WIDTHS = ml.SETS[87], ml.Q, 5, 2, 8, 4092, (1.0, 0.663)
K, L, TAU, SPREAD = PS.k, PS.l, PS.tau, 54.9
S = 6 * 2**21 / (13 * log(2))
B, WIDE, LEVEL, WINDOW = 43930 / S, 2**21 * UNIT * 129, round(0.647 / UNIT), round(3.5 / UNIT)
CONST = 257 * log(1 + WIDE) / 2 - B * B / (1 + WIDE) / 2
SHOWN = np.array([45000] + [23500] * 7)**2 / T
VAR0 = np.r_[[95000**2 / T] * L, SHOWN - CELL**2 / 12][:, None] - 256
score = lambda g, rest: B * g - WIDE * (g * g + rest) / 2 + CONST


def checked(x):
    """kappa at the roots, on the scale of the score, and phi, if the rest passes the key check."""
    gamma, root = (abs(roots(x))**2 / VAR0).sum(0), (1 + WIDE)**0.5
    target = S * root * np.maximum(np.sqrt(gamma / (1 - max(1200**2 / VAR0[-1, 0], 32 * 941**2 / VAR0[0, 0]))), 2**-10)
    k = np.rint(back(target + 0j))
    k[1:128] = np.clip(k[1:128], -364, 364)
    k[128], k[129:] = 0, -k[127:0:-1]
    k[0] += np.ceil((target - roots(k).real).max()) + 1
    kappa = roots(k).real / S
    ok = abs(k[0]) <= 29524 and TAU * (kappa**2).mean() + SPREAD * (kappa**2).std() <= B * B
    ok = ok and TAU * gamma.mean() + SPREAD * gamma.std() <= (B * B - 0.0163**2) / root**2
    return (kappa, (1 - np.sqrt(1 - gamma * (root / kappa)**2)) / gamma) if ok else None


def deal(rng):
    values, pieces = np.arange(-14, 15), []
    while len(pieces) < T:
        x = np.concatenate([rng.choice(values, (n, 256), p=(m := np.exp(-values**2 / (2 * w * w))) / m.sum()) for n, w in zip((L, K), WIDTHS)])
        pieces += [x] if checked(x) else []
    rho = rng.bytes(32)
    a = ml.expand_a(PS, rho)
    t = (times(a, sum(pieces)[None, :L])[0] + sum(pieces)[L:]) % Q
    return pieces, a, t, ml.pk_encode(rho, ml.power2round(t.ravel())[0])


def admissible(rng, tries=2**14):
    c = np.array([ml.sample_in_ball(PS, rng.bytes(64)) for _ in range(tries)])
    return c[np.rint(((abs(roots(c))**2 - TAU)**2).mean(1)) <= SPREAD**2]


PIECES, A, PUBLIC_T, PK = deal(np.random.default_rng(207))
LIST = admissible(np.random.default_rng(1))


def lacking(count):
    """The pieces of all parties but the first count ones, and the image of the pieces that are left."""
    held = sum(PIECES[count:], 0 * PIECES[0])
    return held, (PUBLIC_T - times(A, held[None, :L])[0] - held[L:]) % Q


class Signer:
    """An honest party. Arrays run over blocks and attempts."""

    def __init__(self, i, rng, blocks, false_passes=False):
        self.x, self.rng, self.false_passes, (self.kappa, self.phi) = roots(PIECES[i]), rng, false_passes, checked(PIECES[i])
        self.share = rng.integers(P, size=(blocks, BLOCK))
        self.g, self.rest = rng.standard_normal(self.share.shape), rng.chisquare(256, self.share.shape)

    def scores(self):
        dither = 2.0**-14 * self.rng.standard_normal(self.g.shape) - 2.0**-29
        self.sent = (self.share + np.rint((score(self.g, self.rest) + dither) / UNIT).astype(np.int64)) % P
        return self.sent

    def call(self, block, k, opened, true, others):
        """The window on the opened value and all scores, and Check on the opened value. It gives the calls that pass."""
        inside = (opened + others + self.sent[block, k] - LEVEL) % P < WINDOW
        return inside & (self.false_passes | (opened == true))

    def answer(self, block, k, c):
        """Cells and response, for challenges at the roots."""
        kc, g = self.kappa * c, self.rng.standard_normal((len(c), 257))
        last, g0 = np.sqrt(B * B - inner(kc, kc)), roots(g[:, :256])
        along = (inner(kc, g0) + last * g[:, 256]) / B**2
        g0, g1 = g0 - kc * along[:, None], g[:, 256] - last * along
        g0 = g0 * np.sqrt(self.rest[block, k] / (inner(g0, g0) + g1 * g1))[:, None] - kc * (self.g[block, k] / B)[:, None]
        n0 = np.rint(self.rng.standard_normal((len(c), L + K, 256)) * np.sqrt(VAR0))
        pull = (1 + WIDE) * g0 / self.kappa - self.phi * (self.x.conj() * roots(n0) / VAR0).sum(1)
        y = np.rint(n0 + back(self.x * pull[:, None]) + 16 * self.rng.standard_normal(n0.shape)).astype(np.int64)
        image = (times(A, y[:, :L]) + y[:, L:]) % Q
        return np.minimum(image // CELL, 2047), y[:, :L] + np.rint(back(self.x[:L] * c[:, None])).astype(np.int64)


# The factor 1 - (1 + t) E[g | view] / B, on a grid of scores: for one score, for a sum of five, and for a score plus E.
STEP, LOW, BINS = 2.0**-11, -1.0, 2**14
_g, _rest = np.linspace(-8, 8, 3201)[:, None], stats.chi2.ppf((np.arange(2000) + 0.5) / 2000, 256)
_at = np.rint((score(_g, _rest) - LOW) / STEP).astype(int).ravel()
MASS, LEAN = (np.bincount(_at, (w * stats.norm.pdf(_g) + 0 * _rest).ravel(), BINS) for w in (1, _g))
_coin = np.bincount(np.rint((np.arange(CHAIN)[:, None] * log(2) + COMB * UNIT) / STEP).astype(int).ravel(), np.repeat(2.0**-np.arange(CHAIN), 128), BINS)
_four = np.convolve(np.convolve(MASS[:4096], MASS[:4096]), np.convolve(MASS[:4096], MASS[:4096]))
ratio = lambda other: 1 - (1 + WIDE) / B * np.convolve(LEAN, other) / np.maximum(np.convolve(MASS, other), 1e-300)
ONE, WITH_COIN, FIVE = ratio([1.0]), ratio(_coin), ratio(_four)
factor = lambda table, units, count=1: np.interp((centre(units, P) * UNIT - count * LOW) / STEP, np.arange(len(table)), table)


def pool(seed, view, blocks, under=None, false_passes=False):
    """Blocks up to the responses. view names what the adversary holds. With under it calls the attempt of least honest
    score plus E if this lies under the bound, among all attempts for a negative bound and else among passes. The factors are read as for the bound -0.03."""
    rng, honest = np.random.default_rng([seed, 9]), range(T if view == "outsider" else 1)
    good = [Signer(i, np.random.default_rng([seed, i]), blocks, false_passes) for i in honest]
    shape = (blocks, BLOCK)
    shares = rng.integers(P, size=shape) * (len(good) < T)
    own = sum(np.rint(score(rng.standard_normal(shape), rng.chisquare(256, shape)) / UNIT).astype(np.int64) for _ in range(T - len(good)))
    ones = rng.geometric(0.5, shape) - 1
    coin = (np.where(ones < CHAIN, ones * 3 * 2**37, LEVEL + WINDOW // 2 + P // 2) + COMB[rng.integers(128, size=shape)]) % P
    u = (shares + sum(x.share for x in good)) % P
    true, sent = (coin - u) % P, [x.scores() for x in good]
    total = (sum(sent) + shares + own) % P
    v = (true + total) % P
    seen = centre(v - own, P)                                     # honest scores plus E, which the messages give
    fits = (v - LEVEL) % P < WINDOW
    if under is None:
        k, block = fits.argmax(1), np.flatnonzero(fits.any(1))
    else:
        rank = np.where((fits | (under < 0)) & (seen * UNIT > -1), seen, P)
        k, block = rank.argmin(1), np.flatnonzero(rank.min(1) * UNIT <= under)
    k = k[block]
    opened = np.where(fits[block, k], true[block, k], LEVEL - total[block, k]) % P
    ok = np.all([x.call(block, k, opened, true[block, k], total[block, k] - s[block, k]) for x, s in zip(good, sent)], 0)
    block, k = block[ok], k[ok]
    by_key = (total - own - u)[block, k]                          # the engine key opens u
    gain = {"key": lambda: factor(ONE, by_key), "outsider": lambda: factor(FIVE, by_key, T), "low": lambda: factor(WITH_COIN, seen[block, k] - round((under + 0.03) / UNIT)),
            "no key": lambda: factor(WITH_COIN, seen[block, k])}[view]()
    wider, sums = np.concatenate([A, ntt(lacking(len(good))[1])[:, None]], 1), np.zeros((2, K + 1, 128), complex)
    for part in (slice(a, a + 250) for a in range(0, len(k), 250)):
        c = roots(LIST[rng.integers(len(LIST), size=len(k[part]))]) * TURNS[rng.integers(512, size=len(k[part]))]
        cells, z = (sum(x) for x in zip(*[s.answer(block[part], k[part], c) for s in good]))
        near = times(wider, np.concatenate([z, -np.rint(back(c)).astype(np.int64)[:, None]], 1))
        second = roots(centre(cells * CELL + len(good) * CELL // 2 - near))
        for row, r in zip(sums, (gain[part, None] * c, c)):
            row += np.r_[(second * r.conj()[:, None]).sum(0), (abs(r)**2).sum(0)[None]]
    return sums, np.array([blocks * BLOCK, len(k), (~fits[block, k]).sum(), len(ok) - ok.sum(), (gain**2).sum()])


@numba.njit
def errors(g, s):
    """At most two errors of one step, whose columns of g add up to s."""
    for j in range(-1, g.shape[1]):
        for k in range(j, g.shape[1]):
            for a in (-1, 1):
                for b in (-1, 1):
                    i = 0
                    while i < len(s) and (s[i] - a * g[i, j] * (j >= 0) - b * g[i, k] * (k >= 0)) % 8380417 == 0:
                        i += 1
                    if i == len(s):
                        return j, a, k, b
    return -1, 0, -1, 0


def first_part(found, error, image, pieces=1, free=250):
    """The first part from an estimate of the second one. The 256 equations that t leaves on the second part fix the least sure values."""
    values = np.arange(-9, 10)
    weight = np.exp(-values**2 / (2 * pieces * WIDTHS[1]**2) - (found[..., None] - values)**2 / (2 * error[:, None, None]**2))
    guess, order = values[weight.argmax(-1)], np.argsort((weight.max(-1) / np.maximum(weight.sum(-1), 1e-300)).ravel(), kind="stable")
    kernel = np.array([np.r_[solve(A[:L, :, z].T, A[L, :, z])[0], Q - 1] for z in range(256)])
    h = (kernel[:, :, None] * ntt(np.eye(256, dtype=np.int64)).T[:, None] % Q).reshape(256, -1)
    m = _reduce(np.ascontiguousarray(np.c_[h[:, order], (kernel.T * ntt(image - guess) % Q).sum(0) % Q]), free)
    j, a, k, b = errors(m[free:, free:-1], m[free:, -1])
    rest = np.zeros(K * 256 - free, np.int64)
    rest[max(j, 0)] += a * (j >= 0)
    rest[max(k, 0)] += b * (k >= 0)
    guess = guess.ravel()
    guess[order] += np.r_[centre(m[:free, -1] - m[:free, free:-1] @ rest), rest]
    left = ntt(image - guess.reshape(K, 256))
    return centre(intt(np.array([solve(A[:L, :, z], left[:L, z])[0] for z in range(256)]).T))


def forges(s1, message=b"never approved"):
    """Signs from s1 and the public key alone."""
    rng, mu, t1 = np.random.default_rng(0), ml.message_hash(PK, b"", message), ml.power2round(PUBLIC_T.ravel())[0]
    for _ in range(300 * (abs(s1).max() < 5000)):
        y = rng.integers(-PS.gamma1 + 1, PS.gamma1 + 1, PS.n1) // 2
        w1 = ml.decompose(PS, ml.mat_vec(A, y, ml.ZETAS))[0]
        c = ml.sample_in_ball(PS, tilde := hashlib.shake_256(mu + ml.w1_encode(PS, w1)).digest(PS.ctilde))
        if sig := steer.combine(PS, A, t1, w1, tilde, c, y + ml.times(c, s1.ravel())):
            return ml.stock_verify(PS, PK, b"", message, sig)
    return False


def attack(text, stages, **how):
    """Each stage gives a count of parts and the kind of its line. It returns the last counts and both errors on the seven narrow polynomials."""
    with Pool(4) as workers:
        parts = workers.map(partial(pool, **how), range(stages[-1][0]), 1)
    many = T if how["view"] == "outsider" else 1
    true, (held, image) = sum(PIECES[:many])[L:], lacking(many)
    for count, kind in stages:
        sums, (attempts, releases, off, refused, square) = (sum(x) for x in zip(*parts[:count]))
        line = f"{text}: {attempts:.0f} attempts, {releases:.0f} releases, {off:.0f} outside the window, {refused:.0f} calls refused"
        found, mean = (back(x[:K] / np.maximum(x[K].real, 1e-300)) for x in sums)
        rule = np.sqrt(many * SHOWN / TAU / max(square, 1))
        if how["view"] == "no key":
            line += f"; the factors have the mean square {square / releases:.3f}, the rounding of their table"
        elif releases:
            slope = (found * true)[1:].sum() / (true * true)[1:].sum()
            line += f"; slope {slope:.2f}, error {(found - true)[1:].std():.2f} ({rule[1]:.2f} by the rule)"
        report(kind, line, forges(first_part(found, rule, image, many) + held[:L]), ("forged", "not forged"))
    return releases, (found - true)[1:].std(), mean[1:].std()


if __name__ == "__main__":
    n, _, mean = attack("engine key, four cheaters, honest releases", ((8, "scaled"), (24, "event")), view="key", blocks=4000)
    attack("the same releases with no engine key", ((24, "control"),), view="no key", blocks=4000)
    attack("false openings pass, score plus E under -0.03", ((4, "scaled"), (16, "event")), view="low", blocks=200000, under=-0.03, false_passes=True)
    attack("the same calls under Check", ((16, "control"),), view="low", blocks=200000, under=-0.03)
    attack("under Check, passes with score plus E under 0.6, factors read as under -0.03", ((16, "control"),), view="low", blocks=200000, under=0.6)
    m, wide, _ = attack("engine key and recordings, no share", ((20, "scaled"), (80, "scaled")), view="outsider", blocks=5000)
    for error in (0.16, 0.22):
        spread = error * np.sqrt(SHOWN / SHOWN[1])
        signs = forges(first_part(sum(PIECES)[L:] + spread[:, None] * np.random.default_rng(3).standard_normal((K, 256)), spread, PUBLIC_T, T))
        assert signs == (error < 0.2)
        print(f"decoder | on the true second part with normal errors of {error} it {'finds' if signs else 'misses'} the key")
    print(f"scaled  | with no share the error 0.16 takes 2^{log2(m * (wide / 0.16)**2):.1f} releases")
    print(f"rule    | the mean of the responses has the error {mean:.1f} after {n:.0f} releases, {(SHOWN[1] / TAU / n)**0.5:.1f} by the rule")
    for row, t, dev, tau in ((142, 17, 25500, 60), (147, 13, 24500, 60), (211, 7, 27000, 49)):
        count = log2(n * (mean / 0.16)**2 * dev**2 / t / tau * TAU / SHOWN[1])
        print(f"scaled  | row {row}: this error reaches 0.16 after 2^{count:.1f} releases beside {t - 1} cheaters, and about 2^{count + log2(t):.0f} with no share")
