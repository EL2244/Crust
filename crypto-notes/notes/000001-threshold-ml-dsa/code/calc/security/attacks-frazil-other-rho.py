"""Frazil: releases under another rho give the key.

Run: python3 attacks-frazil-other-rho.py
Models: the vectors u c d + e modulo q, d = (A' - A) s1, that the crate shows when holders load another rho under the same
kid (code/experiments/attacks-frazil, plays/duties-other-rho.out). Ideal: e is normal with the deviation measured there,
and challenges are uniform. At 5 of 6 each piece of the narrow part is one polynomial, and one preparer that does not
sign gives the factors u below in turn. If all holders load it, u = 1, and the play is scaled by a smaller e.
The adversary solves a c + b c' = 1 in small integers for a first estimate, improves it by least squares, rounds and solves.
Each release takes an approved list, which gives no signature.
Control: the true rho at all holders (u = 0). A further line leaves the first estimate out.
"""
import math
from multiprocessing import get_context

from _mldsa65 import *
from _shorten import shorten

SIGMA, ONE, ALL, STEP = 18400, (50, 20, 10, 5, 2, 0), (1,) * 6, 1 << 12
TWIST = np.exp(1j * np.pi * np.arange(N // 2) / N)


def fft(a):
    """Values at half of the roots of X^256 + 1."""
    return np.fft.fft((a[..., :128] + 1j * a[..., 128:]) * TWIST)


def ifft(x):
    v = np.fft.ifft(x) / TWIST
    return np.concatenate([v.real, v.imag], -1)


def times(c, v):
    """c v over the integers, for transformed c and v under q."""
    return np.rint(ifft(c * v)).astype(np.int64)


# a f + b g = 1 over the integers, by norms into the subrings and reduction on the way back.
def big(a, b):
    n, bits = len(a), max(map(abs, a)).bit_length() + max(map(abs, b)).bit_length() + len(a).bit_length() + 2
    x = sum(v << bits * i for i, v in enumerate(a)) * sum(v << bits * i for i, v in enumerate(b))
    x += sum(1 << bits * (i + 1) - 1 for i in range(2 * n))
    out = [(x >> bits * i & (1 << bits) - 1) - (1 << bits - 1) for i in range(2 * n)]
    return [out[i] - out[i + n] for i in range(n)]


def bezout(f, g):
    n = len(f)
    if n == 1:
        if math.gcd(f[0], g[0]) != 1:
            raise ValueError
        a = pow(f[0], -1, abs(g[0])) if abs(g[0]) > 1 else 0
        return [a], [(1 - a * f[0]) // g[0]]
    flip = lambda v: [x if i % 2 == 0 else -x for i, x in enumerate(v)]
    a, b = bezout(big(f, flip(f))[::2], big(g, flip(g))[::2])
    a, b = (big([x for y in v for x in (y, 0)], flip(w)) for v, w in ((a, f), (b, g)))
    whole = lambda v: np.array(v, dtype=object)
    a, b = shorten(whole(a), whole(b), whole(g), -whole(f), lambda u, v: whole(big(u, v)))
    return list(a), list(b)


class Group:
    """The honest side. releases gives challenges with the vectors that they show, on attempts whose index is turn."""

    def __init__(self, rng, shown, sigma):
        self.rng, self.key, self.shown, self.sigma, self.count = rng, Key(rng), np.array(shown), sigma, 0
        self.gap = (expand_a(rng.bytes(32)) - self.key.A) % Q
        self.d = apply(self.gap, self.key.s1)

    def releases(self, count, turn):
        c = np.zeros((count, N))
        at = self.rng.random((count, N)).argpartition(TAU, 1)[:, :TAU]
        np.put_along_axis(c, at, 1.0 - 2 * self.rng.integers(0, 2, (count, TAU)), 1)
        e = np.rint(self.rng.normal(0, self.sigma, (count, K, N))).astype(np.int64)
        self.count += count
        return c, (times(fft(c)[:, None], fft(np.roll(self.shown, turn)[:, None] * self.d % Q)) + e) % Q


def refine(c, seen, guess):
    """One step of least squares on seen = c guess + e."""
    x = fft(c)[:, None]
    r = fft(centre(seen - times(x, fft(guess))))
    return (guess + np.rint(ifft((x.conj() * r).sum(0) / (abs(x) ** 2).sum(0))).astype(np.int64)) % Q


def first(group, turn, pairs):
    """u d for the factors of this turn."""
    found = []
    while len(found) < pairs:
        c, seen = group.releases(2, turn)
        try:
            a, b = bezout(*c.astype(int).tolist())
        except ValueError:
            continue
        found.append((mul(np.array(a), seen[0]) + mul(np.array(b), seen[1])) % Q)
    guess = (found[0] + np.rint(centre(np.array(found) - found[0]).mean(0)).astype(np.int64)) % Q if pairs else np.zeros((K, N), int)
    c, seen = group.releases(512, turn)
    for _ in range(12):
        guess = refine(c, seen, guess)
    return guess


def key_from(group, d, rng):
    """Whether five polynomials of d give a key that signs."""
    for out in range(K):
        rows = [r for r in range(K) if r != out]
        m = np.concatenate([group.gap[rows], ntt(d[rows])[:, None]], 1)
        for i in range(L):
            m[i] = m[i] * inverse(m[i, i]) % Q
            for j in range(L):
                if j != i:
                    m[j] = (m[j] - m[j, i] * m[i]) % Q
        s = centre(intt(m[:, L]))
        if np.abs(s).max() <= ETA:
            return forges(group.key.pk, s, rng)
    return False


def play(seed, shown, taken, sigma, cap, pairs=8):
    """The releases after which the key shows, or None. shown holds the true factors, and taken those that the adversary assumes."""
    rng = np.random.default_rng(seed)
    group, turns = Group(rng, shown, sigma), len(set(taken))
    parts = [first(group, turn, pairs) for turn in range(turns)]
    of = lambda u: np.array([parts[(r - taken.index(u)) % turns][r] for r in range(K)])
    base = of(1) if 1 in taken else (of(5) - 2 * of(2)) % Q
    top, bottom, errors = np.zeros((K, N // 2), complex), np.zeros((K, N // 2)), []
    while group.count < cap:
        for turn in range(turns):
            c, seen = group.releases(STEP // turns, turn)
            u, x = np.roll(taken, turn)[:, None], fft(c)[:, None]
            top += u * (x.conj() * fft(centre(seen - times(x, fft(u * base % Q))))).sum(0)
            bottom += u ** 2 * (abs(x) ** 2).sum(0)
        shift = ifft(top / bottom)
        errors.append((group.count, np.std(centre(base - group.d) + shift)))
        if key_from(group, (base + np.rint(shift).astype(np.int64)) % Q, rng):
            return group.count, errors
    return None, errors


def rule(taken, sigma):
    """The count at which the error of d falls to 0.14, where rounding is right at 1,280 places in two runs of three."""
    return (sigma / 0.14) ** 2 / TAU / np.mean(np.square(taken))


PLAYS = [(1, ONE, ONE, SIGMA, 1 << 21), (2, ONE, ONE, SIGMA, 1 << 21), (4, ALL, ALL, SIGMA / 32, 1 << 20),
         (3, (0,) * 6, ONE, SIGMA / 16, 1 << 17), (3, ONE, ONE, SIGMA / 16, 1 << 17, 0), (3, ONE, ONE, SIGMA / 16, 1 << 17),
         (4, ALL, ALL, SIGMA / 128, 1 << 20), (4, ALL, ALL, SIGMA / 64, 1 << 20), (5, ALL, ALL, SIGMA, 1 << 16)]
with get_context("fork").Pool(4) as pool:
    one, two, cut32, same, blind, small, cut128, cut64, full = pool.starmap(play, PLAYS, 1)
bits = lambda x: f"2^{math.log2(x):.1f}"
for seed, got in ((1, one[0]), (2, two[0])):
    report("event", f"5 of 6, one preparer, full size, seed {seed}: forgery after {bits(got)} releases", got)
print(f"the rule (sigma / 0.14)^2 / (49 mean u^2) gives {bits(rule(ONE, SIGMA))}")
report("event", f"5 of 6, one preparer, error cut by 16: forgery at the first test, after {bits(small[0])} releases", small[0])
report("control", "the same error, the true rho, 2^17 releases", same[0])
print("with no first estimate, the same error and 2^17 releases:", "recovered" if blind[0] else "not recovered")
for cut, got in ((128, cut128[0]), (64, cut64[0]), (32, cut32[0])):
    report("event", f"all holders, error cut by {cut}: forgery after {bits(got)} releases (rule {bits(rule(ALL, SIGMA / cut))})", got)
count, error = full[1][-1]
print(f"all holders, full size: after {count} releases d is off by {error:.1f} (law {SIGMA / math.sqrt(TAU * count):.1f}), "
      f"and the rule extrapolates to {bits(rule(ALL, SIGMA))} releases for the key")
