"""The tied form of the group key at f = 1, with no share of zero before the move.

Run: python3 attacks-group-key-bare-share.py   (under a minute)

Four parties. One share is revealed (m), the three others sign, and one signer is corrupt (k). x is shared at degree 1 modulo P and s1 at degree 2 modulo q, for a stock key.
Real: pieces, moves, Lift on all eleven polynomials, w and z of each honest signer, and the test, which keeps the accepted attempts alone. The nonce and the dithers are ideal Gaussians.
A move shows that the piece of an honest signer j is alpha_j x plus a known term, so its response is kappa_j c s1 + alpha_j x / 2g + dither + known, with kappa_j = L_j (j - k)(j - m) / (k m).
If kappa_j has the denominator d, the response shows c s1 modulo d. A sum of both responses under weights beta with no x is kappa c s1 under the first dither, and with w, A and t it gives kappa c s2 under the second.
The adversary reads moves, w, z, t, the point of k and the shares of k and m.
"""
from fractions import Fraction

from _moulin_test import *

NTT, INTT, LAM = fips.NTT, fips.INTT, np.array([ps.lift[0]] * 5 + [ps.lift[1]] * 6)[:, None]
mod = lambda f, p: f.numerator * pow(f.denominator, -1, p) % p


def places(k, m, alone=None):
    """The weights L, the weights beta of the sum (one response alone, or both with no x), and its factor kappa."""
    S = [j for j in (1, 2, 3, 4) if j != m]
    L = {j: math.prod(Fraction(i, i - j) for i in S if i != j) for j in S}
    i, j = [x for x in S if x != k]
    ratio = -L[i] * (k - i) / (L[j] * (k - j))
    beta = {x: int(x == alone) for x in (i, j)} if alone else {i: ratio.denominator, j: ratio.numerator}
    return L, beta, sum(beta[x] * L[x] * Fraction((x - k) * (x - m), k * m) for x in beta)


def views(key, seed, k, m, zero, step, alone=None, widths=(11432, 1810)):
    """Yields challenges and the sums on both parts, for the accepted ones of step attempts."""
    rng, (L, beta, kappa), A = np.random.default_rng(seed), places(k, m, alone), fips.ExpandA(key.rho)
    image = lambda y: INTT((A * NTT(y)[..., None, :, :] % q).sum(-2) % q)
    b, W = rng.integers(0, q, (2, 5, 256)), np.array([widths[0]] * 5 + [widths[1]] * 6)[:, None] * float(P)
    share = lambda j: (key.s1 + b[0] * j + b[1] * j * j) % q
    rest = sum(beta[j] * mod(L[j], q) % q * (sum(w * share(i) % q for w, i in zip(K.stock.lagrange([0, k, m], j)[1:], (k, m))) % q) % q for j in beta) % q
    while True:
        c = np.stack([challenge(rng) for _ in range(step)])
        x = np.rint(rng.normal(0, math.sqrt(VAR), (step, 11, 256))).astype(np.int64)
        nu = 2 * G * K.centred(INTT(NTT(c)[:, None] * NTT(np.concatenate([key.s1, key.s2])) % q), q)
        ok = accepts(rng, -(2.0 * x * nu + nu * nu).sum(axis=(1, 2)) / (2 * VAR))
        c, x = c[ok], x[ok]
        times = lambda v: INTT(NTT(c)[:, None] * NTT(v) % q)
        a, pad, z, w, move = rng.integers(0, P, x.shape), rng.integers(0, P, x.shape) * zero, {}, {}, {}
        for sign, j in zip((1, -1), beta):
            piece, e = rng.integers(0, P, x.shape), np.rint(rng.normal(0, 1, x.shape) * W).astype(np.int64)
            move[j] = (K.mul((x + a * j) % P, mod(L[j], P)) + sign * pad - piece) % P
            y = (e % q + K.centred(-K.mul(K.mul(piece, LAM), q) - e % P, P)) % q        # step 2 of Lift
            w[j], z[j] = (image(y[:, :5]) + y[:, 5:]) % q, (y[:, :5] + times(mod(L[j], q) * share(j) % q)) % q
        point = (x + a * k) % P
        known = np.rint(q * (K.mul(sum(beta[j] * ((K.mul(point, mod(L[j] * Fraction(j, k), P)) - move[j]) % P) for j in beta) % P, LAM) / P)).astype(np.int64)
        Z, Wsum = sum(beta[j] * z[j] for j in beta) % q, sum(beta[j] * w[j] for j in beta) % q
        yield c, K.centred(np.concatenate([Z - times(rest) - known[:, :5], Wsum - image(Z) - known[:, 5:] + times((image(rest) + mod(kappa, q) * key.t) % q)], 1), q)


def noise(k, m, zero):
    """The deviation of both parts over kappa, against that of the dithers alone. A false kappa would leave c t in the second part."""
    key, (_, beta, kappa) = K.stock.Key(np.random.default_rng(5)), places(k, m)
    c, seen = next(views(key, 5, k, m, zero, 30))
    d = K.centred(kappa.denominator * seen - kappa.numerator * INTT(NTT(c)[:, None] * NTT(np.concatenate([key.s1, key.s2])) % q), q) / kappa.numerator
    got, want = (d[:, :5].std(), d[:, 5:].std()), [w * math.hypot(*beta.values()) / abs(kappa) for w in (11432, 1810)]
    return all(abs(g / w - 1) < 0.05 for g, w in zip(got, want)), "deviations %d and %d" % tuple(float("%.2g" % g) for g in got)


def parity(zero):
    """At k = 3, m = 4 the factor is 1/2, so the half of [0, q) in which a value lies shows c s modulo 2, and c has odd weight, which makes it a unit modulo 2."""
    key = K.stock.Key(np.random.default_rng(6))
    c, seen = next(views(key, 6, 3, 4, zero, 8))
    times = lambda a, b: (lambda f: (f[:256] + f[256:]) % 2)(np.append(np.convolve(a, b), 0))
    inverse, power = np.eye(256, dtype=np.int64)[0], c[0] % 2
    for _ in range(8):
        inverse, power = times(inverse, power), times(power, power)
    right = int((np.array([times(inverse, r) for r in (np.abs(seen[0]) > q // 4).astype(np.int64)]) == np.concatenate([key.s1, key.s2]) % 2).sum())
    return right == 2816, "%d of 2,816" % right


def ninths(zero, keys=4):
    """At k = 2, m = 3 the response of party 4 has kappa = 1/9 and noise of deviation 25,600, so it shows c s1 modulo 9, which is s1 if c is a unit modulo 3."""
    assert places(2, 3, 4)[2] == Fraction(1, 9)
    won, used = 0, []
    for seed in range(keys):
        key = K.stock.Key(np.random.default_rng(seed))
        for n, (c, seen) in enumerate(zip(*next(views(key, seed, 2, 3, zero, 8, 4))), 1):
            residue = np.abs(K.centred(seen[:5, :, None] - np.arange(9) * pow(9, -1, q), q)).argmin(axis=-1)
            M = np.concatenate([np.stack([K.stock.zmul(c, x) for x in np.eye(256, dtype=np.int64)], axis=1), residue.T], axis=1) % 9
            for i in range(256):
                pivot = np.flatnonzero(M[i:, i] % 3)
                if not len(pivot):
                    break
                M[[i, i + pivot[0]]] = M[[i + pivot[0], i]]
                M[i] = M[i] * pow(int(M[i, i]), -1, 9) % 9
                M = (M - np.outer(M[:, i] * (np.arange(256) != i), M[i])) % 9
            else:
                won, used = won + K.judge_key(key.pk, K.centred(M[:, 256:].T, 9)), used + [n]
                break
    return won > 0, "%d of %d keys, from signature number %s" % (won, keys, ", ".join(map(str, used)))


VIEW, KEY, SHOWS = ("all else cancels, and the dithers stay", "no view"), ("a forgery", "no forgery"), ("it shows", "it stays hidden")
K.table([("event", "k = 2, m = 3, one response of party 4", lambda: ninths(False), KEY),
         ("control", "with the share of zero", lambda: ninths(True), KEY),
         ("event", "k = 3, m = 4, the sum with no x", lambda: noise(3, 4, False), VIEW),
         ("control", "with the share of zero", lambda: noise(3, 4, True), VIEW),
         ("event", "k = 3, m = 4, one signature: s modulo 2", lambda: parity(False), SHOWS),
         ("control", "with the share of zero", lambda: parity(True), SHOWS)])
