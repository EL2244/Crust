#!/usr/bin/env python3
"""Simulations at set 3 with filtered keys: the pick rule, the hit rate per key, and leaks of g.

Here g is the ring element from which our list-rejection signer computes its pick (section C).
Nonce coordinates follow the discrete Gaussians of the two blocks; the grid and the hashes play no part."""
from math import sqrt
from sets import *

i = 3
d, k, l1, lk, l2, q, w1, w2, J, NL, M = SETS[i][:11]
f, rng = filters()[i], np.random.default_rng(5)
S = keys(i, 200, rng)
S = S[passes(i, f, enclosure(i, S))]
w = np.array([w1] * lk + [w2] * l2)
tw = np.exp(1j * pi * np.arange(d) / d)
ev = lambda x: np.fft.fft(x * tw)                      # values at the roots of x^d + 1
co = lambda v: (np.fft.ifft(v) / tw).real
X = np.arange(-12000, 12001)
cdf = [np.cumsum(np.exp(-SCALE * a * X * X / 2)) for a in (w1, w2)]


def gauss(n):
    """n vectors on the components where the key is not zero."""
    return np.concatenate([X[np.searchsorted(c, rng.random((n, l, d)) * c[-1])] for c, l in zip(cdf, (lk, l2))], 1)


def challenges(n):
    c = np.zeros((n, d))
    np.put_along_axis(c, rng.random((n, d)).argpartition(k, 1)[:, :k], rng.choice([-1.0, 1.0], (n, k)), 1)
    return c


def gint(s, y):
    """g in multiples of SCALE: the integers sum w s* y."""
    return np.rint(co((ev(s).conj() * w[:, None] * ev(y)).sum(-2)))


def spectrum(s):
    return (np.abs(ev(s)) ** 2 * w[:, None]).sum(0)


def pick():
    """Mean of <g(z), c'> / sqrt(V_c') over the challenges c' before the accepted one; 256 independent challenges."""
    s, L, rows = S[0], 256, []
    for batch in range(3000):
        c = challenges(L)
        G = SCALE * co(ev(c) * spectrum(s)) @ c.T
        h = SCALE * gint(s, gauss(40)) @ c.T
        rho = np.exp(-h - np.diag(G) / 2)
        hit = rng.random(rho.shape) < rho / M
        first = np.where(hit.any(1), hit.argmax(1), L)
        listed = (rho.cumsum(1) <= rng.random((len(h), 1)) * M * L).sum(1)
        row = []
        for a in (first, listed):
            m = (np.arange(L) < a[:, None]) & (a < L)[:, None]
            row += [(((h + G[a % L]) / np.sqrt(np.diag(G))) * m).sum(), m.sum()]
        rows.append(row)
    r = np.array(rows)
    for name, a, n in (('first to accept', r[:, 0], r[:, 1]), ('list rule', r[:, 2], r[:, 3])):
        mean = a.sum() / n.sum()
        print('%s: %.4f +- %.4f on %d skipped challenges' % (name, mean, (a - mean * n).std() * sqrt(len(a)) / n.sum(), n.sum()))


def hits():
    """M times the hit rate of the pick with u = X, full lists."""
    shift = k * f[1] * weight(i) / 1024 * SCALE / 2
    for j, s in enumerate(S[:8]):
        o = []
        for batch in range(100):
            c = challenges(NL)
            g = SCALE * gint(s, gauss(100))
            ic = np.concatenate([-c[:, d // 2:], c[:, :d // 2]], 1)
            o.append((np.cosh(g @ c.T) + np.cosh(g @ ic.T)).mean() / 2 * np.exp(-shift))
        print('key %d: %.4f +- %.4f' % (j, np.mean(o), np.std(o) / 10))


def outputs(s, n):
    """Accepted (c, z) in their ideal law, with the g of the nonce z - cs."""
    c, z = challenges(n), gauss(n)
    return c, z, gint(s, z - np.rint(co(ev(c)[:, None] * ev(s)))).astype(np.int64)


def solve(c, z, leak):
    """Fits leaks of the pick's g by least squares at each root, in the 16 components of the key and the spectrum."""
    A = np.concatenate([ev(z) * w[:, None], 1e6 * ev(c)[:, None]], 1).transpose(2, 0, 1)
    x = np.array([np.linalg.lstsq(a, b, rcond=None)[0] for a, b in zip(A, ev(leak).T)])
    return co(x[:, :-1].T.conj())


def leaks():
    for n in (16, 17):
        print('exact leaks', n, 'keys found', sum((np.rint(solve(*outputs(s, n))) == s).all() for s in S[:20]), 'of 20')
    for n in (1000, 1500, 2000, 2500, 3000, 4000):
        won = 0
        for s in S[:20]:
            c, z, g = outputs(s, n)
            hw = np.bitwise_count(g.astype(np.uint32)) + rng.standard_normal(g.shape)
            e = -solve(c, z, hw - hw.mean())[:lk]
            e /= e.std()
            for _ in range(5):
                r = np.clip(np.rint(e), -2, 2)
                e *= (r * r).sum() / (r * e).sum()
            won += (np.clip(np.rint(e), -2, 2) == s[:lk]).all()
        print('signatures with 32-bit Hamming weights of g, noise 1:', n, 'first blocks found', won, 'of 20')


if __name__ == '__main__':
    pick()
    hits()
    leaks()
