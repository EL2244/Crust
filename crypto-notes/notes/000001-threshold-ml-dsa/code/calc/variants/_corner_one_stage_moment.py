"""Rime's key check (proofs/rime.md, Appendix B) on a rest with k + l polynomials and one fixed coefficient: the bound on the moment of the squared shift, the cap on it, and their far quantiles over normal rests."""
import numpy as np
from scipy.special import ndtri

import _rime_earned as RE

TW = np.exp(1j*np.pi*np.arange(256)/256)
spec = lambda g: np.fft.fft(g*TW).real
coef = lambda s: (np.fft.ifft(s)/TW).real
def weights(fm, w1, rw):
    """Weights of the polynomials, so that the squared shift has mean 1: the first part has the share w1, and row 0 has rw times the weight of another row."""
    k, l, t = RE.F[fm]["k"], RE.F[fm]["l"], RE.F[fm]["tau"] - 1; return np.array([w1/l]*l + [(1 - w1)*rw/(rw + k - 1)] + [(1 - w1)/(rw + k - 1)]*(k - 1))/(256*t)
def form(x, w): return np.einsum("p,...pn->...n", w, abs(np.fft.fft(x*TW))**2)      # the spectrum of Xi
def moment(s, t, chi):
    """From spectra of Xi: t chi Xi_0 + Omega, and the largest e_i. The cut is a fixed multiple of the norm of g_i, so no step sorts."""
    x0 = s.mean(-1); g, om, top = chi*(s - x0[..., None]), 0, 0
    for i in range(t, 1, -1):
        c, n2 = 2*abs(coef(g))[..., 1:], (g*g).mean(-1); cut = -ndtri((i - 1)/510)*2*np.sqrt(n2/255); e = np.minimum((i - 1)*cut + np.maximum(c - cut[..., None], 0).sum(-1), 8.001); r = 4*(np.cosh(e) - 1)/(e*e*(256 - i))
        om, top, g = om + (i - 1)*r*n2, np.maximum(top, e), g + r[..., None]*(g*g - n2[..., None])
    return np.where(top <= 8, t*chi*x0 + om, 1e9), top
def passing(s, t, chi, cap=6): return np.where(t*s.max(-1) <= cap, moment(s, t, chi)[0], 1e9)
def table(job, n=10000):
    """For a format, weights and a tilt: the bounds Omega_0 that a normal rest passes, with the cap on the highest root, but with the chances 10^-1 to 10^-10, in quarters of a decade.
    The 128 values of the spectrum are independent sums of exponentials. Samples tilt all of them, and one of them further, and are weighed against the mixture of all tilts."""
    fm, w1, rw, chi = job; t = RE.F[fm]["tau"] - 1; w = weights(fm, w1, rw)*256*t; rng = np.random.default_rng(chi); lz = lambda u: -np.log1p(-u*w).sum()
    tilts = [(a/w.max(), b/w.max()) for a in (0, .06, .12, .18) for b in (0, .35, .55)]; W = []
    for a, b in tilts:
        x = rng.exponential(size=(n, 128, len(w))); y = x @ (w/(1 - a*w)); at = rng.integers(128, size=n); y[np.arange(n), at] = x[np.arange(n), at] @ (w/(1 - (a + b)*w)); W.append(y)
    W = np.concatenate(W); q = sum(np.exp(a*W.sum(1) - 128*lz(a))*np.exp(b*W + lz(a) - lz(a + b)).mean(1) for a, b in tilts)/len(tilts)
    with np.errstate(all="ignore"): v = np.concatenate([passing(np.roll(np.concatenate([y, y[:, ::-1]], 1), 1, 1)/t, t, chi) for y in np.split(W, 24)])
    o = np.argsort(-v); tail = np.cumsum(1/q[o])/len(v)
    return [round(float(v[o][np.searchsorted(tail, 10.0**(-i/4))]), 3) for i in range(4, 41)]
