"""Rings, rows, samplers and public rules for the toys on the variants of Rime under two counts (capped_basis_inputs.py, capped_stage_inputs.py, capped_variants_inputs.py).

The full ring is that of ML-DSA-65. The small rings have the same shape (16 cells, hints, a hash to a sparse challenge) at degree 16, so that leaks show in thousands of responses.
All draws read uniform numbers that the caller takes from a labelled stream. Arithmetic is in double precision.
"""
import hashlib
from functools import lru_cache
from math import ceil, exp, log, pi, sqrt
from types import SimpleNamespace

import numpy as np
from numba import njit
from scipy.special import ndtr, ndtri
from scipy.stats import binom, chi2

from _inputs_kit import flow
from _rime_capped_parts import ML
from _rime_levers_basis import along, best, factor, lower, mix, nearest, reduce, ripple, seysen

ps = ML.SETS[65]
def uni(count, *label): return ((np.frombuffer(flow(8*count, *label), np.uint64) >> np.uint64(11)).astype(float) + .5)/2.0**53
def digits(m, count, *label): return (uni(count, *label)*m).astype(np.int64)
def centre(x, m): return (x + m//2) % m - m//2
@lru_cache(8)
def tails(n): return ndtri(2.0**-66/n)**2, chi2.isf(2.0**-65, n)
def far_off(y, v): a, b = tails(len(y)); y = y*y/v; return y.max() > a or y.sum() > b      # bounds in each place and in norm, which a normal vector of variances v misses with chance 2^-64
def cmat(c): n = len(c); return np.stack([np.concatenate([-c[n - i:], c[:n - i]]) for i in range(n)], 1)      # cmat(c) @ x is the product c x


class Ring:
    def __init__(R, n, k, l, q, tau, d, omega, zmax):
        R.n, R.k, R.l, R.q, R.tau, R.d, R.omega, R.zmax, R.cell, R.n1, R.n2, R.full = n, k, l, q, tau, d, omega, zmax, (q - 1)//16, n*l, n*k, n == 256
        R.tw = np.exp(1j*np.pi*np.arange(n)/n)
    @lru_cache(16)
    def matrix(R, rho):
        a = ML.expand_a(ps, rho) if R.full else None
        pol = [[ML.intt(a[r, s], ML.ZETAS) for s in range(R.l)] for r in range(R.k)] if R.full else digits(R.q, R.k*R.l*R.n, "A", rho).reshape(R.k, R.l, R.n)
        dense = np.block([[cmat(p) for p in row] for row in pol]) % R.q
        return SimpleNamespace(hat=a, dense=dense, mul=(lambda y: ML.mat_vec(a, y, ML.ZETAS)) if R.full else lambda y: dense @ (y % R.q) % R.q)
    def times(R, c, x): return ML.times(c, x) if R.full else (x.reshape(-1, R.n) @ cmat(c).T).ravel()
    def ball(R, ct):
        if R.full: return ML.sample_in_ball(ps, ct)
        u, c = uni(2*R.tau, "ball", ct), np.zeros(R.n, np.int64)
        for a, i in enumerate(range(R.n - R.tau, R.n)): j = int(u[a]*(i + 1)); c[i] = c[j]; c[j] = 1 if u[R.tau + a] < .5 else -1
        return c
    def hashed(R, mu, w1): return hashlib.shake_256(mu + ML.pack(w1, 4)).digest(48)
    def spectrum(R, c): return abs(np.fft.ifft(c*R.tw)[:R.n//2]*R.n)**2
    def public(R, rho, t):
        t0 = (t + (1 << R.d - 1) - 1) % (1 << R.d) - (1 << R.d - 1) + 1; t1 = (t - t0) >> R.d
        return t1, t0, ML.pk_encode(rho, t1) if R.full else rho + t1.tobytes()
    def split(R, r): g = R.cell//2; r0 = (r + g - 1) % (2*g) - g + 1; top = r - r0 == R.q - 1; return np.where(top, 0, (r - r0)//(2*g)), np.where(top, r0 - 1, r0)
    def hinted(R, h, r): r1, r0 = R.split(r); return np.where(h, np.where(r0 > 0, r1 + 1, r1 - 1) % 16, r1)
    def combine(R, A, t1, w1, ct, z):
        r = (A.mul(z) - R.times(R.ball(ct), t1 << R.d)) % R.q; h = R.split(r)[0] != w1
        if abs(z).max() < R.zmax and (R.hinted(h, r) == w1).all() and h.sum() <= R.omega: return ML.sig_encode(ps, ct, z, h) if R.full else (ct, z, h)
    def verify(R, rec, ctx, msg, sig):
        if R.full: return ML.stock_verify(ps, rec["pk"], ctx, msg, sig)
        ct, z, h = sig; t1 = np.frombuffer(rec["pk"][32:], np.int64); r = (R.matrix(rec["pk"][:32]).mul(z) - R.times(R.ball(ct), t1 << R.d)) % R.q
        return abs(z).max() < R.zmax and np.count_nonzero(h) <= R.omega and R.hashed(ML.message_hash(rec["pk"], ctx, msg), R.hinted(h, r)) == ct
FULL, SMALL, TINY = Ring(256, 6, 5, ML.Q, 49, 13, 55, 2**19 - 196), Ring(16, 2, 2, 12289, 4, 3, 6, 200), Ring(16, 1, 1, 12289, 4, 3, 4, 200)


@njit
def rounded(at, var, step, q, most, u, whole, k, g):
    """Rounds each real at[i] to the grid. If whole, one number serves the chance and the draw, and the result is minus the first place that fails, less 1. Else it is the chance to keep."""
    top, h, keep, bad = (q - 1)//step, int(9*sqrt(var)/step) + 2, 1.0, -1
    w = np.empty(2*h + 1)
    for i in range(len(at)):
        k0, s = int(np.floor(at[i]/step + .5)) - h, 0.0
        for j in range(2*h + 1):
            d = (k0 + j)*step + (k0 + j)//top - at[i]; w[j] = exp(-d*d/(2*var)); s += w[j]
        r = u[i]*(most if whole else s); keep *= s/most
        if r >= s:
            r = (r - s)/(most - s)*s
            if bad < 0: bad = i
        j = 0
        while j < 2*h and r >= w[j]: r -= w[j]; j += 1
        k[i] = k0 + j; g[i] = k[i]*step + k[i]//top
    return (1.0 if bad < 0 else -1.0 - bad) if whole else keep
@njit
def klein(L, t, top, u, z):
    """Coefficients x with weight exp(-|t + x L|^2 / 2), and the product of the normalisers over their bounds. z holds the normal values of u."""
    d = len(t); x = np.zeros(d); keep = 1.0; p = np.empty(90)
    for i in range(d - 1, -1, -1):
        c, s = -t[i]/L[i, i], 1/L[i, i]
        if s > 3: x[i] = np.rint(c + s*z[i])
        else:
            lo, n, a = np.floor(c - 12*s - 1), int(24*s + 4), 0.0
            for j in range(n): p[j] = exp(-(lo + j - c)**2/(2*s*s)); a += p[j]
            keep *= a/(s*sqrt(2*pi))/top[i]; r, j = u[i]*a, 0
            while j < n - 1 and r >= p[j]: r -= p[j]; j += 1
            x[i] = lo + j
        t[:i + 1] += x[i]*L[i, :i + 1]
    return x, keep


def scores(R, sa, sb, share, L):
    """The score of an index modulo L (expected hints if the place stays or is refined at a price), and its distance from the edge."""
    g = 64*L; d = (np.arange(g) + .5)/g*R.cell - R.cell/2; s0 = sqrt(R.tau*4.0**R.d/12)
    hint = lambda s: ndtr((d - R.cell/2)/np.hypot(s, s0)) + ndtr((-d - R.cell/2)/np.hypot(s, s0))
    b = np.fft.irfft(np.fft.rfft(hint(sb))*np.exp(-2*(np.pi*np.fft.rfftfreq(g, 1/g)/R.cell)**2*(sa*sa - sb*sb)), g); v = np.minimum(hint(sa), b + (hint(sa) - b)[int(g - 1 - .4*g*share)])
    t = np.roll(v, 32 - g//2).reshape(L, 64).mean(1)
    return np.rint(255*(t - t.min())/(t.max() - t.min())).astype(np.int64), np.abs(2*np.arange(L) - L)
def quantile(score, chance, n):
    """The least bound that a sum of n scores of uniform indices meets with this chance."""
    th, m = (.0015, 1 << 19) if n > 100 else (0, 1 << 14); p = np.bincount(score)*np.exp(-th*np.arange(score.max() + 1))/len(score); z = p.sum()
    f = np.maximum(np.fft.irfft(np.fft.rfft(p/z, m)**n, m), 0); f[f < 1e-13] = 0; top = int(n*score.mean())
    return int(np.searchsorted(np.cumsum(f[:top]*np.exp(th*np.arange(top) + n*np.log(z))), chance))


class Row:
    """The values that a description names by one number. Widths are those of one party."""
    def __init__(r, name, R, T, s1, sa, sb, L, Lp, Lpp, m, sig, ups, M, K, ns, W=(), sw=0, mW=None, half=0, J=64, fixed=0, less="t1", pick=(1, 1), nf=0, bits=128, whole=False, every=False,
                 Qa=1 << 40, Q=1 << 30, room=1 << 30, P=490, auto=2048, nc=64, levels=(1.25, 1.6), shares=(.3, 0), admit=.98, tries=400, coarse=False, tilt=None):
        r.__dict__.update(locals()); r.v1, r.va, r.vb, r.vw, r.W = s1*s1, sa*sa, sb*sb, sw*sw, np.array(W, np.int64); r.basis, r.stock = len(W) > 0, type(sig) is int
        r.dA = R.cell//L; r.dB = r.dA//Lp; r.eta = .25 if any(ups) else 0; r.var = np.repeat([sig*(sig + 1)/3]*2 if r.stock else np.square(sig), [R.n1, R.n2]); r.u = np.repeat(ups, [R.n1, R.n2])
        r.free = np.setdiff1d(np.arange(R.n2), r.W); r.ms = [mW if (r.W//R.n == x).any() else m for x in range(R.k)]; r.count = sum(r.ms); r.J = 4*half*half if r.basis else J
        r.bound = lambda v, d: (1 + ripple(sqrt(v)/d))*(1 + 2.0**-20)/d
        r.fine = lambda e: (1 - e)*r.vb*(r.va - r.vb)/(r.va - e*r.vb)
        r.mostA, r.mostB = r.bound(r.va, r.dA)*sqrt(2*pi*r.va), max(r.bound(r.fine(e), r.dB) for e in (0, r.eta))*sqrt(2*pi*r.fine(0))
        r.score, r.far = scores(R, sa*sqrt(T), sb*sqrt(T), r.count/len(r.free), L); r.S0, r.S0all = (quantile(r.score, 4/r.J, x) for x in (len(r.free), R.n2))
        r.p = [u*u*P/r.eta/v if u else 0 for u, v in zip(ups, (r.v1, r.vb))]; r.Pi = [room*x for x in r.p]
        w = 1/r.sigma(r.uniform(np.random.default_rng(0).random(R.n2))); terms = R.tau - fixed; part = lambda x: np.array([x[:R.n1].sum(), x[R.n1:].sum()])
        r.mean = terms*(w*(1 - r.u)**2*r.var).sum(); r.chi = (tilt or (70 if R.full else 3))/r.mean if r.mean else 0
        r.th = np.zeros(2) if r.stock else r.chi*terms*part(w*(1 - r.u)**2)/[R.n1, R.n2]; a = np.repeat(r.th, [R.n1, R.n2])*r.var; r.norms = a.sum() + sqrt(2*(a*a).sum())
        rng = np.random.default_rng(1); r.Om0 = np.quantile([r.omega(*x) for x in [r.pair(rng.bytes(32)) for _ in range(40 if R.full else 400)] if x[1] is not None and r.passes(x[1])], admit) + 1e-9
        r.nu2, r.counts = [x*r.mean for x in levels], [int(x*nc) for x in shares]
    def sigma(r, I, vw=None): v = np.repeat([r.v1, r.va], [r.R.n1, r.R.n2]); v[r.R.n1 + r.W] = vw or r.vw; v[r.R.n1 + I] = r.vb; return v
    def uniform(r, u, off=True):
        key = u.copy(); key[r.W] = 2 if off else key[r.W]
        return np.sort(np.concatenate([r.R.n*x + np.argsort(y)[:m] for x, (y, m) in enumerate(zip(key.reshape(r.R.k, -1), r.ms))]))
    def pair(r, b, fixed=None, off=True, fit=True):
        """A uniform set and a uniform challenge, less its fixed term, or None if the tries run out. Under a lever the challenge is fit."""
        fixed = r.fixed if fixed is None else fixed
        for t in range(r.tries):
            c = r.R.ball(flow(48, b, t))
            if not fixed and not (fit and r.pick[0] > 1): break
            if c[0] == 1 or not fixed:
                c[0] -= fixed
                if r.passes(c): break
        else: c = None
        return r.uniform(uni(r.R.n2, "set", b), off), c
    def passes(r, c): f = r.R.spectrum(c); return ((f*f).mean() - f.mean()**2)/2 <= r.auto + 1e-6 and f.max() <= r.P
    def omega(r, I, c, vw=None): return r._omega(I.tobytes(), c.tobytes(), vw)
    @lru_cache(4096)
    def _omega(r, I, c, vw):
        R = r.R; I, c = np.frombuffer(I, np.int64), np.frombuffer(c, np.int64); w = (1 - r.u)**2/r.sigma(I, vw); C = cmat(c).astype(float)
        y = 1 + 2*r.th[0]*r.var[0] - 2*r.chi*r.var[0]*w[0]*R.spectrum(c)
        if y.min() <= 0: return np.inf
        out = r.norms - R.l*np.log(y).sum()
        for x in w[R.n1:].reshape(R.k, -1):
            try: out -= np.log(np.diag(np.linalg.cholesky((1 + 2*r.th[1]*r.var[-1])*np.eye(R.n) - 2*r.chi*r.var[-1]*(C.T*x) @ C))).sum()
            except np.linalg.LinAlgError: return np.inf
        return out
    def energy(r, x, I, c): v = (1 - r.u)*r.R.times(c, x)/1024; return (v*v/r.sigma(I)).sum()
    def charge(r, I, c):
        C = cmat(c).astype(float); w = r.ups[1]**2/r.sigma(I)[r.R.n1:].reshape(r.R.k, -1)
        return r.ups[0]**2*r.R.spectrum(c)/r.v1, np.stack([(C.T*x) @ C for x in w])
    def certified(r, z, slack=2.0**-20):
        """The rate that the sample certifies at level z. The samples are short, so the error is 2^-20 where the proof takes 2^-130."""
        lo, hi, c = 0, 1, r.counts[min(z, len(r.counts) - 1)]
        for _ in range(50): mid = (lo + hi)/2; lo, hi = (mid, hi) if binom.cdf(c, r.nc, mid) > slack else (lo, mid)
        return hi


def piece(r, b):
    """A piece times 1,024, from one string for each coefficient."""
    u = np.array([int.from_bytes(x[:7], "big") + .5 for x in b])/2.0**56
    return 1024*((u*(2*r.sig + 1)).astype(np.int64) - r.sig) if r.stock else np.rint(1024*np.sqrt(r.var)*ndtri(u)).astype(np.int64)


class Lattice:
    """The places W, the columns Y and the matrix of one key."""
    def __init__(s, r, A, Y): s.r, s.Y, s.a, s.d = r, Y, A.dense[np.ix_(r.W, Y % r.R.n1)], len(Y) + len(r.W)
    def weights(s, v, vw): return np.repeat([1/sqrt(v), 1/(16*sqrt(vw))], [len(s.Y), len(s.r.W)])
    def start(s):
        q, k, m = s.r.R.q, len(s.r.W), len(s.Y); B = np.zeros((s.d, s.d), np.int64); B[:k, m:] = q*np.eye(k, dtype=np.int64); B[k:, :m] = np.eye(m, dtype=np.int64); B[k:, m:] = centre(-16*s.a.T, q); return B
    def reduced(s): return reduce(s.start(), s.weights(s.r.v1, s.r.vw), [(2, 12), (6, 4)])
    def member(s, B): q, m = s.r.R.q, len(s.Y); return not ((16*((B[:, :m] % q) @ s.a.T % q) + B[:, m:]) % q).any()
    def data(s, B):
        """What a party computes from a basis: the sampler's data, and the values that the tests of an install read."""
        r = s.r; w = s.weights(r.v1, r.vw); L, Qt = factor(B*w); g, low = np.diag(L), np.diag(lower(B, s.weights((1 - r.eta)*r.v1, r.vw - r.eta*r.vb)))
        tops = lambda g: np.array([1 + ripple(1/x) if x > 1/3 else 1.0 for x in g]); size = lambda g: np.log(np.maximum(g, 1e-300)).sum() - np.log(w).sum() - len(r.W)*log(r.R.q)
        err = 2.0**-40*np.linalg.norm(B*w, axis=1).max(); rest = lambda v: len(r.free)*log(16*r.L/r.R.q/r.bound(v, r.dA))
        try: cols = abs(np.linalg.inv(B.astype(float))).sum(0).max()
        except np.linalg.LinAlgError: cols = np.inf
        with np.errstate(all="ignore"): mu = abs(L/g).max()
        return SimpleNamespace(L=L, to=np.ascontiguousarray(Qt[len(s.Y):]*w[len(s.Y):, None]), Qt=Qt, w=w, top=tops(g)*(1 + 2.0**-20)**(1/s.d), member=s.member(B), size=size(g), lo=size(g - err), hi=size(g + err),
                               keep=rest(r.va) - np.log(tops(g)).sum(), low=rest(r.va - r.eta*r.vb) - np.log(tops(low)).sum(), cols=cols, mu=mu, least=g.min(), most=g.max())
    def vectors(s, B):
        """The offsets of an honest maker: first parts of short vectors."""
        r = s.r; L = factor(B*s.weights(r.v1, r.vw))[0]; u = np.zeros((2*r.half, r.R.n1), np.int64)
        u[:, s.Y] = np.stack([B[i % s.d] - mix(nearest(L, L[i % s.d].copy(), i % s.d), B) for i in range(2*r.half)])[:, :len(s.Y)]; return u
    def centring(s, B, o):
        """A vector u on Y that puts A u + o near the centres on W."""
        r = s.r; D = s.data(B); p = centre(-16*o[r.W], r.R.q); x = nearest(D.L, -along(p.astype(float), D.to), s.d); u = np.zeros(r.R.n1, np.int64); u[s.Y] = mix(x, B)[:len(s.Y)]; return u
