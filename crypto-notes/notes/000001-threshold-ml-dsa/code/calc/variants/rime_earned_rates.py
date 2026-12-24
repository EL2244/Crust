"""How often the hints fit on ML-DSA-87 (and -65, as a control) in two stages, with a centred row, candidates, filters on the challenge, a fixed coefficient and a pick.

Run: python3 rime_earned_rates.py [trials [one]]   (seven to seventeen minutes on two cores; one: a single process)
Indices are uniform, the offset is the best of 2^16, refinements are drawn for the sum, and the chance over the hidden noise is exact. Widths are those of the sum.
The stored basis of rime_levers_centred_toy.py serves both formats, since one seed gives one entry A[0][0]. Candidates move the places nearest an edge, fewest and nearest first.
"""
import sys
from math import erfc, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.special import ndtr
from scipy.stats import gamma

import _rime_earned as RE
import rime_levers_centred_toy as CT
from _rime_capped_parts import CELL, ML, Q, mat_vec, times, turn
from _rime_levers_basis import along, factor, level, mix, nearest

Z, POOL = CT.Z, 1 if len(sys.argv) > 2 else 2
@njit
def fits(u, dev, most):
    f, far = np.zeros(most + 1), 1.0; f[0] = 1.0
    for i in range(len(u)):
        s = dev[i]*sqrt(2.0); x = (erfc((CELL/2 - u[i])/s) + erfc((CELL/2 + u[i])/s))/2; far *= 1 - (erfc((CELL - u[i])/s) + erfc((CELL + u[i])/s))/2
        if x > 1e-12:
            for j in range(most, 0, -1): f[j] = f[j]*(1 - x) + f[j - 1]*x
            f[0] *= 1 - x
    return f.sum()*far
def scores(s0, sa, sb, share, n):
    g = 64*n; d = (np.arange(g) + .5)/g*CELL - CELL/2; hint = lambda s: ndtr((d - CELL/2)/np.hypot(s, s0)) + ndtr((-d - CELL/2)/np.hypot(s, s0)); v, m = hint(sa), np.fft.rfftfreq(g, 1/g)
    b = np.fft.irfft(np.fft.rfft(hint(sb))*np.exp(-2*(np.pi*m/CELL)**2*(sa*sa - sb*sb)), g); v = np.minimum(v, b + (v - b)[int(g - 1 - .4*g*share)]); t = np.roll(v, 32 - g//2).reshape(n, 64).mean(1)
    return np.rint(255*(t - t.min())/(t.max() - t.min())).astype(np.int64), np.abs(2*np.arange(n) - n)
class Public:
    def __init__(p, ps, rho, sa, sb, m, n, n0, centres):
        B = CT.load(); p.ahat = ML.expand_a(ps, rho); p.ps, p.n, p.n0, p.m, p.step, p.centres = ps, n, n0, m, CELL//n, centres
        p.L, q_ = factor(B*CT.W); p.to = np.ascontiguousarray(q_[256:]*CT.W[256:, None]); p.X = np.ascontiguousarray(B[:, :256])
        few = np.stack([B[i] - mix(nearest(p.L, p.L[i].copy(), i), B) for i in range(1, 80)]); loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
        p.v = np.zeros(ps.n1, np.int64); p.v[:256] = few[np.argmin(((few*CT.W)[:, ~loose]**2).sum(1) + 1e9*~few[:, :256].any(1)), :256]; av = mat_vec(p.ahat, p.v, Z)
        p.a1 = ML.columns(p.ahat)[1]; p.t0 = np.stack([turn(av, a) for a in range(512)]); p.turns = (p.t0[:, 256:] % Q).astype(np.int32)
        score, p.far = scores(sqrt(ps.tau*2**26/12), sa, sb, m/256, n); p.score, p.s0 = np.tile(score, 18).astype(np.int32), level(score, 4/(512*centres), ps.n2 - 256)
    def draw(p, rng):
        ns = np.repeat([p.n0, p.n], [256, p.ps.n2 - 256]); low = rng.integers(0, ns); best = (1 << 60,)
        for i in range(p.centres):
            x = nearest(p.L, along(ML.centred(16*(low[:256]*(CELL//p.n0) + turn(p.a1[:256], i)) % Q).astype(float), p.to), 512); u = np.zeros(p.ps.n1, np.int64); u[:256] = mix(x, p.X); u[256 + i] = 1
            o = mat_vec(p.ahat, u, Z); s = CT.sums(low[256:].astype(np.uint8), o[256:], p.turns, p.step, p.score); e = int(s.argmin()); best = min(best, (int(s[e]), i, e, u, o), key=lambda y: y[0])
        s, i, e, u, o = best
        if s > p.s0: return None
        u, o = u + turn(p.v, e), (o + p.t0[e]) % Q; x = (low[256:] + (o[256:] + p.step//2)//p.step) % p.n
        I = np.sort(np.argsort((p.far[x]*2**32 + rng.integers(0, 2**32, len(x))).reshape(-1, 256), axis=1)[:, :p.m] + 256*np.arange(1, p.ps.k)[:, None], axis=None)
        return u, low*(CELL//ns) + o.astype(float), I
def rate(job):
    fm, s1, sa, sb, sw, m, n, n0, trials, centres, other = job; ps, f = ML.SETS[fm], RE.F[fm]; rng = np.random.default_rng(sa + sb + m + fm)
    pub = Public(ps, CT.H("rho", other, n=32), sa, sb, m, n, n0, centres); pools = {k: RE.fit_pool(fm, *k) for k in RE.FILTERS}; out = []
    for t in range(trials):
        r = pub.draw(rng)
        if r is None: continue
        u, a, I = r; dev = np.repeat([float(sw), float(sa)], [256, ps.n2 - 256]); a[I] += rng.normal(size=len(I))*sqrt(sa*sa - sb*sb); dev[I] = sb; a = (a + CELL/2) % CELL - CELL/2
        t0, near, row = rng.integers(-4095, 4097, ps.n2), I[np.argsort(CELL/2 - abs(a[I]))[:RE.NEAR]], [np.prod(ndtr((f["top"] - u)/s1) - ndtr((-f["top"] - u)/s1))]
        row.append(fits(a + times(ML.sample_in_ball(ps, rng.bytes(ps.ctilde)), t0), dev, ps.omega))
        for k in RE.FILTERS:
            c, share, _ = pools[k]; at = np.cumsum(rng.geometric(share, 10)) - 1; x = []
            for j in at:
                v = a.copy(); mv = near[RE.SUBSETS[min(j, len(RE.SUBSETS) - 1)]]; v[mv] -= np.sign(v[mv])*CELL; x.append(v + times(c[rng.integers(len(c))], t0))
            mu, h = np.array([(ndtr((v - CELL/2)/dev) + ndtr((-v - CELL/2)/dev)).sum() for v in x]), np.array([fits(v, dev, ps.omega) for v in x])
            row += [h[:g][np.argsort(mu[:g])[:k_]].mean()*(at[g - 1] < RE.most(share, g)) for k_, g, _ in RE.PICKS]
        out.append(row)
    out = np.array(out); return out.mean(0), out[:, 1].std()/sqrt(len(out)), len(out)/trials
def law(fm, filt, share, sa, sb, sw, m, seed, per=25):
    """Samples of the squared shift over its mean for one Gaussian key, on fit challenges and uniform sets, and the deviation that the model gives."""
    f = RE.F[fm]; k, l, rng = f["k"], f["l"], np.random.default_rng(seed); tw = np.exp(1j*np.pi*np.arange(256)/256); x = np.fft.fft(rng.normal(size=(k + l, 256))*tw); row = np.array([256/sw**2] + [(256 - m)/sa**2 + m/sb**2]*(k - 1)); out = []
    w = (1 - share)/row.sum(); mean = share/(256*l)*(abs(x[:l])**2).mean(1).sum() + w*(row/256*(abs(x[l:])**2).mean(1)).sum()
    for c in RE.fit_pool(fm, *filt, keep=8000)[0]:
        v = (np.fft.ifft(np.fft.fft(c*tw)*x)/tw).real**2; I = np.argsort(rng.random((per, k - 1, 256)), axis=2)[:, :, :m]
        out.append(share/(256*l)*v[:l].sum() + w*(v[l].sum()/sw**2 + v[l + 1:].sum()/sa**2 + (1/sb**2 - 1/sa**2)*np.take_along_axis(v[None, l + 1:], I, 2).sum((1, 2))))
    sv = 2*(k - 1)*((256 - m)*(1/sa**2 - row[1]/256)**2 + m*(1/sb**2 - row[1]/256)**2)/row.sum()**2
    return np.concatenate(out)/mean/(f["tau"] - filt[0]), sqrt(RE.spread(fm, filt)*(share**2/l + (1 - share)**2*((row/row.sum())**2).sum())/128 + (1 - share)**2*sv)
ROWS = [(65, 127000, 40000, 21000, 65000, 34, 24, 16), (87, 115000, 38000, 18000, 55000, 34, 44, 31), (87, 115000, 42000, 18000, 65000, 41, 32, 22), (87, 118000, 42000, 20000, 65000, 41, 32, 22),
        (87, 121000, 42000, 21000, 55000, 41, 32, 31), (87, 121000, 44000, 22000, 65000, 41, 31, 22), (87, 121000, 46000, 21000, 65000, 48, 31, 22), (87, 121000, 40000, 22000, 65000, 27, 33, 22)]
if __name__ == "__main__":
    N, ok = int(sys.argv[1]) if len(sys.argv) > 1 else 100, []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    print("share of fit challenges, by fixed coefficients, peak and spread over the number of terms:", "; ".join("%d: %s" % (fm, ", ".join("%s %.4f" % (k, RE.fit_pool(fm, *k)[1]) for k in RE.FILTERS)) for fm in (65, 87)))
    with Pool(POOL) as pool: got = pool.map(rate, [r + (N, 128, 0) for r in ROWS] + [ROWS[3] + (N//4, 8, 1)], 1)
    print("format; widths: first, coarse, fine, wide; places of a row; grids | z fits, model | hints fit with one challenge, error, model | share with an offset")
    print("   then for each filter the picks", *["%d of %d" % p[:2] for p in RE.PICKS], "as measured (model)"); off = []
    for r, (x, err, named) in zip(ROWS, got):
        fm, s1, sa, sb, sw, m = r[:6]; print("%d; %d, %d, %d, %d; %d; %d, %d | %.3f, %.3f | %.3f, %.3f, %.3f | %.2f" % (*r, x[0], RE.box(fm, s1), x[1], err, RE.fits(fm, sa, sb, sw, m), named))
        for i, k in enumerate(RE.FILTERS):
            y = [(x[2 + i*len(RE.PICKS) + j], RE.hint_rate(fm, sa, sb, sw, m, k, p)) for j, p in enumerate(RE.PICKS)]; off += [a - b for a, b in y]; print("   %s:" % (k,), *["%.2f (%.2f)" % z for z in y])
    check("the model lies from %.3f over to %.3f under the measured rates, and %.3f under them in the mean" % (-min(off), max(off), np.mean(off)), min(off) > -.04 and max(off) < .07 and np.mean(off) > 0)
    check("control: on ML-DSA-65 the rate with one fixed coefficient lies within 0.06 of the model of rime_levers_costs.py (0.89)", abs(got[0][0][2] - .89) < .06)
    print("the squared shift over its mean: deviation (model), and levels passed with chance 10^-1 to 10^-3 (the gamma law of the model)")
    for a in ((87, RE.FILTERS[0], .16, 42000, 20000, 65000, 41), (87, RE.FILTERS[1], .16, 42000, 20000, 65000, 41), (65, RE.FILTERS[1], .39, 42000, 22000, 65000, 34)):
        x = [law(*a, i) for i in range(3)]; sd, q = x[0][1], np.mean([np.quantile(v, 1 - 10.0**-np.arange(1, 4)) for v, _ in x], 0); h = 4/(4*sd)**2; g = 1 + sd*(gamma.isf(10.0**-np.arange(1, 4), h) - h)/sqrt(h)
        print("  %s: %.4f (%.4f);" % (a, np.mean([v.std() for v, _ in x]), sd), *["%.3f (%.3f)" % y for y in zip(q, g)]); check("the levels lie within a quarter of a deviation of the model", abs(q - g).max() < .25*sd)
    check("control seen to fail: under the file of another key the hints fit with chance %.3f" % got[-1][0][1], got[-1][0][1] < .1)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
