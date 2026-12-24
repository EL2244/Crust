"""How often the hints fit on ML-DSA-87 with 2^16 to 2^22 offsets, a search that drops offsets row by row or reads harmonics of the score, scores that read half of the index, and one or two fixed coefficients.

Run: python3 earned_nearer_shorter_rates.py [trials]   (about six minutes on two cores)
The run is that of rime_earned_rates.py. The file holds 1 to 64 short vectors, each with 512 turns, beside 128 centrings of row 0.
Times go to the error stream.
"""
import sys
from math import log
from multiprocessing import Pool
from time import process_time

import numpy as np
from numba import njit
from scipy.fft import fft, irfft
from scipy.special import ndtr

import _earned_shorter_attempt as SA
import _rime_earned as RE
import rime_earned_rates as RR
from _rime_capped_parts import CELL, ML, Q, mat_vec, times, turn
from _rime_levers_basis import along, level, mix, nearest

CT, Z, FILTERS, PICKS = RR.CT, RR.Z, [(1, 4.5, 1.0), (1, 4.0, .95), (2, 5.0, 1.05)], [(1, 1), (5, 6), (10, 13), (13, 16)]
@njit
def least(low, o, turns, step, score, cuts, top):
    """The turn of least score, this score and the rows read. A turn is dropped when its sum over the first rows passes a cut."""
    at, rows, inv = -1, 0, 1.0/step
    for e in range(len(turns)):
        s = 0
        for r in range(len(cuts)):
            for i in range(256*r, 256*r + 256): v = o[i] + turns[e, i]; s += score[low[i] + int((v - 8380417*(v >= 8380417) + step//2 + .5)*inv)]
            rows += 1
            if s > cuts[r] or s >= top: break
        if s < top and s <= cuts[r]: at, top = e, s
    return at, top, rows
class Public(RR.Public):
    def __init__(p, ps, sa, sb, m, n, n0, vectors, half, z):
        super().__init__(ps, CT.H("rho", 0, n=32), sa, sb, m, n, n0, 128); B = CT.load()
        few = np.stack([B[i] - mix(nearest(p.L, p.L[i].copy(), i), B) for i in range(1, 80)]); loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
        p.vs = [np.concatenate([few[j, :256], np.zeros(ps.n1 - 256, np.int64)]) for j in np.argsort(((few*CT.W)[:, ~loose]**2).sum(1) + 1e9*~few[:, :256].any(1))[:vectors]]
        p.av = [mat_vec(p.ahat, v, Z) for v in p.vs]; p.turns = np.concatenate([np.stack([turn(av, a)[256:] % Q for a in range(512)]).astype(np.int32) for av in p.av]) if isinstance(z, tuple) else None
        score = p.score[:n].astype(np.int64)
        if half: score, p.far = np.repeat((score[::2] + score[1::2] + 1)//2, 2), np.repeat(np.abs(4*np.arange(n//2) + 1 - n), 2)
        p.score, p.s0 = np.tile(score, 18).astype(np.int32), level(score, 4/(65536*vectors), ps.n2 - 256)
        p.cuts = np.array([256*(r + 1)*score.mean() - x*score.std()*16*(r + 1)**.5 for r, x in enumerate(list(z) + [-99]*(ps.k - 1 - len(z)))]) if isinstance(z, tuple) else None
    def draw(p, rng):
        ns = np.repeat([p.n0, p.n], [256, p.ps.n2 - 256]); low = rng.integers(0, ns); best, rows = (p.s0 + 1,), 0
        for i in range(128):
            x = nearest(p.L, along(ML.centred(16*(low[:256]*(CELL//p.n0) + turn(p.a1[:256], i)) % Q).astype(float), p.to), 512); u = np.zeros(p.ps.n1, np.int64); u[:256] = mix(x, p.X); u[256 + i] = 1
            o = mat_vec(p.ahat, u, Z); e, s, r = least(low[256:].astype(np.uint8), o[256:], p.turns, p.step, p.score, p.cuts, best[0]); rows += r
            if e >= 0: best = (s, e, u, o)
        if len(best) == 1: return None, rows
        s, e, u, o = best; u, o = u + turn(p.vs[e//512], e % 512), (o + turn(p.av[e//512], e % 512)) % Q; x = (low[256:] + (o[256:] + p.step//2)//p.step) % p.n
        I = np.sort(np.argsort((p.far[x]*2**32 + rng.integers(0, 2**32, len(x))).reshape(-1, 256), axis=1)[:, :p.m] + 256*np.arange(1, p.ps.k)[:, None], axis=None)
        return (u, low*(CELL//ns) + o.astype(float), I), rows
class Fast(Public):
    """The score is periodic in the cell, so its first harmonics give the scores of all 512 turns as one correlation. The best 256 of these are scored exactly."""
    def __init__(p, *a):
        super().__init__(*a); k = np.arange(1, a[-1] + 1); p.k = k[:, None, None]*(2j*np.pi/CELL); s = np.fft.fft(p.score[:p.n])[k]*np.sinc(k/p.n)/p.n
        e = np.stack([np.concatenate([av[256:].reshape(-1, 256), -av[256:].reshape(-1, 256) % Q], 1) for av in p.av])[:, None]
        p.g = np.ascontiguousarray((fft(np.roll(np.exp(p.k*e)[..., ::-1], 1, -1))*s[:, None, None]).reshape(len(e), -1, 512).T.astype(np.complex64)); p.time = 0
    def draw(p, rng):
        ns = np.repeat([p.n0, p.n], [256, p.ps.n2 - 256]); low = rng.integers(0, ns); us, os = np.zeros((128, p.ps.n1), np.int64), []
        for i, u in enumerate(us):
            u[:256] = mix(nearest(p.L, along(ML.centred(16*(low[:256]*(CELL//p.n0) + turn(p.a1[:256], i)) % Q).astype(float), p.to), 512), p.X); u[256 + i] = 1; os.append(mat_vec(p.ahat, u, Z))
        t = process_time(); x = np.exp(p.k[0]*((low*p.step + np.array(os))[:, 256:] % CELL).reshape(128, -1, 256)).astype(np.complex64); x = np.stack([x**k for k in range(1, len(p.k) + 1)], 1)
        y = fft(x, 512).reshape(128, -1, 512).transpose(2, 0, 1) @ p.g; s = irfft(y[:257] + np.roll(y[::-1], 1, 0)[:257].conj(), 512, 0).reshape(-1); top = np.argpartition(s, 256)[:256]; best = (p.s0 + 1,)
        for a, i, v in zip(*np.unravel_index(top, (512, 128, len(p.vs)))):
            o = (os[i] + turn(p.av[v], a)) % Q; x = (low[256:] + (o[256:] + p.step//2)//p.step) % p.n; best = min(best, (int(p.score[x].sum()), us[i] + turn(p.vs[v], a), o, x), key=lambda y: y[0])
        p.time += process_time() - t
        if len(best) == 1: return None, 0
        _, u, o, x = best; I = np.sort(np.argsort((p.far[x]*2**32 + rng.integers(0, 2**32, len(x))).reshape(-1, 256), axis=1)[:, :p.m] + 256*np.arange(1, p.ps.k)[:, None], axis=None)
        return (u, low*(CELL//ns) + o.astype(float), I), 0
def rate(job):
    s1, sa, sb, sw, m, n, n0, vectors, half, z, trials = job; ps, f = ML.SETS[87], RE.F[87]; rng = np.random.default_rng(sa + sb + vectors); pub = (Fast if isinstance(z, int) else Public)(ps, sa, sb, m, n, n0, vectors, half, z); out, work = [], 0
    for t in range(trials):
        r, rows = pub.draw(rng); work += rows
        if r is None: continue
        u, a, I = r; dev = np.repeat([float(sw), float(sa)], [256, ps.n2 - 256]); a[I] += rng.normal(size=len(I))*(sa*sa - sb*sb)**.5; dev[I] = sb; a = (a + CELL/2) % CELL - CELL/2
        t0, near, row = rng.integers(-4095, 4097, ps.n2), I[np.argsort(CELL/2 - abs(a[I]))[:RE.NEAR]], [np.prod(ndtr((f["top"] - u)/s1) - ndtr((-f["top"] - u)/s1))]
        for k in FILTERS:
            c, share = RE.fit_pool(87, *k)[0], SA.share(87, k); at = np.cumsum(rng.geometric(share, 16)) - 1; x = []
            for j in at:
                v = a.copy(); mv = near[RE.SUBSETS[min(j, len(RE.SUBSETS) - 1)]]; v[mv] -= np.sign(v[mv])*CELL; x.append(v + times(c[rng.integers(len(c))], t0))
            mu, h = np.array([(ndtr((v - CELL/2)/dev) + ndtr((-v - CELL/2)/dev)).sum() for v in x]), np.array([RR.fits(v, dev, ps.omega) for v in x])
            row += [h[:g][np.argsort(mu[:g])[:k_]].mean()*(at[g - 1] < RE.most(share, g)) for k_, g in PICKS]
        out.append(row)
    if not work: print("seconds of the search by harmonics, %d vectors: %.2f" % (vectors, pub.time/trials), file=sys.stderr)
    out = np.array(out); return out.mean(0), out[:, 1].std()/len(out)**.5, len(out)/trials, work/trials/(7*65536)
ROWS = [(121000, 42000, 21000, 65000, 41, 32, 22, 1, 0, ()), (121000, 43000, 22000, 65000, 41, 44, 32, 4, 1, (0, 1, 1.75)), (118000, 42000, 22000, 65000, 34, 32, 22, 16, 0, 2), (118000, 43000, 23000, 65000, 41, 44, 32, 16, 1, 2),
        (121000, 44000, 24000, 65000, 41, 31, 22, 64, 0, 2), (118000, 43000, 23000, 65000, 34, 44, 32, 64, 1, 2)]
if __name__ == "__main__":
    N, ok = int(sys.argv[1]) if len(sys.argv) > 1 else 100, []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    with Pool(2) as pool: got = pool.map(rate, [r + (N,) for r in ROWS] + [ROWS[1][:9] + ((2.5, 3, 3.5), N//5)], 1)
    print("widths: first, coarse, fine, wide; places of a row; grids; log2 J; half | z fits, model | error of a rate | share with an offset | rows read over those of a full search at 2^16 (0 for the search by harmonics)\n   for each filter the picks", *["%d of %d" % p for p in PICKS], "as measured (model)"); off = []
    for r, (x, err, named, work) in zip(ROWS, got):
        s1, sa, sb, sw, m, n, n0, v, half = r[:9]; lnj = 16 + round(log(v)/log(2)); lv = SA.lever(lnj=lnj); sh = dict(sa=sa, sb=sb, sr=sw, m=m, half=half*(CELL//2//n))
        print("%d, %d, %d, %d; %d; %d, %d; %d; %d | %.3f, %.3f | %.3f | %.2f | %.2f" % (*r[:7], lnj, half, x[0], RE.box(87, s1), err, named, work))
        for i, k in enumerate(FILTERS):
            y = [(x[1 + i*len(PICKS) + j], lv[1](87, sh, k, (*p, SA.gain(*p)), 0, 1)*lv[3](87, k, 1, p)/lv[3](87, FILTERS[0], 1, (1, 1))) for j, p in enumerate(PICKS)]; off += [a - b for a, b in y]; print("   %s:" % (k,), *["%.2f (%.2f)" % w for w in y])
    check("the model lies from %.3f over to %.3f under the measured rates, and %.3f under them in the mean" % (-min(off), max(off), np.mean(off)), min(off) > -.06 and max(off) < .11 and np.mean(off) > 0)
    check("each search finds an offset in %.2f of the attempts or more" % min(g[2] for g in got[1:-1]), min(g[2] for g in got[1:-1]) > .91)
    check("control: the first row lies within 0.06 of the model of rime_earned_rates.py (%.2f)" % RE.hint_rate(87, 42000, 21000, 65000, 41, FILTERS[0], RE.PICKS[0]), abs(got[0][0][1] - RE.hint_rate(87, 42000, 21000, 65000, 41, FILTERS[0], RE.PICKS[0])) < .06)
    check("control seen to fail: with cuts that are too deep it finds one in %.2f" % got[-1][2], got[-1][2] < .8)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
