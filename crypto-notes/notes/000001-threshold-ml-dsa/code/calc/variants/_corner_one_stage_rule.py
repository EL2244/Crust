"""The rule for the offset in one stage: it reads low indices, estimates the score of all offsets by one or two harmonics on small integers, and scores the best few exactly. Tables and centring are made in floating point here."""
import numpy as np
from scipy.fft import fft, ifft

import rime_earned_rates as RR
from _rime_capped_parts import CELL, ML, Q, mat_vec, turn
from _rime_levers_basis import along, factor, mix, nearest

CT, Z, UNIT, TOP = RR.CT, RR.Z, 32, 64
phase = lambda x, k, scale=UNIT: np.rint(scale*np.cos(2*np.pi*k*(x % CELL//1023)/512)) + 1j*np.rint(scale*np.sin(2*np.pi*k*(x % CELL//1023)/512))      # tables of 512 small integers
class Rule:
    """Offsets are a centring of row 0 after a monomial b, plus a turn a of a stored vector s. The number of an offset is 512 (V b + s) + a."""
    def __init__(p, ps, rho, sa, n, n0, centres, vectors, waves, ahat=None):
        B = CT.load(); p.ahat = ML.expand_a(ps, rho) if ahat is None else ahat; p.ps, p.n, p.n0, p.step, p.centres, p.waves = ps, n, n0, CELL//n, centres, waves
        p.L, q_ = factor(B*CT.W); p.to = np.ascontiguousarray(q_[256:]*CT.W[256:, None]); p.X = np.ascontiguousarray(B[:, :256]); p.a1 = ML.columns(p.ahat)[1]
        few = np.stack([B[i] - mix(nearest(p.L, p.L[i].copy(), i), B) for i in range(1, 80)]); loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
        p.vs = [np.concatenate([few[j, :256], np.zeros(ps.n1 - 256, np.int64)]) for j in np.argsort(((few*CT.W)[:, ~loose]**2).sum(1) + 1e9*~few[:, :256].any(1))[:vectors]]
        p.av = [mat_vec(p.ahat, v, Z) for v in p.vs]; p.score = RR.scores((ps.tau*2**26/12)**.5, sa, sa, 0, n)[0]; s = np.fft.fft(p.score)[1:waves + 1].real*np.sinc(np.arange(1, waves + 1)/n)
        e = np.stack([np.concatenate([av[256:].reshape(-1, 256), -av[256:].reshape(-1, 256) % Q], 1) for av in p.av])
        e = np.stack([phase(e, k + 1, UNIT*s[k]/abs(s[0])) for k in range(waves)], 1); p.g = np.ascontiguousarray(fft(np.roll(e[..., ::-1], 1, -1)).reshape(vectors, -1, 512).T)
    def centre(p, low, b):
        u = np.zeros(p.ps.n1, np.int64); u[:256] = mix(nearest(p.L, along(ML.centred(16*(low[:256]*(CELL//p.n0) + turn(p.a1[:256], b)) % Q).astype(float), p.to), 512), p.X); u[256 + b] = 1; return u
    def off(p, low, e):
        b, s, a = e//(512*len(p.vs)), e//512 % len(p.vs), e % 512; return p.centre(low, b) + turn(p.vs[s], a)
    def total(p, low, o): return int(p.score[(low[256:] + (o[256:] + p.step//2)//p.step) % p.n].sum())
    def __call__(p, low, shift=0):
        """The number of the offset. shift is a public vector that is added to each image."""
        os = np.array([(mat_vec(p.ahat, p.centre(low, b), Z) + shift) % Q for b in range(p.centres)]); x = (low[256:]*p.step + os[:, 256:]).reshape(p.centres, -1, 256)
        x = np.stack([phase(x, k + 1) for k in range(p.waves)], 1); y = ifft(fft(x, 512).reshape(p.centres, -1, 512).transpose(2, 0, 1) @ p.g, axis=0).real; est = np.rint(y).astype(np.int64); p.gap = abs(y - est).max()
        num = (512*(len(p.vs)*np.arange(p.centres)[:, None] + np.arange(len(p.vs))) + np.arange(512)[:, None, None]).reshape(-1); key = (est.reshape(-1) << 24) + num; top = np.sort(np.partition(key, TOP)[:TOP]) & (2**24 - 1)
        return min((p.total(low, (os[e//(512*len(p.vs))] + turn(p.av[e//512 % len(p.vs)], e % 512)) % Q), int(e)) for e in top)[1]
