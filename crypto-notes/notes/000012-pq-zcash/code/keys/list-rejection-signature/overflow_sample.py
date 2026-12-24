#!/usr/bin/env python3
"""Monte Carlo estimate of the overflow mass for one filtered key of set 3, against the bound, at small M.

The nonce is a continuous Gaussian, so g is Gaussian with the spectrum of the key; ||g||^2 is tilted and reweighted.
The bounds u_a take their largest allowed value kappa X + phi_0. Each batch of nonces meets a fresh list."""
from overflow import *

i = 3
d, k, l1, lk, l2, q, w1, w2, J, NL = SETS[i][:10]
f, rng = filters()[i], np.random.default_rng(7)
s = keys(i, 64, rng)
s = s[passes(i, f, enclosure(i, s)).argmax()]
tw = np.exp(1j * pi * np.arange(d) / d)
p = SCALE * (np.abs(np.fft.fft(s * tw)) ** 2 * np.array([w1] * lk + [w2] * l2)[:, None]).sum(0)
B = Bound(i, f, depth=60, levels=300)
kp = float(KAPPA) * exp(-k * B.plo / 2)
tilts = np.array([0, 0.2, 0.35, 0.5, 0.6]) / (2 * p.max())
norm = np.array([-np.log(1 - 2 * t * p).sum() / 2 for t in tilts])
Ms = np.arange(1.25, 1.41, 0.05)
est = []
for batch in range(200):
    c = np.zeros((NL, d))
    pos = rng.random((NL, d)).argsort(1)[:, :k]
    np.put_along_axis(c, pos, rng.choice([-1.0, 1.0], (NL, k)), 1)
    ic = np.concatenate([-c[:, d // 2:], c[:, :d // 2]], 1)
    t = np.repeat(tilts, 60)[:, None]
    g = (np.fft.ifft(np.fft.fft(rng.standard_normal((len(t), d)) * tw) * np.sqrt(p / (1 - 2 * t * p))) / tw).real
    wt = 1 / np.exp(np.outer((g * g).sum(1), tilts) - norm).mean(1)
    mean = kp * (np.cosh(g @ c.T) + np.cosh(g @ ic.T)).sum(1) / (2 * NL) + PHI0
    est.append((wt[:, None] * np.maximum(mean[:, None] - Ms, 0)).mean(0))
est = np.array(est)
print('M, bits of the estimate, relative standard error, bits of the bound, gap')
for M, m, e in zip(Ms, est.mean(0), est.std(0) / sqrt(len(est))):
    b = B.search(M)[0]
    print('%.2f %.1f %.2f %.1f %.1f' % (M, -log(m, 2), e / m, b, -log(m, 2) - b))
