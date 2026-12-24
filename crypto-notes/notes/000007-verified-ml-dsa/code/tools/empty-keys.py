#!/usr/bin/env python3
"""The chance of 1,024 rejected attempts in a row, for sampled keys: norm tests and weight of the hint, no test on c t0, independent attempts, uniform t.
Needs numpy; about a minute."""
import numpy as np
from math import log2, exp, log1p
q = 8380417; n = 256; rng = np.random.default_rng(1); tw = np.exp(1j*np.pi*np.arange(n)/n)
P = {44: (4, 4, 2**17, (q-1)//88, 2, 39, 80, 300, 100), 65: (6, 5, 2**19, (q-1)//32, 4, 49, 55, 100, 60), 87: (8, 7, 2**19, (q-1)//32, 2, 60, 75, 100, 60)}
count = lambda u, v, be: np.maximum(0, np.abs(u)-be-np.where((u < 0) & (v != 0), 0, 1))      # values of r0 that pass and set a hint
mul = lambda c, t: np.rint((np.fft.ifft(np.fft.fft(c*tw)[:, None, :]*np.fft.fft(t*tw))/tw).real).astype(np.int64)
for lv, (k, l, g1, g2, eta, tau, om, K, C) in P.items():
    be = tau*eta; D = (q-1)//(2*g2); m = 2*(g2-be)-1; p = exp(n*l*log1p(-(2*be+1)/(2*g1))+n*k*log1p(-(q-D*m)/q)); F = []
    for i in range(0, K, 20):
        t0 = rng.integers(0, q, (20, k, n)) % 2**13; t0 = np.repeat(np.where(t0 > 2**12, t0-2**13, t0), C, 0)
        c = np.zeros((20*C, n)); np.put_along_axis(c, np.argsort(rng.random((20*C, n)), 1)[:, :tau], rng.choice([-1., 1.], (20*C, tau)), 1)
        u = mul(c, t0).reshape(20*C, -1); W = np.zeros((om+1, 20*C)); W[0] = 1
        for r in np.ascontiguousarray((((D-1)*count(u, 1, be)+count(u, 0, be))/(D*m)).T): W[1:] += r*(W[:-1]-W[1:]); W[0] *= 1-r
        F += list((1-W.sum(0)).reshape(20, C).mean(1))
    e = 1024*np.log2(1-p*(1-np.array(F))); M = e.max()
    print('%d: log2, norm tests %.1f; %d keys: hint failures %.2f%%, mean attempts %.2f, exponents %.1f to %.1f, deviation %.1f, log2 of the mean %.1f'
          % (lv, 1024*log2(1-p), K, 100*np.mean(F), np.mean(1/(p*(1-np.array(F)))), e.min(), M, e.std(), M+log2(np.mean(2**(e-M)))), flush=True)
