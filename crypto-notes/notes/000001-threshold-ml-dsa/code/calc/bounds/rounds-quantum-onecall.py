"""Figures for proofs/lower-bounds/rounds-quantum.md (onecall).

Run: python3 rounds-quantum-onecall.py
Search for one value with one adding call a step (state-vector run). Control: leave out the map y -> c - y.
"""
import numpy as np
from math import sqrt, pi, asin
rng = np.random.default_rng(5)
def run(N, M, flip):
    f = rng.integers(0, N, M); c = 3; mk = f == c; th = asin(sqrt(mk.mean())); idx = np.arange(M); ys = np.arange(N)
    psi = np.zeros((M, N)); psi[:, c] = 1/sqrt(2*M); spare = mk.sum()/(2*M); psi[idx[~mk], f[~mk]] -= 1/sqrt(2*M); best = 9e9
    for q in range(2, int(pi/2/th) + 4):
        new = np.zeros_like(psi); np.put_along_axis(new, (((c-ys) if flip else ys)[None, :] + f[:, None]) % N, psi, axis=1); psi = new
        a = psi[:, c].copy(); psi = -psi; psi[:, c] = a - 2*a.mean(); best = min(best, q/((psi[mk]**2).sum() + spare)*th)
    return best
for N, M in [(64, 4096), (256, 8192), (1024, 8192)]:
    v, w = run(N, M, True), run(N, M, False); print(N, 'calls over chance', round(v, 3), 'limit 0.976, two-call step 1.38', 'ok' if v < 1.1 else 'fails', '| control', round(w, 2), 'ok' if w < 1.1 else 'fails')
