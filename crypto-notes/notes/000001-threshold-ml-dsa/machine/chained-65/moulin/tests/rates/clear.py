"""For sim.py: products modulo X^256 + 1 by FFT, challenges, Hadamard mixing, and the loop of phases."""
import json, numpy as np
TW = np.exp(1j * np.pi * np.arange(256) / 256)
fw = lambda a: np.fft.fft(a * TW, axis=-1)
bw = lambda A: np.rint((np.fft.ifft(A, axis=-1) / TW).real)
auto = lambda a: bw(abs(fw(a)) ** 2)
def chals(g, n, cap):
    """n uniform challenges of weight 49 that pass the filter, and their c c*"""
    C, A, got = [], [], 0
    while got < n:
        m = 4096; c = np.zeros((m, 256)); i = np.argpartition(g.random((m, 256)), 49, axis=1)[:, :49]
        np.put_along_axis(c, i, 2.0 * g.integers(0, 2, (m, 49)) - 1, 1); a = auto(c); k = (a[:, 1:128] ** 2).sum(1) <= cap; C.append(c[k]); A.append(a[k]); got += k.sum()
    return np.concatenate(C)[:n], np.concatenate(A)[:n]
H16 = np.array([[(-1.0) ** bin(a & b).count('1') for b in range(16)] for a in range(16)])
def h256(z): s = z.shape; return (H16 @ z.reshape(-1, 16, 16) @ H16).reshape(s)
def form(a, Gam): return a[:, 0] * Gam[0] + 2 * a[:, 1:128] @ Gam[1:128]
def admits(v, k, sh, P, lo, hi): up = (v - (k << sh)) % P; dn = (v - min((k + 1) << sh, P) + 1) % P; return lo <= dn <= up < hi
def phases(put, nb, valid, k, nph, test):
    """lists of the k least items, reclaims after the first place that accepts; test(nonce, kit) gives (shifts, bits, accepted)"""
    left = list(range(32))
    for p in range(nph):
        if not left: break
        left.sort(); c, left = left[:k], left[k:]; t = valid[k * p:k * p + len(c)]; r = [test(x % 32, u) for x, u in zip(c, t)]
        pos = next((j for j, x in enumerate(r) if x[2]), k); left += [x + 32 for x in c[pos + 1:]]
        put(kind='phase', batch=nb, codes=c + [1024 + p], pos=pos, t=t, shift=sum((x[0] for x in r), []), b=sum((x[1] for x in r), []))
def writer(file, kap):
    h = open(file, 'w'); return lambda key, **k: h.write(json.dumps(dict(key=key, kap=kap, **k)) + '\n')
