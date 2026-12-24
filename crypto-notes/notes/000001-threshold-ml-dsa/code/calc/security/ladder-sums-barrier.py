"""Numbers for the lower bound on reductions from summed keys, and for a stock key under local nonces.
Prints: the terms of the theorem with failing controls, and the two tables on a shared stock key.
Run: python3 ladder-sums-barrier.py
"""
import numpy as np
from math import log2, log, lgamma, pi, sqrt, e, ceil, erfc
q = 8380417
lC = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
def lsum(v): m = max(v); return m + log2(sum(2 ** (x - m) for x in v))
pc = -(lC(256, 49) + 49)
print('log2 p_c', round(pc, 3))
# chance that the converted z stays in range
F = lambda w: min(0, lC(256, w) + w * log2(3) + pc)
def conv(k): r = (5 / 6) ** k; return lsum([F(w) + (w - 1) * log2(r) + log2(1 - r) for w in range(0, 257)] + [256 * log2(r)])
print('conversion passes, five polynomials:', round(conv(5), 1), ' one polynomial:', round(conv(1), 1))
print('honest sum of two stock pieces has a polynomial of s1 in range:', round(log2(5) + 256 * log2(61 / 81), 1))
# a second preimage in the box (1028; 9220) with one polynomial of s1 in [-4,4], beside an honest s1 of size at most S
def foreign(S, b2=9220, b1=1028):
    jmax = int(256 * log2(16 * (S + b1)) / log2(q))
    return log2(5) + lsum([lC(256, m) + m * (log2(9) + 4 * log2(2 * b1 + 1) + 6 * log2((2 * b2 + 1) / q)) for m in range(256 - jmax, 257)])
print('a foreign preimage makes the forger refuse, S = 1028 and 12000:', round(foreign(1028), 1), round(foreign(12000), 1), ' control, box of 40000 (must be positive):', round(foreign(1028, 40000), 1))
print('the same for the second box (6148; 2564), S = 12000:', round(foreign(12000, 2564, 6148), 1), ' both boxes:', round(lsum([foreign(12000), foreign(12000, 2564, 6148)]), 1), ' largest count of vanishing roots:', int(256 * log2(16 * (12000 + 6148)) / log2(q)))
print('128 pieces of width 90.5 pass 12000:', round(log2(1280 * erfc(12000 / (90.51 * sqrt(128) * sqrt(2)))), 1), ' one piece has a polynomial in range:', round(log2(5) + 256 * log2(9 / (90.51 * sqrt(2 * pi))), 1))
print('bounds of the kernel vector:', 2 * 524091 + 49 * 6148, 2 * 724481 + 49 * 9220)
# mean of the Fourier error for the edge law
x = np.arange(1, (q - 1) // 2 + 1, dtype=float); th = pi * x / q
env = lambda W: np.minimum(1, np.sin(np.minimum(W * th, pi / 2)) / (W * np.sin(th)))
f = env(523776.); g = env(1048183.)
edges = np.unique(np.concatenate([np.arange(0, 24), np.round(24 * 1.08 ** np.arange(0, 170))])).astype(int); edges = edges[edges < len(x)]
cnt = np.diff(np.append(edges, len(x))) * 2.; gv = g[edges]           # g does not rise, so a bucket's first value bounds it
cnt = np.append(1., cnt); gv = np.append(1., gv)                      # x = 0
A, B_, C_ = gv[:, None, None], gv[None, :, None], gv[None, None, :]
G1 = (A * B_ + A * C_ + B_ * C_) / 3                                  # one place of three at the edge
G2 = (A + B_ + C_) / 3                                                # control: two of three
def mean(G):
    t = []; P = {}
    for s in range(1, 257):
        Sf = 1 + 2 * np.sum(f ** (256 / s)); lf = 6 * s * log2(Sf); lf = lf + log2(1 - 2 ** (-lf))
        k = min(85, ceil(s / 3)); m = 85 / k                          # s = 256 takes all 85 triples and the last place
        if k not in P: P[k] = log2(float(np.einsum('i,j,k,ijk->', cnt, cnt, cnt, G ** m))), log2(float(cnt @ gv ** m))
        lg = min(k * P[k][0] + P[k][1], s * log2(q))
        t.append(lC(256, s) - 5 * s * log2(q) + 5 * lg + lf)
    return round(lsum(t), 1), int(np.argmax(t)) + 1, round(t[-1], 1), round(max(t[4:]), 1)
print('mean Fourier error of the edge law (log2, leading s, s = 256, largest for s >= 5):', mean(G1))
print('control, two places of three at the edge (must be positive):', mean(G2))
# a stock key that leaks: C bits for each unit of the Renyi order lose 2 sqrt(lam C) - C bits, and all lam once C >= lam
lam = 192; kap = log2(e) * 10 / 3
loss = lambda C: lam if C >= lam else 2 * sqrt(lam * C) - C
need = lambda Lb: (sqrt(lam) - sqrt(lam - Lb)) ** 2
print('control, the formula against a search over the order at C = 3:', round(loss(3), 2), round(min(lam / a + (a - 1) * 3 for a in np.arange(1.01, 50, 0.001)), 2), '; without the last term:', round(2 * sqrt(lam * 3), 2))
print('# no rejection, uniform shares, nonce widths 110000/sqrt(T) and 12000/sqrt(T): T, bits lost for 1, 16, 1024 signatures, signatures at 10 and 64 bits')
for T in [2, 3, 5, 17, 67]:
    c0 = kap * 49 * T * (1280 / 110000**2 + 1536 / 12000**2)
    print(T, [round(loss(c0 * N), 1) for N in (1, 16, 1024)], [int(need(Lb) / c0) for Lb in (10, 64)])
print('# local rejection at 2 of 2 (nonce variances 32 V and V, V = 2.1e8, b_max = 1.3 b, ln M = cut b_max + b_max^2/2): bits lost, widths of a piece, log2 attempts at cuts 7.3 and 5')
for Lb in [10, 20, 40, 64]:
    v2 = kap * (1280 / sqrt(32) + 1536) / need(Lb)                          # noise on the key; a piece has a quarter of it
    b = 1.3 * sqrt(49 * (1280 * sqrt(32) / 32 + 1536) * v2 / 4 / 2.1e8)
    print(Lb, round(sqrt(sqrt(32) * v2 / 4)), round(sqrt(v2 / 4)), [round(2 * (cut * b + b * b / 2) / log(2), 1) for cut in (7.3, 5)])
b = 1.3 * sqrt(49 * (1280 * 57.4 / 32 + 1536 * 2.18) / 2.1e8); print('control, a row of Rime with Gaussian pieces (ln M = 0.340 wanted):', round(7.3 * b + b * b / 2, 3))
