# Parameters of scalar folds (Section D): mask widths, norm bounds, the conditions of Lemmas D6 and D8, and the upload.
# Writes ../folds/shape.txt, which the wallet reads, and then prints the same for l = 16 scalar folds.
import os
from itertools import combinations
from math import ceil, exp, log2, sqrt
import numpy as np
from lane_shapes import rice

p, K, n, nb, alpha, theta, ups = 1019, 74, 3, 4, 13, 13, 85
q, q2 = 2**50 - 36*2**24 + 1, 2**50 - 63*2**24 + 1
DATA, TOPS, DIGITS, LDIGITS, LTOPS, H = 16465, 524, 1936, 312, 24, 25
BITS = (32, 24, 21, 14, 26, 19)      # rounded T_j, y_a, y_*: the n key rows, then the encryption row
U_NORM = sqrt(62*171) + sqrt(513)    # from the column and row sums of |U| that the wallet's tests print

def challenge_quantiles(l):
    rng = np.random.default_rng(1)
    code = np.zeros((p, 20)); sign = np.array([1 if pow(i + 1, (p - 1)//2, p) == 1 else -1 for i in range(20*l)])
    for v, s in zip(range(p), combinations(range(20), 3)): code[v, list(s)] = 1
    s1, G, fro = [], [], []
    for _ in range(1000):
        v = rng.integers(0, p, (K, l)); c = v - p//2
        s1.append(np.linalg.norm(c, 2)**2); fro.append((c*c).sum())
        G.append((abs(np.fft.fft(code[v].reshape(K, -1)*sign, p, axis=1))**2).sum(0).max())
    return [float(np.quantile(x, .98)) for x in (s1, G, fro)]

def shape(l=14):
    s1, G, fro = challenge_quantiles(l); gg = 3*l*K
    # blocks: (fixed bound F^2 or None, variance kappa^2, cells used, ring elements)
    blocks = [(K*(DATA/4 + TOPS), 0, DATA + TOPS, 17), (None, 64, DIGITS, 2), (None, 64, LDIGITS, 1), (K*LTOPS, 0, LTOPS, 1),
              (None, 2/3, nb*(p - 1), nb), (None, 2/3, (n + 1)*(p - 1), n + 1)]
    a = [(F*s1, F*G) if F else (k*u*fro, k*u*gg) for F, k, u, _ in blocks]
    cnt = [(l*u, r*p) for _, _, u, r in blocks]; total = sum(map(sum, cnt))
    def test(v):
        t = sum(x/s for ak, vk in zip(a, v) for x, s in zip(ak, vk))
        op = [k*(s1/vk[0] + G/vk[1]) for (F, k, _, _), vk in zip(blocks, v) if not F]
        fr = [ak[0]/vk[0] + ak[1]/vk[1] for (F, _, _, _), ak, vk in zip(blocks, a, v) if not F]
        return t + 2*sqrt(ups*sum(x*y for x, y in zip(op, fr))) + 2*ups*max(op)
    boost = [1, 1.5, 4, 1, 1.3, 1.3]     # small random blocks get wider masks, which lowers the two tail terms
    scale = 1.0
    while True:
        v = [[ceil(scale*b*alpha**2*x*total/c) for x, c in zip(ak, ck)] for ak, ck, b in zip(a, cnt, boost)]
        if test(v) <= alpha**-2: break
        scale *= 1.002
    R = [ceil(q/2**b) for b in BITS]; row = K*(p*p - 1)/12; N = p - 1
    es = [v[5][0] + (R[i]**2*row*1.35 + R[2 + i]**2)/12 for i in (0, 1)]       # last entries, as the verifier defines them
    er = [v[5][1] + (R[i]**2*gg + R[4 + i]**2)/12 for i in (0, 1)]
    bs = ceil(1.05*(sum(vk[0]*b[2] for vk, b in zip(v[:5], blocks)) + n*N*es[0])); bs2 = ceil(1.25*N*es[1])
    br = ceil(1.05*N*(sum(vk[1]*b[3] for vk, b in zip(v[:5], blocks)) + n*er[0])); br2 = ceil(1.3*N*er[1])
    T = 6*l; rho = 2*(p*sqrt(br) + T*sqrt(bs)); Gam = sqrt(1.2*1.5*(H + n)*N)
    print("masks, log2 of the deviation (scalar, ring):", [tuple(round(log2(x)/2, 1) for x in vk) for vk in v])
    print("log beta_s %.1f, beta_r %.1f, rho %.1f; knowledge error 2^-%.2f; M %.2f, zero knowledge 2^-%.1f"
          % (log2(bs)/2, log2(br)/2, log2(rho), l*log2(p) - log2(K + 2), exp(theta/alpha + .5/alpha**2),
             -log2((exp(-theta**2/2) + exp(-ups))/exp(theta/alpha + .5/alpha**2))))
    d6a, d6b = 2*(p*sqrt(br2) + T*sqrt(bs2)), 4*sqrt(bs)*Gam + 2*sqrt(bs2) + 2*sqrt(bs)
    print("Lemma D6: 2^%.1f < 2^%.1f and 2^%.1f < 2^%.1f" % (log2(d6a), log2(q*sqrt(1 - 1/p)), log2(d6b), log2(q/4)))
    X = 2*U_NORM*2*sqrt(bs) + 200*sqrt(DATA + 1024)      # |X_j| for an opening; the last term covers u_j and J_j
    E = 840*(2*2*X*X + 2*2*256 + 2*4*2**13*2*sqrt(bs)) + 4*8*2**29*2*sqrt(bs)
    print("Lemma D8: 2^%.1f < 2^%.1f" % (log2(E), log2(q*q2)))
    assert rho < q*sqrt(1 - 1/p) and d6a < q*sqrt(1 - 1/p) and d6b < q/4 and E < q*q2
    ks = [rice(sqrt(vk[0])) for vk in v[:5]]; kr = [rice(sqrt(vk[1])) for vk in v[:5]]
    hs = [rice(sqrt(v[5][0] + R[i]**2*row/12), R[2 + i]) for i in (0, 1)]; hr = [rice(sqrt(2*v[5][1] + 2*R[i]**2*gg/12), R[4 + i]) for i in (0, 1)]
    bits = K*N*(n*BITS[0] + BITS[1]) + sum(k[0]*c[0] + r[0]*c[1] for k, r, c in zip(ks, kr, cnt)) + N*(l*(n*hs[0][0] + hs[1][0]) + n*hr[0][0] + hr[1][0])
    half = lambda b: 4.0**(b//2)/12 + 4.0**(b - b//2)/12
    bh = ceil(1.05*(N*(K*(n*half(BITS[0]) + half(BITS[1])) + l*(n*half(BITS[2]) + half(BITS[3])) + n*half(BITS[4]) + half(BITS[5])) + 1.1*(4*224 + 24)*half(50)))
    print("upload %.2f MB; prehash input norm 2^%.1f" % (bits/8e6, log2(bh)/2))
    return dict(v=v, bounds=[bs, bs2, br, br2, bh], rice=[k[1] for k in ks + kr + hs + hr], rho=rho, bh=bh)

if __name__ == "__main__":
    s = shape()
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../folds/shape.txt"), "w") as f:
        f.write(" ".join(map(str, [x[0] for x in s["v"]] + [x[1] for x in s["v"]] + list(BITS) + s["bounds"] + s["rice"])) + "\n")
    print("l = 16:")
    shape(16)
