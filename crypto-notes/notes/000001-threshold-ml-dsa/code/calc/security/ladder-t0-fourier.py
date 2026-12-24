"""Learning t0 from signatures: the Fourier term (Lemma 7) and the zero slots of s1 (step 3 of Lemma 12).

Run: python3 ladder-t0-fourier.py   (about six minutes)
For each parameter set it prints log2 of the bound on the mean of eps_j(A) over a uniform A, the same with no coordinate dropped
and with no norm argument, a control with narrow nonces that must be positive, and log2 of the chance that s1 vanishes at nu or
more common slots."""
import numpy as np, math
from _t0_params import P, q
half = (q - 1) // 2; al = np.pi * np.arange(1, half + 1, dtype=np.float64) / q; sn = np.sin(al); lq = math.log2(q)
env = lambda n, j: np.minimum(float(n), j * np.sin(np.minimum(n * al / j, np.pi / 2)) / sn)
S = lambda l, m: math.log2(1 + 2 * np.exp2(m * l).sum())
lop = lambda u: u if u > 60 else math.log1p(2.0 ** u) / math.log(2)
lmo = lambda t: t if t > 60 else math.log2(math.expm1(t * math.log(2)))
lbin = lambda s: (math.lgamma(257) - math.lgamma(s + 1) - math.lgamma(257 - s)) / math.log(2)
def ladd(*x): m = max(x); return m + math.log2(sum(2.0 ** (y - m) for y in x))
def coset(l, drop=0):    # the sum over nonzero x in a one-slot ideal; 10 generates Z_q^*, 1753 has order 512
    full = np.zeros(q); full[1:half + 1] = l; full[half + 1:] = l[::-1]
    cur = np.array([pow(10, j, q) for j in range(16368)], dtype=np.int64); acc = np.zeros(16368); mn = np.zeros(16368)
    for n in range(256): v = full[cur]; acc += v; mn = np.minimum(mn, v); cur = cur * 1753 % q
    if drop: acc -= mn   # leaving out the least factor covers every j
    m = acc.max(); return 9 + m + math.log2(np.exp2(acc - m).sum())
SMALL = {1: (128, 2047), 2: (32, 1448), 3: (11, 7508), 4: (8, 1024)}
def mean_eps(p, drop, norms=True, narrow=False):
    g = env(16, 1) / 16 if narrow else (env(2 * (p.g1 - p.beta) - 1, 1) + env(2 * p.beta + 1, 2)) / (2 * p.g1)
    f = (env(p.W, 2) + env(2 * p.beta + 2, 2)) / (2 * p.g2)
    lg, lf = np.log2(np.minimum(1, g)), np.log2(np.minimum(1, f)); ts = []
    for s in range(1, 257):
        sg, sf = S(lg, 256 / s), S(lf, 256 / s)
        ug, uf, uj = lmo(s * sg), lmo(s * sf), lmo(s * sf + drop * s / 256 * (lq - sf))
        if s == 1: ug, uf, uj = min(ug, coset(lg)), min(uf, coset(lf)), min(uj, coset(lf, drop))
        elif norms and s in SMALL:
            b, r = SMALL[s]; tg, tf = S(lg, 32 / s), S(lf, 32 / s)
            ug = min(ug, 7 * b / 8 * lg[r - 1] + s * tg); uf = min(uf, 7 * b / 8 * lf[r - 1] + s * tf)
            uj = min(uj, 7 * (b - drop) / 8 * lf[r - 1] + s * tf + drop * s / 256 * (lq - tf))
        last = ladd(math.log2(p.k - 1) + uf, uj) + 1e-9 if max(uf, uj) < -40 else lmo((p.k - 1) * lop(uf) + lop(uj))
        ts.append(lbin(s) - p.l * s * lq + p.l * lop(ug) + last)
    return ladd(*ts), int(np.argmax(ts)) + 1
def zero_slots(p, top=24):
    w = 2 * p.eta + 1; l = np.log2(np.maximum(np.abs(np.sin(w * al) / (w * sn)), 1e-300)); u = coset(l)
    z = {1: 8 + p.l * (lop(u) - lq)}
    for s in range(2, top + 1): z[s] = min(z[s - 1], lbin(s) + p.l * s * (S(l, 256 / s) - lq))
    return u, z
for name in (44, 65, 87):
    p = P(name); print("ML-DSA-%d" % name)
    e, s = mean_eps(p, 1); print("mean of eps_j: %.2f (largest term at %d slots)" % (e, s))
    print("bad matrices, L eps* > 2^-20 at L = %d: %.1f" % (p.Lmax, e + 20 + math.log2(p.Lmax * p.n)))
    print("no coordinate dropped: %.2f; no norm argument: %.2f; control, nonces on 16 values: %+.1f" % (mean_eps(p, 0)[0], mean_eps(p, 1, False)[0], mean_eps(p, 1, True, True)[0]))
    u, z = zero_slots(p); print("one slot: log2(T - 1) = %.1f" % u); print("zero slots", {s: math.ceil(10 * v) / 10 for s, v in z.items()})
