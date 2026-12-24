#!/usr/bin/env python3
"""Planting one SelfTargetMSIS target in many keys: the room for the shift, and log2 of the mean chi-square divergence of
the high part of t* + A g from that of a uniform vector, for the three parameter sets, with controls.

Use: python3 ladder-planting.py
"""
# Lemma P: mean chi-square of high(t* + A delta) against the law of t1 for a uniform t. Figures are log2.
# eps2(A) = sum_{v != 0} prod F(v_j) prod G((M^T v)_i). Its mean over A is bounded slot set by slot set; T_phi(J) - 1 is
# bounded by the least of (H) Hoelder over cyclic runs, (P) packing, (N) norms in subrings joined with Hoelder.
import numpy as np, math, sys
q = 8380417; half = (q - 1) // 2
th = np.pi * np.arange(1, half + 1, dtype=np.float64) / q
sn2 = np.sin(th) ** 2
def dir2(W): return np.sin(W * th) ** 2 / sn2
def kernel_cells(d):
    w = 2 ** d; full = (q - 1) // w - 1
    assert full * w + (w // 2 + 1) + w // 2 == q
    return (full * dir2(w) / w + dir2(w // 2 + 1) / (w // 2 + 1) + dir2(w // 2) / (w // 2)) / q, full + 2
def l1p(u): return u if u > 60 else math.log1p(2.0 ** u) / math.log(2)
def lm1(t): return t if t > 60 else math.log2(math.expm1(t * math.log(2)))
class Phi:
    def __init__(s, a):
        s.l = np.log2(np.maximum(a, 1e-300)); s.env = np.maximum.accumulate(a[::-1])[::-1]; s.c = {}   # env[x-1] = sup at |y| >= x
    def S(s, m):
        if m not in s.c: s.c[m] = math.log1p(2 * np.exp2(m * s.l).sum()) / math.log(2)
        return s.c[m]
    def U(s, k, use):
        best = [lm1(k * s.S(256 / k))]
        if "P" in use:
            L = math.ceil(q ** (1 - k / 256) / 16 * (1 - 1e-12)); c = (L - 1) // 2       # centre [-c, c], other intervals of L points
            if c >= 1 and c < half:
                beta = 2 * s.env[np.arange(c, half, L)].sum(); best.append(lm1(256 * math.log2(1 + beta)))
        if "N" in use and k <= 8:
            for d in (2, 4, 8, 16, 32):
                if k < d:
                    r = math.ceil(q ** (1 - k / d) / math.sqrt(d) * (1 - 1e-12)); b = -(-(256 // d) // k)
                    for m in (1, 2, 4, 8, 16):                                           # exponent left to Hoelder
                        t = m * k / 256
                        if t < 1: best.append((1 - t) * b * math.log2(s.env[r - 1]) + k * s.S(m))
        return min(best)
def run(k, l, D, d=13, use="PN"):
    W = 2 * D + 1; F, cells = kernel_cells(d); G = dir2(W) / W ** 2
    assert abs(1 + 2 * F.sum() - cells) < 1e-6 * cells and abs(1 + 2 * G.sum() - q / W) < 1e-6 * q / W   # Parseval
    f, g = Phi(F), Phi(G); ts = []
    for s in range(1, 257):
        ug, uf = g.U(s, use), f.U(s, use)
        binom = (math.lgamma(257) - math.lgamma(s + 1) - math.lgamma(257 - s)) / math.log(2)
        last = math.log2(k) + uf + 1e-9 if uf < -50 else lm1(k * l1p(uf))
        ts.append(binom - l * s * math.log2(q) + l * l1p(ug) + last)
    t = np.array(ts); mx = t.max(); tot = mx + math.log2(np.exp2(t - mx).sum())
    print("k %d l %d D %d d %d bounds H%s: chi2 %.1f (largest s = %d; s=1..6 %s; s=256 %.1f); distance a key %.1f" % (k, l, D, d, use, tot, t.argmax() + 1, " ".join("%.1f" % x for x in ts[:6]), ts[-1], tot / 2 - 1), flush=True)
def room(name, tau, eta, g1, g2):
    beta = tau * eta; zeta = max(g1 - beta, 2 * g2 + 1 + tau * 4096); D = (zeta - (g1 - beta - 1)) // tau
    print(name, "zeta", zeta, "D", D, "z bound", g1 - beta - 1 + tau * D, "with D + 1", g1 - beta - 1 + tau * (D + 1)); return D
D65 = room("ML-DSA-65", 49, 4, 2**19, (q - 1) // 32); D87 = room("ML-DSA-87", 60, 2, 2**19, (q - 1) // 32); D44 = room("ML-DSA-44", 39, 2, 2**17, (q - 1) // 88)
run(6, 5, D65); run(6, 5, D65 - 1); run(8, 7, D87); run(4, 4, D44)
print("Hoelder alone:"); run(6, 5, D65, use="")
print("controls, which must give no bound:"); run(6, 5, 1023); run(6, 5, D65, d=10)
