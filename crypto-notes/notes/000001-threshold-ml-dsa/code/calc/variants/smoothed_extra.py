"""The smoothed rounding: the key check, the matrix bound beside a run, other rules, hybrids, attack counts, counters and false wires.

Run: python3 smoothed_extra.py
"""
import importlib
import itertools
import random
import sys
from math import comb, exp, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import log_ndtr

from _smoothed_rule import G, Closed, edge_law, exact_law, lQ, lphi, phi

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
rng = np.random.default_rng(3); LAW = edge_law(rng)
low = 1
for name, sig, ss, a, g in (("2 of 3, rung 2", 6530., 20, 256, .52), ("3 of 5, rung 2", 8670., 24, 256, .46), ("13 of 25, rung 2", 8000., 24, 256, .52), ("3 of 5, rung 3", 8670., 8, 256, .25), ("17 of 17, rung 2", 2720., 16, 128, .78)):
    tab = Closed(sig, a, 97 * ss, g).table(); ph0 = phi(LAW, tab, ss / 16)
    big = np.rint(rng.normal(0, ss, (60000, 256))); t49 = np.sort(abs(big), 1)[:, -49:].sum(1) / ss; p1 = (t49.reshape(-1, 6).max(1) <= 97).mean()
    typ = np.array([phi(exact_law(x), tab) for x in big[t49 <= 97][:60]]); hard = np.array([phi(exact_law(x), tab) for x in big[(t49 > 94) & (t49 <= 97)][:24]])
    edge = 6 * ((t49 > 94) & (t49 <= 97)).mean() * np.mean(hard >= 2.5 * ph0); low = min(low, p1 - edge - np.mean(rng.choice(typ, (20000, 6)).mean(1) > ph0))
    print(f"key check, {name}: sizes pass {p1:.3f}; Phi0 = {ph0:.1e}; a typical polynomial has {typ.mean() / ph0:.2f} of it, and those with sizes of 94 to 97 deviations at most {hard.max() / ph0:.2f}", flush=True)
check("the key check passes with 0.94 or more", low > .94)
# rules with two thresholds: cross if r u > tau1 or r u < -tau2
t = np.linspace(1e-3, 9, 900)[:, None, None]; t1 = t * np.geomspace(1, .08, 200)[None, :, None]; t2 = np.concatenate([[40.], np.linspace(4.5, 1.8, 55)])[None, None, :]
with np.errstate(all="ignore"):
    f1, f2 = np.exp(lphi(t1)), np.exp(lphi(t2)); r = t * (f1 - f2) / (t1 * f1 + t2 * f2); pi_ = np.exp(lphi(t)) / (r * (f1 - f2)); up = np.exp(lQ(t1)) + np.exp(lQ(t2))
    cost = np.where((f1 > f2) & (pi_ * up <= np.exp(lQ(t)) * (1 + 1e-12)) & (pi_ * (1 - up) <= (1 - np.exp(lQ(t))) * (1 + 1e-12)), pi_ * r * r, np.inf)
one, two = (np.trapezoid(c, t[:, 0, 0]) for c in (cost[:, :, 0].min(1), cost.min((1, 2)))); print(f"cost per side: one threshold {one:.2f}, two thresholds {two:.2f}")
check("a second threshold lowers the cost from 2 to 1.90", abs(one - 2) < .01 and abs(two - 1.90) < .015)
# a rule that matches value and slope only (tau = 0.6): chi-square of order x^4
t = np.linspace(.6, 12, 4000); h = lambda s: np.exp(lphi(s) - lQ(s)); x = 7 * 24 / 8000
first = 2 * np.trapezoid(np.exp(2 * lphi(t) - lQ(t) - log_ndtr(t)) * (t - .6 * h(t) / h(.6))**2 / 4, t) * 3 * x**4
t = np.linspace(1, 12, 4000); second = 2 * np.trapezoid(np.exp(2 * lphi(t) - lQ(t) - log_ndtr(t)) * (t * t - 1)**2 / 36, t) * 15 * x**6
print(f"chi-square per unit of nearness: slope only {first:.2e}, with curvature {second:.2e}, ratio {first/second:.0f}"); check("control: with no curvature match the moment is larger", first / second > 100)
c = Closed(3000.0, 128, 1200, .5); B = 49 * 16384
print(f"matrix bound for the run of smoothed_toy.py: {c.budget(B, 0) / c.mean / B:.2f} at no margin, measured 1.12"); check("the bound lies above the run", c.budget(B, 0) / c.mean / B > 1.12)
t = np.linspace(-14, 14, 100001); one = np.trapezoid(np.exp(2 * lphi(t) - log_ndtr(t)), t); cut = np.trapezoid(np.exp(2 * lphi(t) - lQ(t) - log_ndtr(t)), t)
print(f"Fisher information: a cut {cut:.3f}, one edge of a cleared zone {one:.3f}"); check("two edges show what one cut shows", abs(2 * one - cut) < 1e-3)
pas = lambda M: (1 - 2 * M / G)**1536
for M, s in ((100, 8000), (184, 60), (8000, 8000)):
    t0 = M / s; k = (1 - t0 + 1) if t0 < 1 else exp(lphi(t0) - lphi(1.0)); print(f"public margin {M}, hidden noise {s}: passes {pas(M):.3g}, budget {k / s / (2 / 8000):.2f} of the plain form's")
print("challenge space 2^%.1f, birthday search 2^%.1f" % (log2(comb(256, 49)) + 49, (log2(comb(256, 49)) + 49) / 2))
for s in (2700, 6200, 8000): print(f"hidden {s}: true width {sqrt(G * s / cut):,.0f}; signatures until s2 is read to 0.15: 2^{log2(G * s / cut / 49 / .0225):.1f}; with w open 2^{log2(s * s / 49 / .0225):.1f}")
# a flipped carry into the top shows a second cut in each cell
n = 4000000; s = 8000.; fr = rng.random(n) * G; D = G / 2; e = 1000 * rng.choice([-1., 1.], n); W = fr + e + rng.normal(0, s, n)
def gain(flip):
    w1 = np.floor(W / G); carry = (W % G) < D; out = w1 + (1 - 2 * carry if flip else 0); tot = 0
    for at, up in (((0, out == -1), (G, out == 0), (D, out == 1)) if flip else ((0, out == 0), (G, out == 1))):
        d = (at - fr) / s; near = abs(d) < 6
        sc = np.where(up, np.exp(lphi(d) - lQ(d)), -np.exp(lphi(d) - log_ndtr(d))) / s; tot += (sc * e)[near].sum()
    return tot / n / 1000**2 * G * s
g0, g1 = gain(False), gain(True); print(f"information with true gates {g0:.2f}, with one flipped carry {g1:.2f} (a cut gives {cut:.2f})"); check("a flipped carry doubles the leak", 1.6 < g1 / g0 < 2.5)
# counters: attempts that run under a cap of 1,000 when one honest disk stays between two batches
def run(counts, steps=20000, L=1000, K=10):
    x = y = done = 0
    for _ in range(steps):
        if x + K > (L if counts else L // 2): x = 0                      # the signer is set back to its first disk, and the dealer's disk stays
        m = max(x, y) if counts else x
        if m + K > (L if counts else L // 2): break
        x = m + K; y = x if counts else y; done += K
    return done
print(f"three parties, one signer set back at will: {run(True):,} attempts if the dealer counts, {run(False):,} if it does not (when the run ends)"); check("the dealer must count", run(True) <= 1000 < 100 * 1000 <= run(False))
# dealt wires in GF(32), three bits to a wire: an element outside the embedding passes each gate and adds cuts
def mul(a, b):
    r = 0
    for i in range(5):
        if b >> i & 1: r ^= a << i
    for i in range(8, 4, -1):
        if r >> i & 1: r ^= 0b100101 << (i - 5)
    return r
MUL = [[mul(a, b) for b in range(32)] for a in range(32)]
in0 = lambda x: x[0] | (x[1] ^ x[0] ^ x[2]) << 1 | x[2] << 2
u = in0((1, 1, 1)); ui = MUL[u].index(1); IN = lambda x: MUL[in0(x)][ui]
OUT = [(lambda z: (z & 1, bin(z).count("1") & 1, z >> 4 & 1))(MUL[z][MUL[u][u]]) for z in range(32)]; ker = [z for z in range(1, 32) if OUT[z] == (0, 0, 0)]
assert all(OUT[MUL[IN(x)][IN(y)]] == tuple(p & q for p, q in zip(x, y)) for x in itertools.product((0, 1), repeat=3) for y in itertools.product((0, 1), repeat=3))
wires = lambda v: [IN(tuple(x >> i & 1 for x in v)) for i in range(12)]
def add(A, B):
    c, S = 0, []
    for i in range(12):
        S.append(A[i] ^ B[i] ^ c)
        if i < 11: c ^= IN(OUT[MUL[A[i] ^ c][B[i] ^ c]])                  # the gate's check holds by construction: the product less its output lies in the kernel
    return S
def cuts(f, false):
    D = [random.randrange(4096) for _ in range(3)]; own = [[random.randrange(4096) for _ in range(3)] for _ in range(f)]; I = [random.randrange(4096) for _ in range(3)]; o = []
    ow = [wires(x) for x in own]
    for w in ow: w[7] ^= random.choice(ker) if false else 0
    last = wires([(d + 128) % 4096 for d in D])
    for v in range(4096):
        W = wires([((v if s == 0 else I[s]) - D[s] - sum(x[s] for x in own)) % 4096 for s in range(3)])
        for w in ow + [last]: W = add(W, w)
        o.append(tuple(OUT[w] for w in W[8:]))
    return sum(o[v] != o[v - 1] for v in range(4096))
random.seed(1); true, false = [cuts(f, False) for f in (1, 8)], [cuts(f, True) for f in (1, 1, 8, 8)]
print(f"places where the opened top changes: {true} with true bits, {false} with 1, 1, 8 and 8 false wires"); check("a wire outside the embedding adds cuts", set(true) == {16} and min(false) > 32)
# helped Whiteout at the pass rate of this form
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime")); st, ml = importlib.import_module("_steer"), importlib.import_module("_mldsa"); st.FILTER[65] = 10**9
x = st.hint_rate(ml.SETS[65], 21000, 240, 21007, 16, 0); print(f"w open, 8,192 shifts, width 21,000: hints fit in {x.mean():.3f} +- {x.std() / len(x)**.5:.3f}"); check("it passes near 0.89", abs(x.mean() - .887) < .02)
print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
