"""The chance delta_3 that a rest fails (E3) on a row with no check, and the term 2^-165 beside it (proofs/rime-earned-nearer.md, Theorem A7).

Run: python3 earned_nearer_shaped_tails.py   (under a minute)
Rows are those with a multiplier and no check in earned_nearer_shaped_nonce.out and earned_nearer_costs.out, at the two bounds as these files round them.
The room for the roundings of the copies comes off both bounds. The normal part then passes them with the chances of the convolution in _earned_shaped_nonce.py, which rounds values up.
Their sum takes the factor 1.02 of Lemma Y1 in proofs/glaze-small-keys.md. The roundings are bounded by Chernoff's bound on gamma variables, as in part (c) there. All of it is floating point.
"""
import json
import re
import sys
from math import exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import gamma

import _earned_shaped_nonce as SH
import _group_keys as GK
import earned_nearer_shaped_nonce as EN
from _earned_larger_groups import Stored

HERE, checks, BITS = Path(__file__).resolve().parent, [], np.arange(140, 170, .01)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def rows():
    """Name, key, widths, shape (first, coarse, fine and wide deviations of the sum, places) and the two bounds over their units."""
    for j, m in zip(EN.ROWS, re.findall(r"\| \d+; ([\d.]+); ([\d.]+); [\d.e-]+ \|", (HERE/"earned_nearer_shaped_nonce.out").read_text())):
        if not j[2]: yield "m_0 %.3f, %.1f bits" % (j[1], j[3]), GK.Key(17, 25, 5 if j[1] > 2.5 else 9), (.7, .45), (j[4], 42000, j[5], 65000, 41), *map(float, m)
    S = json.loads((HERE/"_earned_nearer_rows.json").read_text())
    for n, f, top in re.findall(r"\n  (\S+\|0) \|.*\| \d+; ([\d.]+), ([\d.]+) \|", (HERE/"earned_nearer_costs.out").read_text()):
        r = S[n]; yield "" + n, Stored(r["h"], "17"), tuple(r["pair"]), tuple(r[x] for x in ("s1", "sa", "sb", "sr", "m")), float(f), float(top)
def weights(pair, shape):
    """The share of the first part in the mean squared shift, the ratios of precisions, and the scales of the gamma variables of shapes 7, 1 and 7 (first part, row 0, scored rows at V_A) at a root."""
    s1, sa, sb, sr, m = shape; e1, e2 = 1792*(pair[0]/s1)**2, (256/sr**2 + 7*((256 - m)/sa**2 + m/sb**2))*pair[1]**2; w1, rb, rw = e1/(e1 + e2), (sa/sb)**2, (sa/sr)**2
    wa = (1 - w1)/(7*(1 - m/256 + m/256*rb) + rw); return w1, rb, rw, (w1/7, wa*rw, wa)
def share(key, pair): w = key.weights(17); return float(sum(c*w[p]**2 for p, c, _ in key.terms(17)[1]))*1.5/1024/(key.variance(17)*min(pair)**2)
def tails(pair, shape, f, top):
    """log2 of the chances that a normal rest passes f and top."""
    L = np.array(SH.square_tail(*weights(pair, shape)[:3], shape[4], 2.0**-BITS, top=7.0)); return [-BITS[max(np.searchsorted(L[:, i], x, "right") - 1, 0)] for i, x in enumerate((f, top))]
def chernoff(scales, level, n): return minimize_scalar(lambda t: n*(-t*level - sum(k*log(1 - t*s) for k, s in zip((7, 1, 7), scales))), bounds=(0, .999/max(scales)), method="bounded").fun/log(2)
def peak(scales, top, n=3000):
    """log2 of 128 times the chance that one value of H_B passes top, by a double integral."""
    a, b, c = scales; x = (np.arange(n) + .5)*60/n; return log2(128*(np.outer(gamma.pdf(x, 7), gamma.pdf(x, 1))*gamma.sf((top - a*x[:, None] - b*x[None])/c, 7)).sum()*(60/n)**2)
def drawn(pair, shape, count, longer=1.0):
    """Both sides of (E3) over their units on normal rests, by the transform of drawn polynomials."""
    s1, sa, sb, sr, m = shape; rng, tw, out = np.random.default_rng(3), np.exp(1j*pi*np.arange(256)/256), []; rho = np.array([pair[0]]*7 + [pair[1]]*8)[:, None]; wa = 1/np.array([s1]*7 + [sr] + [sa]*7, float)**2; wb = np.where(np.arange(15) < 8, wa, 1/sb**2)
    h = 256*(rho[:, 0]**2 @ ((1 - m/256)*wa + m/256*wb))
    for _ in range(count//2000):
        P = abs(np.fft.fft(rng.normal(size=(2000, 15, 256))*rho*longer*tw))**2; A, B = np.einsum("k,nkz->nz", wa, P)/h, np.einsum("k,nkz->nz", wb, P)/h; out.append(np.stack([((1 - m/256)*A*A + m/256*B*B).mean(1), B.max(1)], 1))
    return np.concatenate(out)
if __name__ == "__main__":
    print("row | E_2 / 256 h^2; E_inf / h | share e of the roundings | the bounds less their room | log2 of the two tails; delta_3 | log2 of the chances that the roundings pass 50 e h at a root, and 4 e h in the mean"); got = []
    for name, key, pair, shape, f, top in rows():
        e = share(key, pair); f0, t0 = (f**.25 - (200*e*e)**.25)**4, (sqrt(top) - sqrt(50*e))**2; x = tails(pair, shape, f0, t0); d = log2(1.02*(2**x[0] + 2**x[1])); w1, rb, rw, (a, b, c) = weights(pair, shape); mu = shape[4]/256
        y = 7 + chernoff((a, b, c*rb), 50, 1), chernoff((a, b, c*(1 - mu + mu*rb)), 4, 128); got.append((key, pair, shape, e, f0, t0, x, d, y))
        print("  %s | %.2f; %.1f | %.1e | %.3f; %.2f | %.2f, %.2f; %.2f | %.0f, %.0f" % (name, f, top, e, f0, t0, *x, d, *y), flush=True)
    check("on %d rows delta_3 is at most 2^%.2f, under 2^-153.9" % (len(got), max(g[7] for g in got)), len(got) == 12 and max(g[7] for g in got) < -153.9)
    print("a row that takes both bounds unrounded from bounds() in these two scripts, each at 2^-155, has delta_3 under 2^%.2f" % log2(1.02*2*2.0**-155))
    check("e is under 1e-4, and the roundings pass their room with chance at most 2^%.0f, under 2^-165" % max(log2(1.02*(2**g[8][0] + 2**g[8][1])) for g in got), all(g[3] < 1e-4 and 1.02*(2**g[8][0] + 2**g[8][1]) < 2.0**-165 for g in got))
    n = max(g[0].counts()[1] for g in got)*3840; theta = 2*exp(-2*pi*pi*1.5); check("a rest reads at most 2^%.1f values, so the coupling costs a factor under 1 + 2^%.0f, and draws at order 2^14 cost %.4f at a chance of 2^-200: inside 1.02" % (log2(n), log2(2*n*theta), 2**(200/2**14)), (1 + 2*n*theta)*2**(200/2**14)*(1 + 2.0**-40) < 1.02)
    key, pair, shape, e, f0, t0, x, d, y = got[0]; a, b, c = weights(pair, shape)[3]; z = peak((a, b, c*(shape[1]/shape[2])**2), t0)
    check("control: on the first row an integral puts the tail of the peak at 2^%.2f, under the convolution's by less than 0.2 bit" % z, 0 < x[1] - z < .2)
    x = tails(pair, shape, f0, .99*t0)[1], tails(pair, shape, .98*f0, t0)[0]; check("controls seen to fail: with E_inf lower by 1%% or E_2 lower by 2%% one tail alone is 2^%.1f or 2^%.1f" % x, min(x) > -153.9)
    L = SH.square_tail(*weights(pair, shape)[:3], shape[4], (2.0**-6, 2.0**-9), top=7.0); N = 40000; u, v = drawn(pair, shape, N), drawn(pair, shape, N, 1.02); hits = lambda s: [int((s[:, i] > L[j][i]).sum()) for j in (0, 1) for i in (0, 1)]
    check("control: of 40,000 drawn rests %d and %d pass the levels for 2^-6 (625 at most in the mean), and %d and %d those for 2^-9 (78)" % tuple(hits(u)), all(q/8 < k < q + 3*sqrt(q) for k, q in zip(hits(u), (625, 625, 78, 78))))
    check("control seen to fail: of rests that are 2%% longer %d, %d, %d and %d pass" % tuple(hits(v)), all(k > q + 3*sqrt(q) for k, q in zip(hits(v), (625, 625, 78, 78))))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
