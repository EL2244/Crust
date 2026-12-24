"""The tail of the tested shift for sampled keys, by multilevel splitting, and the chance that a key passes the check of three rows.

Run: python3 rime_capped_tail.py [keys]
For each key, pairs of a uniform set I and a uniform challenge climb from level to level by moves that keep their distribution. The control compares with plain sampling.
"""
import sys
from math import sqrt

import numpy as np
from numba import njit
from scipy.stats import binom

from _rime_capped import COS, SIN, one_omega, price


@njit
def energy(pos, sg, I, g, xe, dw):
    e = f = 0.0
    for i in range(49):
        for j in range(49): e += sg[i]*sg[j]*g[abs(pos[i] - pos[j])]
    for r in range(6):
        for i in I[r]:
            s = 0.0
            for j in range(49): s += sg[j]*xe[r, i - pos[j] + 256]
            f += s*s
    return e + dw*f
@njit
def split(seed, g, xe, dw, m, lev, n, steps, w, chi, th, top, COS, SIN):
    """The chance of passing each level, and the share of such pairs that is admitted."""
    np.random.seed(seed); pos, sg, I, e = np.empty((n, 49), np.int64), np.empty((n, 49), np.int64), np.empty((n, 6, m), np.int64), np.empty(n)
    for k in range(n):
        pos[k] = np.random.permutation(256)[:49]; sg[k] = 2*np.random.randint(0, 2, 49) - 1
        for r in range(6): I[k, r] = np.random.permutation(256)[:m]
        e[k] = energy(pos[k], sg[k], I[k], g, xe, dw)
    P, A, now, u, un = np.zeros(len(lev)), np.ones(len(lev)), 1.0, np.empty((6, m)), np.empty((6, m))
    for z in range(len(lev)):
        ok = np.where(e > lev[z])[0]
        if len(ok) == 0: break
        now *= len(ok)/n; P[z] = now
        if steps == 0: continue
        for k in np.where(e <= lev[z])[0]:
            s = ok[np.random.randint(len(ok))]; pos[k], sg[k], I[k], e[k] = pos[s], sg[s], I[s], e[s]
        for k in range(n):
            for r in range(6):
                for i in range(m):
                    u[r, i] = 0.0
                    for j in range(49): u[r, i] += sg[k, j]*xe[r, I[k, r, i] - pos[k, j] + 256]
            for _ in range(steps):
                if np.random.random() < .5:
                    j, p2, s2, d = np.random.randint(49), np.random.randint(256), 2*np.random.randint(2) - 1, 0.0; p, s = pos[k, j], sg[k, j]
                    if p2 != p and (pos[k] == p2).any(): continue
                    for i in range(49):
                        if i != j: d += 2*sg[k, i]*(s2*g[abs(pos[k, i] - p2)] - s*g[abs(pos[k, i] - p)])
                    for r in range(6):
                        for i in range(m):
                            un[r, i] = u[r, i] - s*xe[r, I[k, r, i] - p + 256] + s2*xe[r, I[k, r, i] - p2 + 256]; d += dw*(un[r, i]**2 - u[r, i]**2)
                    if e[k] + d > lev[z]: e[k] += d; u[:] = un; pos[k, j] = p2; sg[k, j] = s2
                else:
                    r, i, a, v = np.random.randint(6), np.random.randint(m), np.random.randint(256), 0.0
                    if (I[k, r] == a).any(): continue
                    for j in range(49): v += sg[k, j]*xe[r, a - pos[k, j] + 256]
                    if e[k] + dw*(v*v - u[r, i]**2) > lev[z]: e[k] += dw*(v*v - u[r, i]**2); u[r, i] = v; I[k, r, i] = a
        c = 0
        for k in range(20):
            x = np.zeros(256); x[pos[k]] = sg[k]; c += one_omega((COS @ x)**2 + (SIN @ x)**2, I[k], w[0], w[1], w[2], chi, th, COS) <= top
        A[z] = c/20
        if now < 1e-11: break
    return P, A
auto = lambda x: np.array([(x*np.concatenate([-x, x], axis=1)[:, 256 - d:512 - d]).sum() for d in range(256)])

if __name__ == "__main__":
    ok, keys = [], int(sys.argv[1]) if len(sys.argv) > 1 else 80
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    for T, lq in ((9, 24), (13, 30), (17, 24)):
        r = price(T, lq); m = r["nb"]//6; w = np.array([(r["prior"][b]*(1 - r["ups"][b])/r[k])**2 for b, k in ((0, "s1"), (1, "sa"), (1, "sb"))]); w /= 49*(1280*w[0] + 6*(m*w[2] + (256 - m)*w[1]))
        x, c, _ = r["lv"]; fine = np.sort(np.concatenate([x[:19], (x[:17] + x[1:18])/2])); at = np.searchsorted(fine, x[:19]); rng, passed, seen, top = np.random.default_rng(T), [], [], r["om"] - r["chi"]*r["room"]
        for k in range(keys):
            x1, x2 = rng.normal(size=(5, 256)), rng.normal(size=(6, 256)); mean = 49*w[0]*(x1**2).sum() + 49*(m*w[2] + (256 - m)*w[1])/256*(x2**2).sum()
            if mean > 1 + r["room"]: passed.append(0.0); continue
            key = (w[0]*auto(x1) + w[1]*auto(x2), np.concatenate([-x2, x2], axis=1), w[2] - w[1], m)
            P, A = split(k, *key, fine, 200, 40, w, r["chi"], 1.0, top, COS, SIN); passed.append(binom.cdf(c[:19], r["n"], (P*A)[at]).prod()); seen.append(((P*A)[at], mean))
        near = max(seen, key=lambda s: s[1])[0]
        print("%d of %d at 2^%d: rate of the longest key that passes the norm over count / samples, at every third level:" % (T, T, lq), " ".join("%.2g/%.2g" % (a, b/r["n"]) for a, b in list(zip(near, c))[2:19:3]))
        check("%.2f of %d keys pass, and the row takes %.2f" % (np.mean(passed), keys, r["ppass"]), abs(np.mean(passed) - r["ppass"]) < 2.5*sqrt(.14/keys))
        low = sum(binom.cdf(c[2:19], r["n"], p[:17]).prod() for p, _ in seen)/keys
    lev = seen[-1][1]*(1 + np.arange(0, .115, .01)); a, b = split(1, *key, lev, 600, 40, w, r["chi"], 1.0, top, COS, SIN)[0][-1], split(2, *key, lev, 300000, 0, w, r["chi"], 1.0, top, COS, SIN)[0]
    plain = b[-1]/b[-2]      # with no moves each entry multiplies in the plain share above its level
    check("control: splitting gives %.2g and plain sampling %.2g at 1.11 times the mean" % (a, plain), .6 < a/plain < 1.6)
    check("control seen to fail: with the counts of two levels higher %.2f of the last keys pass" % low, low < .6)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
