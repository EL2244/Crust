"""One token on two rows: what a second reply to Commit gives away (proofs/rime-earned-nearer-properties.md, section 4).

Run: python3 earned_nearer_twin_toy.py   (one to six minutes)
Two rows share the width of the first part and differ in the coarse grid. A state on one row opens, and a reply on the other row reads the same token, so the same bytes of Round at each place.
Part 1 sizes the leak for two rows at 17 of 25, with V_A = 2^40 / bA and the coarse step 2 gamma_2 / L. Part 2 plays it on a ring of 64 places, with all sizes divided by 100 and the exact test on the row that opens.
The toy has one honest signer, independent places and no pads, which open with the seeds of the first state.
"""
import sys
from math import log2

import numpy as np

rng, ok = np.random.default_rng(1), []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def table(step, var, half, cells):
    """Cumulative weights of Round, in its order of points, at the positions of a centre inside a cell."""
    pos = (np.arange(cells) + .5)*step/cells if cells != step else np.arange(step).astype(float)
    off = np.concatenate([-np.arange(half), 1 + np.arange(half)])
    w = np.exp(-(off[None, :]*step - pos[:, None])**2/(2*var))
    return off, np.cumsum(w/(w.sum(1).max()*(1 + 2**-31)), 1)


def draw(u, coin, step, off, cum):
    """The noise of Round at the centres u on the given coins, and where it fails."""
    k0 = np.floor(u/step)
    x = (cum[np.minimum(((u - k0*step)*len(cum)/step).astype(int), len(cum) - 1)] <= coin[..., None]).sum(-1)
    return (k0 + off[np.minimum(x, len(off) - 1)])*step - u, x == len(off)


print("Part 1. Two rows: bA = 10,109 at L = 31 and bA = 10,596 at L = 32, one b1")
cell = 523776
d1, d2, v1, v2 = cell//31, cell//32, 2**40/10109, 2**40/10596
t1, t2 = table(d1, v1, 7, 4096), table(d2, v2, 7, 4096)
u, coin = rng.random(4*10**6)*16*cell, rng.random(4*10**6)
(a, f1), (b, f2) = draw(u, coin, d1, *t1), draw(u, coin, d2, *t2)
p1, p2, both = ((1 - f.mean())**1792 for f in (f1, f2, f1 | f2))
a, b = a[~(f1 | f2)], b[~(f1 | f2)]
slope = (a*b).mean()/(a*a).mean()
signal = (1 - slope)**2/(b - slope*a).var()*v1
need = v1/(59*(256 - 34)/256*signal*(.5/4.5)**2)
print("   both rows keep one draw with chance %.1f; slope of one noise on the other %.2f; signal %.2f / V_A" % (both/(p1 + p2 - both), slope, signal))
check("2^%.0f releases on such pairs, or 2^%.0f attempts at D = 85 with the other pairs, put each scored coefficient within 0.5 at 4.5 deviations, under 2^44 attempts"
      % (log2(need), log2(need*85*(p1 + p2 - both)/both)), log2(need*85*(p1 + p2 - both)/both) < 44)

print("Part 2. A play on 64 places, challenges of 15 terms")
n, tau, d1, d2, v1, v2, lnm = 64, 15, 169, 164, 104.3**2, 101.9**2, 1.5
t1, t2 = table(d1, v1, 7, d1), table(d2, v2, 7, d2)
x = np.rint(rng.normal(0, .74, n))
idx = np.arange(n)[:, None] - np.arange(n)[None, :]
sign, idx = np.where(idx < 0, -1., 1.), idx % n
sums, gram, released = np.zeros((3, n)), np.zeros((n, n)), 0
while released < 120000:
    m = 20000
    u, coin, other = rng.integers(0, d1*d2*64, (m, n)).astype(float), rng.random((m, n)), rng.integers(0, d1*d2*64, (m, n)).astype(float)
    (n1, f1), (n2, f2), (n3, _) = draw(u, coin, d1, *t1), draw(u, coin, d2, *t2), draw(other, rng.random((m, n)), d2, *t2)
    keep = ~(f1 | f2).any(1)
    n1, n2, apart = n1[keep], n2[keep], (other + n3 - u)[keep]
    c = np.zeros(n1.shape)
    np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :tau], rng.choice([-1., 1.], (len(c), tau)), 1)
    v = c @ (x[idx]*sign).T
    flag = np.log(rng.random(len(c))) < -(n1*v).sum(1)/v1 - (v*v).sum(1)/(2*v1) - lnm
    released += flag.sum()
    c, a1, a2, a3 = c[flag], (n1 + v)[flag], (n2 + v)[flag], ((apart + v)[flag] + 500) % 1000 - 500
    turns = c[:, idx]*sign
    gram += np.einsum("rij,rik->jk", turns, turns)
    s = (a1*a2).mean()/(a1*a1).mean()
    for k, y in enumerate((a1, (a2 - s*a1)/(1 - s), a3)):
        sums[k] += np.einsum("rij,ri->j", turns, y)
right = [int((np.rint(np.linalg.solve(gram, y)) == x).sum()) for y in sums]
zeros = int((x == 0).sum())
check("after %d releases the second reply on the same token gives %d of %d coefficients" % (released, right[1], n), right[1] == n)
check("controls seen to fail: the row that opens alone gives %d, a reply on a token of its own %d, where the guess of zero gives %d" % (right[0], right[2], zeros), max(right[0], right[2]) <= zeros + 2)
print("%d of %d checks hold" % (sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
