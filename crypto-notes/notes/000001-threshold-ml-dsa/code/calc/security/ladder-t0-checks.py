"""Learning t0 from signatures: small checks of the lemmas for ML-DSA-65. Most have a control that fails on some cases; the Poisson bound, the peak at 55 and the small discs have none.

Run: python3 ladder-t0-checks.py   (about two minutes)"""
import numpy as np, math, itertools
from _t0_chi import P, parts, tail_integrals
rng = np.random.default_rng(7); D = 523383; p0 = 200508 / D
def pmf(p, top=57):
    v = np.zeros(top); v[0] = 1
    for x in p: v[1:] = v[1:] * (1 - x) + v[:-1] * x; v[0] *= 1 - x
    return v
def rho(O):
    s, t = 0, 1
    for i in range(55): t *= (55 - i) / O; s += t
    return s / (1 + s)
bad = ctl = 0; peak = 0; dom = 0
for it in range(3000):
    n = rng.integers(60, 1536); m = rng.uniform(20, 140); shape = rng.integers(3)
    p = {0: np.full(n, m / n), 1: rng.exponential(m / n, n), 2: np.full(max(1, int(m / p0)), p0)}[shape]; p = np.minimum(p, p0)
    v = pmf(p); r = v[:55].sum() / v[:56].sum(); O = (p / (1 - p)).sum()
    bad += r < rho(O) - 1e-12; ctl += r < rho(p.sum()) - 1e-12; peak = max(peak, v[55])
    lam = -np.log1p(-p).sum(); po = sum(math.exp(-lam + j * math.log(lam) - math.lgamma(j + 1)) for j in range(55)); dom += v[:55].sum() < po - 1e-12
print("ratio: failures", bad, "control (mean in place of odds) failures", ctl, "| largest P[X=55] seen %.4f" % peak, "| Poisson domination failures", dom)
def mul(c, d):
    n = len(c); f = np.convolve(c, d); o = f[:n].copy(); o[:n - 1] -= f[n:]; return o
# weights in a toy ring, n = 16, tau = 4: all c, many integer delta
n, tau = 16, 4; C = []
for K in itertools.combinations(range(n), tau):
    for sg in itertools.product((-1, 1), repeat=tau): c = np.zeros(n, dtype=np.int64); c[list(K)] = sg; C.append(c)
C = np.array(C); M = lambda d: np.array([mul(np.eye(n, dtype=np.int64)[i], d) for i in range(n)])
def e(k, r1): return sum(math.comb(k, r) * math.comb(n - k, tau - r) / math.comb(n, tau) * (1 if r == 0 else r1 if r == 1 else math.comb(r, r // 2) / 2 ** r) for r in range(0, min(k, tau) + 1) if tau - r <= n - k)
f1 = f2 = c1 = c2 = z = 0
for it in range(400):
    k = rng.integers(1, n + 1); d = np.zeros(n, dtype=np.int64); d[rng.choice(n, k, replace=False)] = rng.choice([-1, 1], k) * rng.choice([1, 1, 1, 2], k)
    if it % 4 == 0: d = np.array([(-1) ** j if j < k else 0 for j in range(n)])
    w = (C @ M(d) != 0).sum(1); z += (w == 0).sum()
    f1 += w.mean() < n * (1 - e(k, 0)) - 1e-9; c1 += w.mean() < n * (1 - 0.9 * e(k, 0)) - 1e-9
    for u in range(n): f2 += (w <= u).mean() > math.comb(n, u) * 3 ** u / len(C) + 1e-12; c2 += (w <= u).mean() > math.comb(n, u) / len(C) + 1e-12
print("mean weight: failures", f1, "control", c1, "| tail of weight: failures", f2, "control (3^w dropped)", c2, "| c delta = 0:", z)
# control for the unit lemma: in the cyclic ring X^16 - 1 some c delta vanishes
cy = lambda c, d: np.array([sum(c[i] * d[(j - i) % n] for i in range(n)) for j in range(n)])
print("control, cyclic ring: zero products", sum(not cy(c, np.ones(n, dtype=np.int64)).any() for c in C[:2000]))
# small ball of c(zeta)
worst1 = worst2 = 0
for zk in (1, 3, 63, 65, 127, 129, 255):
    zeta = np.exp(1j * np.pi * zk / 256 * np.arange(256)); y = []
    for it in range(40000):
        K = rng.choice(256, 49, replace=False); y.append(abs((rng.choice([-1, 1], 49) * zeta[K]).sum()) ** 2)
    y = np.array(y); worst1 = max(worst1, (y < 1).mean()); worst2 = max(worst2, (y < 2).mean())
print("small ball: P[|c(zeta)|^2 < 1] %.4f (bound 0.1123), < 2 %.4f (bound 0.3100)" % (worst1, worst2))
# hinted values: exhaustive for each cell and several d
q = 8380417; g2 = 261888; B = 261691
def high(r):
    r = r % q; r0 = (r + g2 - 1) % (2 * g2) - g2 + 1; return np.where(r - r0 == q - 1, 0, (r - r0) // (2 * g2))
r0 = np.arange(-B, B + 1); over = under = asym = 0
for w1 in range(16):
    for d in (0, 196, 197, 198, -196, -197, -198, 5000, -5000, 200704, -200704):
        r = w1 * 2 * g2 + r0; assert (high(r) == w1).all(); nh = (high(r + d) != w1).sum(); s = max(abs(d) - 196, 0)
        over += nh > s; under += nh < s - 1; asym += nh != s
print("hinted values: above the symmetric count", over, "more than one below", under, "| control (equal always) fails in", asym)
# step 2 of Lemma 12 on sampled and hostile t0; the control lowers the bound by a tenth
p = P(65); J = tail_integrals(49)
def lam_mean(t, trials=300):
    out = []
    for _ in range(trials):
        c = np.zeros(256, dtype=np.int64); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        out.append(sum(-np.log1p(-np.maximum(np.abs(mul(c, ti)) - 196, 0) / D).sum() for ti in t))
    return np.mean(out), np.std(out) / math.sqrt(trials)
cases = {"uniform": rng.integers(-4095, 4097, (6, 256)), "all 4096": np.full((6, 256), 4096), "random signs of 4096": 4096 * rng.choice([-1, 1], (6, 256)),
         "sparse": np.array([[4096 * (j % 16 == 0) for j in range(256)]] * 6), "zero": np.zeros((6, 256), dtype=np.int64)}
for sig in (16555, 20196):
    C0, G, _ = parts(p, J, sig); g = np.array([float(v.b) for v in G])
    for name, t in cases.items():
        b = 1536 * float(C0.b) / D + g[np.abs(t)].sum(); m, er = lam_mean(t)
        print("sigma %d, %s: mean of Lambda %.1f, bound %.1f, %s; control %s" % (sig, name, m, b, "holds" if m - 3 * er <= b else "FAILS", "holds" if m - 3 * er <= 0.9 * b else "fails"))
