"""Figures and small checks for proofs/lower-bounds/key-shifts.md.

Run: python3 bounds-key-shifts.py
"""
import itertools
import math
from collections import Counter

import numpy as np
from mpmath import binomial, exp, log, mp, mpf, pi, sin, sqrt
from scipy.signal import fftconvolve
from scipy.stats import norm

D = np.array([1 / 124000] * 5 + [1 / 24500] * 6)
K, TAU, VE, DMAX, PASSES = 2816, 49, 1 / 3 - 2 / np.pi ** 2, D.max(), 2.0 ** 59
A2 = np.repeat(D ** 2, 256)
RHO = math.sqrt(A2.sum() + 2 * np.linalg.norm(A2) * math.sqrt(30) + 2 * A2.max() * 30)  # Laurent and Massart
BOX = math.sqrt(1280 * (2 ** 19 * D[0] ** 2) ** 2 + 1536 * (261888 * DMAX ** 2) ** 2)
print(f"radius of a normal vector {RHO:.4e}; radius of the box {BOX:.5f}")
RHO, BOX = 1.86e-3, 0.0172  # the values in the text, rounded up


def up(x):
    """Two digits, rounded up."""
    e = math.floor(math.log10(x)) - 1
    return f"{math.ceil(x / 10 ** e - 1e-9) * 10 ** e:.{max(0, -e)}f}"


def ln_c(n, kappa, rho2, g):
    g0 = g * DMAX
    return DMAX ** 2 * n ** 2 / 2 + rho2 * n + kappa * rho2 ** 2 / 2 + g0 ** 2 * (n + kappa * rho2) ** 2 / (2 * (1 - kappa * g0 ** 2))


def ripple(q):
    j = np.arange(1, 400)[:, None]
    return np.log1p(2 * np.exp(-2 * np.pi ** 2 * j ** 2 / q[None, :]).sum(0))


def short(t_sum):
    x = t_sum / (PASSES * K) + 3 * math.exp(-30) / K
    return (x + math.sqrt(x)) / math.log(2)


def theorem1(lam, gamma, norm_s, rho, g=0.05, t=0.99, j_all=2.0 ** 63, ripples=True, factor=False):
    al = gamma / (1 + gamma)
    s2 = (2 * D / al) ** 2
    rc = 32 / al * math.sqrt((D ** 4).sum())
    c = math.exp(ln_c((2 * norm_s + 1) / al, VE * (2 / al) ** 2, rho + g * RHO + 2 * rc, g) + VE * 128 * s2.sum())
    if factor:
        return c
    rip = ripple((1 + gamma + g ** -2) * s2).sum()
    return short(c * (2048 * lam / t * (np.pi ** 2 / (2 * s2) + 0.5).sum() + (256 * j_all * rip if ripples else 0))), rip


RANGE = [3.0] + [2.0 ** (i / 2) for i in range(4, 53)]
moulin = -math.log(2 - 2 ** (1 / 512) * 1.0022 - 2.0 ** -138)
print(f"affinity exponent from the rejection theorem's constants {moulin:.4f}")
print("Table 1: centre, radius; columns a = 0.0036, 0.5, 1.5, 5")
for name, ns, rho in (("zero, box", 0, BOX), ("typical, bulk", 142, RHO), ("typical, box", 142, BOX)):
    print(" ", name, [up(max(theorem1(l, g, ns, rho)[0] for g in RANGE)) for l in (0.0036, 0.5, 1.5, 5)],
          f"factor {theorem1(1, 2.0 ** 26, ns, rho, factor=True):.2f} to {theorem1(1, 3, ns, rho, factor=True):.2f}")
print(f"ripple term at 2^24, 2^25, 2^26: {[f'{256 * 2.0 ** 63 * theorem1(1, 2.0 ** i, 142, RHO)[1]:.0e}' for i in (24, 25, 26)]}")
print("  rows 1 and 2 at Gamma = 1, 1.6, 2:", [up(max(theorem1(5, g, ns, rho)[0] for g in (1, 1.6, 2))) for ns, rho in ((0, BOX), (142, RHO))])
D0, RHO0 = D.copy(), RHO


def larger(factor, f):
    """f() with D larger by a factor. The radius of a normal vector grows with it, and that of the box as its square."""
    global D, DMAX, RHO
    D, DMAX, RHO = D0 * factor, D0.max() * factor, RHO0 * factor
    out = f()
    D, DMAX, RHO = D0, D0.max(), RHO0
    return out


def worst_of(pairs):
    """The most signs short over pairs (signs short, Gamma). The bound is empty where they reach the whole count."""
    empty = max((g for e, g in pairs if e >= math.log2(1 + g) / 2), default=0)
    rest = [e for e, g in pairs if g > empty]
    return up(max(rest)) if not empty else f"empty up to Gamma = {empty:.0f}, then {up(max(rest))} to {up(min(rest))}" if rest else "empty"


row = lambda k, a, g, x: larger(x, lambda: theorem1(a, g, (0, 142, 142)[k], RHO if k == 1 else BOX * x ** 2)[0])
print("  D larger by 1.25 and 1.7, a = 5:", [[worst_of([(row(k, 5, g, x), g) for g in RANGE if g * x * x <= 2.0 ** 26]) for k in range(3)] for x in (1.25, 1.7)])
ratio = lambda k, xs: max(row(k, a, g, x) / row(k, a, g, 1) for x in xs for a in (0.0036, 5) for g in RANGE if g * x * x <= 2.0 ** 26)
print("  rows 1 and 2 over their values at the same Gamma, from 3 to 2^26 over the squared factor: at most", [up(ratio(k, np.arange(1.05, 5.01, 0.05))) for k in (0, 1)],
      "for factors 1.05 to 5, and", [up(ratio(k, [5])) for k in (0, 1)], "at 5; control, row 2 improves at a factor 6:", ratio(1, [6]) < 1)
print("  rows 1 and 2 at Gamma = 1, a = 5, factors 1, 4 and 5:", [[up(row(k, 5, 1, x)) for x in (1, 4, 5)] for k in (0, 1)])
print("signs proved at 2^26, 2^27, 2^28.5, 2^30 (a = 5, typical, bulk):", [f"{0.5 * math.log2(1 + 2.0 ** i) - theorem1(5, 2.0 ** i, 142, RHO)[0]:.3f}" for i in (26, 27, 28.5, 30)])
print("  the same at the centre zero, box:", [f"{0.5 * math.log2(1 + 2.0 ** i) - theorem1(5, 2.0 ** i, 0, BOX)[0]:.3f}" for i in (26, 27, 28.5, 30)])
print(f"share of passes lost at a = 5, J = 2^10 and 2^20: {22 * 2 ** 10 * 5 / 0.01 ** 2 / PASSES:.0e}, {22 * 2 ** 20 * 5 / 0.01 ** 2 / PASSES:.0e}")
print(f"Gaussian simulator, loss 7: {(7 / (PASSES * K) + math.sqrt(7 / (PASSES * K))) / math.log(2):.1e}")
dl = 1.0022 - 1 + 2.0 ** -139
print(f"one batch: distance {dl:.5f}, share lost {11 * dl / (1 - 0.05 ** 2):.4f}, signs short {up(max(theorem1(dl / 0.975, g, 0, BOX, t=0.05)[0] for g in RANGE))}")
s_eff = 6.2 ** 2 * 2 / (6.2 ** 2 + 2)
e_int = 2 * math.exp(-2 * math.pi ** 2 * s_eff)
print(f"integers: factor {e_int:.1e}, rise of the root {math.sqrt(2.0 ** 63 * K) * e_int * 2:.1e}, 6.2 steps at 2^{math.log2(1 / (6.2 * DMAX) ** 2):.1f}, "
      f"added signs at 2^18, 2^20: {DMAX ** 2 * 2 ** 18 / math.log(2):.4f}, {DMAX ** 2 * 2 ** 20 / math.log(2):.4f}")
lat = np.log2(math.sqrt(2 * math.pi * math.e) / D)
ball = lat.mean() + math.log2(65 / math.sqrt(K))
tail = K / 2 * (65 ** 2 / K - 1 - math.log(65 ** 2 / K)) / math.log(2)
print(f"lattice nonce: entropy {lat[0]:.1f} and {lat[-1]:.1f} bits, mean {lat.mean():.1f}; cut at 65: {ball:.1f} bits, tail 2^-{tail:.0f}, "
      f"pass constant {math.exp(-65 * 0.05226):.3f}; it wins from 2^{2 * lat[-1]:.1f} and 2^{2 * lat.mean():.1f}")
left = lat.mean() - math.log2(8380417) * 1536 / K
print(f"given the commitment: {left:.2f} bits, which wins from 2^{2 * left:.1f}")
claim = 20 - theorem1(1, 2.0 ** 40, 142, RHO, ripples=False)[0]
print(f"control, ripple term dropped at 2^40: claims {claim:.2f} bits, at most the lattice nonce's: {claim <= lat.mean()}")
om = norm.sf(9)
lam_clip = (math.sqrt(moulin) + 4 * math.sqrt(2.0 ** 60 * om / 0.99)) ** 2
print(f"clip: tail 2^{math.log2(om):.1f}, exponent {lam_clip:.1f} (at 2^63 attempts {(math.sqrt(moulin) + 4 * math.sqrt(2.0 ** 63 * om / 0.99)) ** 2:.0f}); unit keys at Y = 555: {555 * math.sqrt(TAU * 161 / 160) * DMAX:.2f} against {9 * 0.05226:.2f}")
SX = math.sqrt(472433829120)  # Moulin's nonce deviation; a unit key shifts the nonce by 2 g_2 c (specs/moulin-signing.md, section 2: g_2 = 20 and 24, B = 0.05226282 and 0.06271583)
print("  the same at Moulin's own widths, small and large set:", ", ".join(f"{555 * math.sqrt(TAU) * 2 * g / SX:.2f} against {9 * b:.2f}" for g, b in ((20, 0.05226282), (24, 0.06271583))))

# Keys outside Sigma (Chernoff bounds; the uniform distribution on [-4,4] is sub-Gaussian at its variance).
sq = np.arange(-4, 5) ** 2
ls = np.linspace(1e-4, 0.2, 4000)
chern = lambda n, t: math.exp(np.min(n * np.log(np.exp(np.outer(ls, sq)).mean(1)) - ls * t))
x = 155 ** 2 / (256 * 20 / 3)
out = chern(K, 142 ** 2) + 11 * chern(256, 47 ** 2) + 1408 * math.e * x * math.exp(-x)
print(f"keys outside Sigma at most {out:.3f}; norm over 142 at most {chern(K, 142 ** 2):.4f}")

# The product of characteristic functions on [2 pi / 9, 128], on a grid with a Lipschitz margin.
cap = math.log(9 * math.sin(math.pi / 9))
lip, tot, margin = math.sqrt(2 * (20 / 3) * cap), 512 / math.pi + 1, 10.0
step_r, step_a = margin / (lip * tot), margin / (lip * tot * 128)
cosines = np.cos(np.pi * np.arange(256)[None, :] / 256 - np.arange(0, np.pi / 512 + step_a, step_a)[:, None])
gauge = lambda th: np.minimum(10 / 3 * ((th + np.pi) % (2 * np.pi) - np.pi) ** 2, cap)
least = min(gauge(r * cosines).sum(1).min() for r in np.arange(2 * np.pi / 9, 128 + step_r, step_r)) - margin
print(f"exponent of the product at least {least:.0f}")
draws = np.random.default_rng(2).integers(-4, 5, (400000, 256)).astype(np.float32)
for name, angle in (("a root of X^256 + 1", 5 * np.pi / 256), ("control, the point i", np.pi / 2)):
    re, im = draws @ np.cos(angle * np.arange(256)).astype(np.float32), draws @ np.sin(angle * np.arange(256)).astype(np.float32)
    print(f"small ball at {name}: mean below twice the bound {np.exp(-1e3 * (np.round(re, 3) ** 2 + np.round(im, 3) ** 2) / 128).mean() <= 2 / (1 + 40e3 / 3)}")


def theorem7(loss, gamma, share, average, rho=RHO, g=0.05, t=0.99, j_all=2.0 ** 63):
    al, best = gamma / (1 + gamma), None
    ys = 10 ** np.linspace(0, 5, 400)
    small = 1 / (1 + 40 * ys / 3) + math.exp(-165) + np.exp(-2.0 ** 19 / ys)
    room = math.exp(-loss / share if average else -loss)
    for n, part in itertools.product((2, 3, 4, 6, 8, 12, 16), (0.05, 0.1, 0.15, 0.2, 0.3, 0.4)):
        q = share * (1 - part) * room * 0.999 * (1 / D) / (1 / D).sum()
        b2 = np.array([(128 / ys * np.log(qq / (128 ** (1 / n) * small))).max() for qq in q]) * 0.999
        if b2.min() <= 0:
            continue
        big = 620 * math.sqrt(n) / al
        rc = 16 * big * math.sqrt(n * (D ** 4).sum())
        w2, s2 = (188 * D / al) ** 2, 4 * n * D ** 2 * b2 / al ** 2
        c = math.exp(ln_c(284 / al, VE * big ** 2, rho + g * RHO + 2 * rc, g) + 128 * n * VE * w2.sum())
        lam = -n * math.log(part * room)
        e = short(c * (2048 * lam / t * (np.pi ** 2 / (2 * s2) + 0.5).sum() + 256 * n * j_all * ripple((1 + gamma + g ** -2) * w2 + s2).sum()))
        best = e if best is None else min(best, e)
    return best


print("Table 2: columns L = 1, 3, 5")
for name, share, avg in (("each key, share 0.1", 0.1, False), ("each key, share 0.9", 0.9, False), ("average, share 0.9", 0.9, True)):
    print(" ", name, [up(max(theorem7(l, 2.0 ** i - 1, share, avg) for i in range(2, 14))) for l in (1, 3, 5)])
for gamma in (3, 160):
    print(f"  L = 5, share 0.1, Gamma {gamma}, radius times 1, 2 and the box:", [up(theorem7(5, gamma, 0.1, False, rho=r)) for r in (RHO, 2 * RHO)],
          "empty" if theorem7(5, gamma, 0.1, False, rho=BOX) > 20 else "not empty")
for x in (1.05, 1.25, 1.7, 3):
    print(f"  D larger by {x}, Gamma under 2^13 over the squared factor:",
          [[worst_of(larger(x, lambda: [(theorem7(l, 2.0 ** i - 1, share, avg, rho=RHO), 2.0 ** i - 1) for i in range(2, 14) if 2.0 ** i * x * x <= 2.0 ** 13])) for l in (1, 3, 5)]
           for share, avg in ((0.1, False), (0.9, False), (0.9, True))])

mp.dps = 120


def theorem8(gamma, j_batch, kappa, orbit, width, j, a, l, p0=mpf("0.58")):
    al = mpf(gamma) / (1 + gamma)
    e2 = TAU / mpf(width) ** 2 / al ** 2
    v1, r1 = e2 * (al * gamma + kappa ** 2), gamma * e2 / 2
    v, o1 = j * v1, p0 / (1 - p0) * (exp(e2 * kappa ** 2 / 2) - 1)
    oj, m = (1 + o1) ** j - 1, lambda i: exp(i * i * v1 / 2)
    mu2 = (m(2) + 1) / 2 - 2 * m(1) + 1 + r1 ** 2 + o1 ** 2
    mu4 = (m(4) + 4 * m(2) + 3) / 8 - (m(3) + 3 * m(1)) + 3 * (m(2) + 1) - 4 * m(1) + 1 + r1 ** 4 + o1 ** 4
    r = (oj * exp(j_batch * mu2 / 2) + sqrt(exp(j_batch * mu2) - 1)) * sqrt((exp(2 * v) - 1) / 2) + sqrt((exp(2 * v) - 1) / 2 - 2 * v * exp(v / 2) + v)
    t = sqrt(3) * v * sqrt(mpf(a) ** (2 - l) * (1 + oj) ** l * exp(l * l * v / 2) * exp(j_batch * binomial(l, 2) * sqrt(mu4) * (1 + o1) ** l * exp(l * l * v1)))
    need = 2 * log(100 * (orbit - 1)) * p0 * j_batch / (mpf(2) ** 59 * sin(pi / orbit) ** 2)
    return (need * (a + 1) * exp(j * r1) + r * r + t / 2) / (p0 * j * e2) / log(2)


print("Table 3: rows Gamma, columns J = 1, 32, 1024")
table3 = lambda gamma, x=1: [float(min(max(theorem8(gamma, jb, 10, 512, w / x, 2 ** i, a, l) for w in (124000, 24500))
                                       for i in range(11) if 2 ** i <= jb for a in (1.5, 2, 4) for l in (20, 40, 80, 160))) for jb in (1, 32, 1024)]
for gamma in (2, 6, 30, 160, 1024):
    free = [(e * math.log(2) + math.sqrt(e * math.log(2))) / math.log(2) for e in table3(gamma)]
    print(" ", gamma, [up(e) for e in table3(gamma)], "without full variance", [up(e) for e in free])
for x in (1.25, 1.7, 3, 5):
    print(f"  D larger by {x}, the same five rows:", [[worst_of([(e, gamma)]) for e in table3(gamma, x)] for gamma in (2, 6, 30, 160, 1024)])

# Lemma 3: the common point, and the distribution of the moved challenge.
rng = np.random.default_rng(1)


def mul(a, b):
    c = np.concatenate([np.convolve(a, b), [0]])
    return c[:len(a)] - c[len(a):]


def moved(c, a, b, sign):
    k = c.copy()
    if c[a] == 0:
        k[b] = 0
    k[a] = sign
    return k


bad = swapped = 0
for _ in range(200):
    c = np.zeros(256, int)
    sup = rng.choice(256, TAU, replace=False)
    c[sup] = rng.choice([-1, 1], TAU)
    s, s1 = rng.integers(-4, 5, 256), rng.integers(-4, 5, 256)
    d, a, b = s - s1, rng.integers(256), rng.choice(sup)
    kp, km = moved(c, a, b, 1), moved(c, a, b, -1)
    h = mul(kp - km, d) // 2
    far = max(np.linalg.norm(mul(kp - c, s) - h), np.linalg.norm(mul(km - c, s) + h)) > np.linalg.norm(s) + np.linalg.norm(s1) + 1e-9
    bad += int((mul(kp - c, d) - h != mul(km - c, d) + h).any() or far)
    swapped += int((mul(kp - c, d) + h != mul(km - c, d) - h).any())
counts = lambda fixed: Counter(tuple(moved(np.array([dict(zip(sup, sg)).get(i, 0) for i in range(6)]), a, b, sign))
                               for sup in itertools.combinations(range(6), 3) for sg in itertools.product((-1, 1), repeat=3)
                               for b in (sup[:1] if fixed else sup) for a in range(6) for sign in (1, -1)).values()
print(f"Lemma 3: {bad} faults in 200; control with signs swapped {swapped}; uniform {len(set(counts(False))) == 1}; control with a fixed b {len(set(counts(True))) == 1}")


# The largest exponent over all challenges: the 49 largest coefficients of sum_k D_k x_k^* s_k / alpha.
tops = []
for _ in range(100):
    al = 160 / 161
    acc = sum(D[k] / al * mul(np.concatenate([x[:1], -x[:0:-1]]), rng.integers(-4, 5, 256).astype(float))
              for k in range(11) for x in [rng.normal(0, math.sqrt(al), 256)])
    tops.append(np.sort(abs(acc))[-TAU:].sum())
print(f"largest exponent over challenges, mean {np.mean(tops):.2f} over {len(tops)} draws, from {min(tops):.2f} to {max(tops):.2f}; noise in lattice steps at 160: {1 / (math.sqrt(161) * DMAX):.0f}")


# Lemma 4 in one coordinate, by quadrature.
def lemma4(points, weights, gamma, w, const=np.pi ** 2 / 2, half=0.5, offset=True, rho=6.0, g=0.1):
    ab = 1 / (1 + gamma)
    h = min(math.sqrt(ab) / 12, w / 40, 0.004)
    y = np.arange(-9, 9, h)

    def psi(x):
        p = np.zeros_like(x)
        for a, m in zip(points, weights):
            lo, hi = np.searchsorted(x, [a - 12 * math.sqrt(ab), a + 12 * math.sqrt(ab)])
            p[lo:hi] += m * norm.pdf(x[lo:hi], a, math.sqrt(ab))
        return np.sqrt(p / norm.pdf(x))

    cut = lambda r: norm.pdf(y) * (norm.cdf((r - y) / g) - norm.cdf((-r - y) / g))
    f, m = psi(y) ** 2, cut(rho)
    t = (f * m).sum() / m.sum()
    left = (f * np.log(np.maximum(f, 1e-300) / t) - f + t).dot(m) * h
    e = np.arange(-math.ceil(w / h) - 1, math.ceil(w / h) + 2) * h / w
    cos2, flat = np.where(abs(e) <= 1, np.cos(np.pi * e / 2) ** 2, 0), np.clip((0.5 - abs(e)) * w / h + 0.5, 0, 1)
    hat, mid = (fftconvolve(cut(rho + w), k / k.sum(), "same") for k in (cos2, flat))
    rip = ripple(np.array([(1 + gamma + g ** -2) * w * w]))[0] * (f * hat).sum() * h if offset else 0
    return left, math.exp(VE * w * w / 2) * (rip + (const / w ** 2 + half) * ((psi(y + w / 2) - psi(y - w / 2)) ** 2 * np.maximum(mid, 0)).sum() * h)


worst = 0
for _ in range(60):
    gamma, w = 10 ** rng.uniform(0, 3.5), 10 ** rng.uniform(-1.6, -0.7)
    if rng.random() < 0.3:
        pts = rng.normal(0, rng.uniform(0.3, 2), rng.integers(1, 30))
        wts = rng.dirichlet(np.ones(len(pts)))
    else:
        st = w * rng.choice([1, 0.5, 1.03])
        pts = np.arange(-7, 7, st) + rng.uniform(0, st)
        wts = norm.pdf(pts, rng.choice([0, 0.02]), math.sqrt(gamma / (1 + gamma)) * rng.choice([1, 0.97, 1.05]))
        wts /= wts.sum()
    left, right = lemma4(pts, wts, gamma, w)
    worst = max(worst, left / right if left > 1e-11 else 0)
comb = np.arange(-7, 7, 0.1)
comb_w = norm.pdf(comb, 0, math.sqrt(1e4 / (1 + 1e4)))
l1, r1 = lemma4(comb, comb_w / comb_w.sum(), 1e4, 0.1, offset=False)
fine = np.arange(-8, 8, 0.01)
fine_w = norm.pdf(fine, 0.01, math.sqrt(100 / 101))
l2, r2 = lemma4(fine, fine_w / fine_w.sum(), 100, 0.02, const=1.9, half=0)
print(f"Lemma 4: holds in 60 cases {worst <= 1}; controls: no offset term on a comb {l1 <= r1}, constant 1.9 {l2 <= r2}")

# Theorem 8, steps 2 and 6, in Z[X]/(X^2 + 1) with challenges +-X^j, by quadrature. The information bound is empty where the
# gap is not positive. The orbit bound holds for any four vectors, so it tests the constant 1/2 alone, and 0.51 is its control.
grid = np.arange(-8, 8, 0.02)
zz = np.stack(np.meshgrid(grid, grid, indexing="ij"), -1)
turn = lambda u, j: np.array([[1, 0], [0, 1], [-1, 0], [0, -1]][j % 4], float) * u


def distance(points, weights, gamma, u, i):
    ab = 1 / (1 + gamma)

    def root(shift):
        x = zz - shift
        f = [sum(m * norm.pdf(x[..., k], a, math.sqrt(ab)) for a, m in zip(ps, ms)) / norm.pdf(x[..., k]) for k, (ps, ms) in enumerate(zip(points, weights))]
        return np.sqrt(f[0] * f[1] * norm.pdf(zz[..., 0]) * norm.pdf(zz[..., 1]))

    return np.mean([((root(turn(u, j)) - root(turn(u, j + i))) ** 2).sum() * 0.02 ** 2 for j in range(4)])


for gamma, levels in ((6, (2, 2)), (30, (2, 6)), (30, (3, 3)), (6, (12, 12))):
    rule = [np.polynomial.hermite_e.hermegauss(n) for n in levels]
    pts, wts = [r[0] * math.sqrt(gamma / (1 + gamma)) for r in rule], [r[1] / r[1].sum() for r in rule]
    u, gap = 1e-3, 0.5 * math.log(1 + gamma) - sum(map(math.log, levels)) / 2
    far, near = distance(pts, wts, gamma, u, 2), distance(pts, wts, gamma, u, 1)
    false_gap = 0.5 * math.log(1 + gamma) - math.log(2)
    print(f"Theorem 8 toy, Gamma {gamma}, levels {levels}: information bound {far >= 2 * gap * u * u if gap > 0 else 'empty'}, "
          f"orbit bound {near >= 0.5 * far * (1 - 1e-9)}, control with 0.51 {near >= 0.51 * far}, "
          f"bound as if one sign a coordinate {far >= 2 * false_gap * u * u}")
