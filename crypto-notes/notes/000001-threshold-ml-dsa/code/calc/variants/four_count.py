"""Constants for the count of attempts of the stateless signer for four parties (proofs/stateless-four-signing.md).

Run:  python3 four_count.py   (under a minute)

Parts 1 to 5 use exact fractions or interval arithmetic, and each printed bound is rounded outward. Part 6 samples keys and challenges, and sums over views in floating point.
It gives the share of passing views of uniform keys, tests the lemma on this share at a key near both limits of the key test, and shows a key outside the test that needs more than 128 attempts.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np
from mpmath import iv

iv.prec = 120
q, G, G2, BETA, HALF = 8380417, 523776, 261888, 196, 4096
LOW, HIGH0, HIGH1 = 3728, 1696, 1632  # (T1) is [LOW, q - LOW), and (T3) is [HIGH0, q - HIGH1)
W1, W3 = q - 2 * LOW, q - HIGH0 - HIGH1
NORM, PEAK = 676 * 2**24, 10304 * 2**24  # the key test
A, B, C, OM = 10500, 3800, Fr(1, 56500), Fr(1, 9000)  # phi(x) = A + C x^2 - B cos(OM x)
A1, B1 = Fr(55, 100), Fr(161, 10**11)  # phi'(x)^2 <= A1 + B1 x^2
A2, B2, U = Fr(1, 10**6), Fr(6123, 10**7), Fr(49, 2)  # the binomial tail is at most A2 + B2 (theta n1 - U)_+^2
ALPHA = Fr(118, 1000)
bad = []


def I(x): return iv.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else iv.mpf(x)
def lt(x, y): return bool(I(x).b < I(y).a)
def up(x, d=4): return "%.*f" % (d, np.ceil(float(x.b) * 10**d + 1e-9) / 10**d)
def down(x, d=4): return "%.*f" % (d, np.floor(float(x.a) * 10**d - 1e-9) / 10**d)
def lg(x): return iv.log(x) / iv.log(2)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def marked(psi, w1, e):
    """The two conditions of (T2), as the specification prints them."""
    y = psi + w1 - 8 * G
    return (y + 576) // 16 + e > G2, -((572 - y) // 16) + e <= -G2


print("1. One attempt")
t1, tau, kappa = (I(W1) / q) ** 1536, (I(W3) / q) ** 1280, (I(2**23) / q) ** 1280
print("     (T1) passes with at least %s, (T3) with %s to %s, kappa is at most %s" % (down(t1, 5), down(tau, 5), up(tau, 5), up(kappa)))
check("kappa < 3.5 and 3 kappa / 2 < 5.24", lt(kappa, Fr(7, 2)) and lt(3 * kappa / 2, Fr(524, 100)))
zlo, zhi = -((28 - HIGH0) // 8) - G - 500, (q - HIGH1 - 1 + 7) // 8 - G + 504
rlo, rhi = -((8 * G + 60 - LOW) // 16) - 32, (q - LOW - 1 + 15 - 8 * G) // 16 + 36
check("the windows keep z in [%d, %d] and r in [%d, %d], inside the tests of FIPS 204" % (zlo, zhi, rlo, rhi), max(-zlo, zhi) < 2**19 - BETA and max(-rlo, rhi) < G2 - BETA)
ly, lw = (W3 // 8, W3 // 8 + 1), W1 // 16 + 1
s = lambda n, d=q: iv.sin(iv.pi * n / d)
check("intervals of %d or %d values lie under the envelope for y" % ly, all(lt(s(l * n) / s(n), 2**20 * (1 - Fr(n * n, 42))) for l in ly for n in (1, 2))
      and lt(1 / s(3), 2**20 * Fr(17, 20)) and Fr(q, 2) <= 12 * 2**20)
check("two adjacent intervals of at most %d values lie under the envelope for w" % lw, all(lt(2 * s(lw * n, 2 * q) / s(n), G * (1 - Fr(3 * n * n, 2000))) for n in range(1, 11))
      and lt(2 * 16384 / s(16384), G * Fr(1019, 100)) and q <= 33 * G and 10 * lw <= q)
e = np.arange(-49 * HALF, 49 * HALF + 1, dtype=np.int64)
room, fine, cuts = 16 * np.maximum(np.abs(e) - 197, 0), True, True
for w in range(16):
    hi, lo = q - 561 - 16 * e - w, 572 - 16 * e - w
    cuts &= marked(hi, w, e)[0].all() and not marked(hi - 1, w, e)[0].any() and marked(lo, w, e)[1].all() and not marked(lo + 1, w, e)[1].any()
    fine &= not marked(q - LOW - 1 - room, w, e)[0].any() and not marked(LOW + room, w, e)[1].any()
    fine &= not (marked(q - LOW - 1, w, e)[0] & (e <= 197)).any() and not (marked(LOW, w, e)[1] & (e >= -197)).any()
check("the conditions of (T2) read psi' >= q - 561 - 16 e - w1 and psi' <= 572 - 16 e - w1", cuts)
check("(T2) marks at most 16 (|e| - 197) values of the window of (T1), at one end, for all e and w1", fine)
check("control: 16 (|e| - 198) is too few", any(marked(q - LOW - 1 - np.maximum(room - 16, 0), w, e)[0].any() for w in range(16)))

print("2. The share of views that pass (T1) and (T2), for a key that passes the key test")
nw, h = Fr(W1, 16), 64
grid = [(x, iv.cos(I(OM * x)), iv.sin(I(OM * x))) for x in range(0, 49 * HALF + 1, h)]
check("phi(x) >= x - 197 up to 49 * 4096, and phi >= 0", A >= B and all(lt((2 * C + B * OM**2) * h * h / 8, I(A + C * x * x - x + 197) - B * c) for x, c, _ in grid))
dip = (2 * B1 + 2 * (2 * C * 49 * HALF + B * OM) * B * OM**3) * h * h / 8
check("phi'(x)^2 <= 0.55 + 1.61e-9 x^2", all(lt(dip, I(A1 + B1 * x * x) - (I(2 * C * x) + I(B * OM) * sn) ** 2) for x, _, sn in grid))
y0 = I(OM * HALF)
gam = I(Fr(10366, 10000))
check("cos x >= exp(-1.0366 x^2 / 2) at x = 4096 / 9000", lt(iv.exp(-gam * y0**2 / 2), iv.cos(y0)))
mean = Fr(49 * NORM, 1536)
m0 = 1536 * (I(A + C * mean) - B * iv.exp(-gam * I(OM**2 * mean / 2))) / I(nw)
rest = B * OM**3 * HALF * NORM / 6
V = 49 * (iv.sqrt(I(PEAK * (1536 * A1 + 48 * B1 * NORM) / 208)) + I(rest)) ** 2 / I(nw) ** 2
th = (49 * HALF - 197) / nw
M0, V0 = Fr(up(m0, 2)), Fr(up(V, 1))
print("     Gamma has mean at most %s and variance at most %s, and theta = %.5f" % (float(M0), float(V0), th))
top = next(m for m in range(1537) if th * m > U and A2 + B2 * (th * m - U) ** 2 >= 1)
tail = lambda m: sum(comb(m, k) * th**k * (1 - th) ** (m - k) for k in range(56, m + 1))
check("Pr[Bin(n1, theta) >= 56] <= 1e-6 + 6.123e-4 (theta n1 - 24.5)_+^2 for n1 < %d, and the right side is 1 or more from there on" % top, all(tail(m) <= A2 + B2 * max(th * m - U, 0) ** 2 for m in range(top)))
miss = A2 + B2 * (th * M0 + V0 + (M0 - U) ** 2)
share = t1 * I(1 - miss)
print("     (T2) fails after (T1) with at most %s, so the share is at least %s" % (up(I(miss)), down(share)))
placed = [Fr(1)] + [Fr(0)] * 49  # the chance that SampleInBall has placed m terms, over the 248 bytes after the signs
for _ in range(248):
    for m in range(48, -1, -1):
        step = placed[m] * Fr(208 + m, 256)
        placed[m], placed[m + 1] = placed[m] - step, placed[m + 1] + step
cut = sum(placed[:49])
check("p1 * 0.4678 exceeds 0.118 + 2^-11, and 256 bytes miss weight 49 with under 2^-425", miss <= Fr(5322, 10**4) and lt(ALPHA + Fr(1, 2**11) + cut, t1 * I(Fr(4678, 10**4))) and Fr(1, 2**426) < cut < Fr(1, 2**425))

print("3. The chance that a key fails the test")
dom, var = (I(1024 * 8193) / q) ** 1536, Fr(HALF * (HALF + 1), 3)
check("each value of t0 has 1,024 or fewer residues, and (1024 * 8193 / q)^1536 < 5.5", np.bincount((np.arange(q) + HALF - 1) % 8192).max() == 1024 and lt(dom, Fr(11, 2)))


def fails(sc, theta):
    mgf = (1 + 2 * sum(iv.exp(I(sc * theta * Fr(t * t, HALF * HALF))) for t in range(1, HALF + 1))) / (2 * HALF + 1)
    x = I(PEAK / (128 * sc * var))
    return 5.5 * iv.exp(I(1536 / sc) * iv.log(mgf) - I(theta * NORM / HALF**2)), 5.5 * 128 * (x / 12 * iv.exp(1 - x / 12)) ** 6


full, part = fails(Fr(1), Fr(109, 100)), fails(Fr(256, 190), Fr(81, 100))
print("     log2 of the chances, norm and peak: %s and %s for a uniform t, %s and %s on stretches of 190" % tuple(up(lg(x), 1) for x in full + part))
check("a nonzero short polynomial vanishes at 66 roots at most, and a difference on four coefficients has a norm below q", q**67 > 4096**128 and (4 * 8 * 8) ** 2 < q)
d0, dkey = full[0] + full[1], full[0] + full[1] + I(Fr(256, 9**20)) * (part[0] + part[1]) + I(Fr(1, 9**1280))
print("     log2 of the sums: %s for a uniform t, %s for a uniform matrix" % (up(lg(d0), 2), up(lg(dkey), 2)))
check("both are under 2^-129, and 256 / 9^20 < 2^-55", lt(dkey, Fr(1, 2**129)) and 256 * 2**55 < 9**20)

print("4. The reach of a message")


def mgf(lam, a):
    x = iv.exp(lam)
    y, eta = x**16 * a / (1 - (1 - a) * x), ((1 - a) * x) ** 1024
    den = 1 - (1 - tau + tau * eta) * y
    assert lt((1 - a) * x, 1) and lt(0, den)
    return tau * y**4 / den


al, ln2 = I(ALPHA), iv.log(2)
reach = lambda a: (3 + 1 / tau) * (15 + 1 / a)
print("     mean at most %s at the share 0.118, and %s at 0.254" % (up(reach(al), 1), up(reach(I(Fr(254, 1000))), 1)))
check("Phi(ln 2 / 30) <= 2^(128 / 30)", lt(lg(mgf(ln2 / 30, al)), Fr(128, 30)))
check("Phi(ln 2 / 50) <= 2^(128 / 50 - 1 / 5)", lt(lg(mgf(ln2 / 50, al)), Fr(128, 50) - Fr(1, 5)))
check("control: Phi(ln 2 / 29) > 2^(128 / 29)", lt(Fr(128, 29), lg(mgf(ln2 / 29, al))))

print("5. No signature")
none, first = 1024 * lg(1 - tau + tau * (1 - al) ** 1024), 1024 * lg(1 - al * tau + I(Fr(35, 10 * 2**20)))
print("     log2: %s on uniform views, %s from the first attempts of the nonces (%s at the share 0.254)" % (up(none, 1), up(first, 1), up(1024 * lg(1 - I(Fr(254, 1000)) * tau + I(Fr(35, 10 * 2**20))), 1)))
check("under 2^-1359 and 2^-108", lt(none, -1359) and lt(first, -108))

print("6. Samples")
rng = np.random.default_rng(1)
k = np.arange(256)
roots = np.exp(1j * np.pi * np.outer(2 * k + 1, k) / 256)


def stats(t): return (t.astype(float) ** 2).sum(), (np.abs(t @ roots.T) ** 2).sum(axis=0).max()


def run(t, n=1000):
    """Over n challenges: the share of views inside (T1) that pass (T2), by the full sum over psi' and w1, and the mean and variance of Gamma."""
    both = np.concatenate([-t, t], axis=1)
    e = np.array([sum(int(sg) * both[:, 256 - p:512 - p] for p, sg in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49))).ravel() for _ in range(n)])
    rate = sum(np.maximum(16 * e + w + 561 - LOW, 0) + np.maximum(573 - LOW - 16 * e - w, 0) for w in range(16)) / (16 * W1)
    hits = np.zeros((n, 56))
    hits[:, 0] = 1
    for p in rate.T[:, :, None]:
        hits[:, 1:] = hits[:, 1:] * (1 - p) + hits[:, :-1] * p
        hits[:, :1] *= 1 - p
    g = (A + float(C) * e.astype(float) ** 2 - B * np.cos(float(OM) * e)).sum(axis=1) / float(nw)
    return hits.sum(axis=1).mean(), g.mean(), g.var()


def inside(t, r): return stats(t)[0] <= NORM and stats(t)[1] <= PEAK and r[0] >= 1 - miss and r[1] <= M0 and r[2] <= V0


keys = [(rng.integers(0, q, (6, 256)) + HALF - 1) % 8192 - HALF + 1 for _ in range(8)]
runs = [run(t, 500) for t in keys]
lo, hi = (float(t1.a) * f(r[0] for r in runs) for f in (min, max))
print("     eight uniform t: share %.4f to %.4f, mean reach %.2f to %.2f" % (lo, hi, float(reach(hi).a), float(reach(lo).b)))
check("these keys pass the test, and their samples lie inside the bounds of part 2", all(inside(t, r) for t, r in zip(keys, runs)))
cosines = sum(np.cos(np.pi * f * k / 256 + rng.uniform(0, 7, (6, 1))) for f in (5, 37, 71, 99, 133, 167, 201, 239))
edge = next(t for t in (np.clip(np.rint(a * cosines), 1 - HALF, HALF).astype(np.int64) for a in range(2000, 0, -5)) if stats(t)[0] <= NORM and stats(t)[1] <= PEAK)
wide = (HALF - 1) * rng.choice([-1, 1], (6, 256))
for name, t in (("eight cosines, near both limits", edge), ("values 4095 with random signs", wide)):
    (n2, pk), r = stats(t), run(t)
    print("     %s: norm %.0f, peak %.0f (in 2^24), share after (T1) %.3f, Gamma with mean %.1f and variance %.0f" % ((name, n2 / 2**24, pk / 2**24) + r))
    if t is wide:
        check("control: this key fails the test, and its mean reach of about %.0f exceeds 128" % round(float(reach(t1 * r[0]).a), -1), n2 > NORM and lt(128, reach(t1 * r[0])))
    else:
        check("this key passes the test, and its samples lie inside the bounds of part 2", inside(t, r))
n, ta = 200000, float(tau.a)
nonces = rng.geometric(ta, n) + 3
R = 16 * nonces + rng.negative_binomial(nonces, float(ALPHA))
emp, want = np.mean(2.0 ** (R / 50)), float(mgf(ln2 / 50, al).b)
check("200,000 drawn reaches at the share 0.118 lie within 1% of the mean of part 4, and their mean of 2^(R / 50) within 2% of Phi", abs(R.mean() / float(reach(al).b) - 1) < 0.01 and abs(emp / want - 1) < 0.02)
sys.exit(1 if bad else 0)
