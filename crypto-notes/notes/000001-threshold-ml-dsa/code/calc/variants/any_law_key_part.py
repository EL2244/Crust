"""The counts of "Pieces that read the key part" in section 6 of proofs/lower-bounds/any-law.md. An estimate, with no proof.

Run:  python3 any_law_key_part.py   (about twenty seconds)

Each of T parties has a shift of b = sqrt(T) b0 deviations. The weight has height 1/d on the share d of the challenges with the largest
<a, c>. At an error of eps for each accepted response, a party's rate is at most 1 / ((1 - x) (mean weight - eps / (x d))). With a flat H and c scaled to a unit vector e, the
mean weight is the chance that g + b e lies within the cap's angle of e, over d. For |g|^2 fixed at its mean this is a ratio of two caps.
For a normal g, a change of variable gives exp(-b^2 / 2) times the mean of exp(b <g, e>) over the challenges under the weight, so the gain
for each unit of b is the mean of <g, e> there. On real challenges (49 signs among 256 places) a saddle point gives this mean.
"""
import sys
from math import comb, exp, log, sqrt

import numpy as np
from scipy import optimize, special

N, TAU, B0, EPS = 256, 49, 0.02028, 2.0**-64


def cap(u, n=N):
    """The share of the sphere in n dimensions whose cosine with a fixed direction is at least u > 0."""
    return special.betainc((n - 1) / 2, 0.5, 1 - u * u) / 2


def gain(b, d, n=N, size=1.0):
    """ln of the mean weight. With |g| = r and cosine v between g and e, the cosine of g + b e is (r v + b) / sqrt(r^2 + 2 r b v + b^2)."""
    u = optimize.brentq(lambda t: log(cap(t, n)) - log(d), 1e-3, min(0.95, 12 / sqrt(n)))
    r = sqrt(size * n)
    v = optimize.brentq(lambda t: (r * t + b) / sqrt(r * r + 2 * r * b * t + b * b) - u, 1e-6, u)
    return log(cap(v, n) / d)


def attempts(t, n=N):
    """The best count over the share d. For a mean weight w the best x is sqrt(eps / (d w)), and the inverse of the rate is then w (1 - x)^2."""
    b = sqrt(t) * B0

    def lost(k):
        w = gain(b, exp(k), n)
        return -(w + 2 * log(1 - sqrt(EPS / exp(k + w))))
    best = optimize.minimize_scalar(lost, bounds=(-43, -25), method="bounded")
    return exp(-t * best.fun), best.x / log(2), gain(b, exp(best.x), n) / b


def real_mean(g, d, tau=TAU):
    """The mean of <g, c> / sqrt(tau) over the share d of challenges where it is largest, by a saddle point."""
    def cgf(s):
        e = np.zeros(tau + 1)
        e[0] = 1
        for c in np.cosh(s * g / sqrt(tau)):
            e[1:] += c * e[:-1].copy()
        return log(e[tau] / comb(len(g), tau))
    h = 1e-3
    one = lambda s: (cgf(s + h) - cgf(s - h)) / (2 * h)
    two = lambda s: (cgf(s + h) - 2 * cgf(s) + cgf(s - h)) / h**2

    def tail(s):
        z = s * sqrt(two(s))
        return cgf(s) - s * one(s) + z * z / 2 + special.log_ndtr(-z)
    s = optimize.brentq(lambda s: tail(s) - log(d), 0.2, 30)
    z = s * sqrt(two(s))
    return one(s) + sqrt(two(s)) * (exp(-z * z / 2 - special.log_ndtr(-z)) / sqrt(2 * np.pi) - z)


good = True


def check(name, ok, control):
    global good
    good &= ok and not control
    print("ok  " if ok and not control else "FAIL", name)


print("T | attempts | log2 of the share d | gain of one party for each unit of b")
rows = {t: attempts(t) for t in (9, 13, 17)}
for t, (a, k, s) in rows.items():
    print(f"{t} | {a:,.0f} | {k:.1f} | {s:.2f}")
d = 2.0 ** rows[17][1]
rng = np.random.default_rng(1)
means = [real_mean(rng.standard_normal(N), d) for _ in range(200)]
print(f"real challenges, normal entries, the share of T = 17: gain {np.mean(means):.2f} for each unit of b (200 draws, error {np.std(means) / sqrt(200):.2f}); on the sphere, before the term in b^2: {rows[17][2] + sqrt(17) * B0 / 2:.2f}")
b = sqrt(17) * B0
f = [gain(b, d, size=s) for s in np.linspace(0.25, 4, 16)]
second = lambda v: np.diff(np.exp(v), 2)
check("the mean weight is convex in |a|^2 from a quarter to four times its mean; control: its inverse is not", (second(f) > 0).all(), (second([-x for x in f]) > 0).all())
big = gain(b, special.ndtr(-8.0), n=10**7)
flat = lambda k: special.log_ndtr(b - k) - special.log_ndtr(-k)
check("in many dimensions the ratio is that of two normal tails; control: tails cut at 7.7", abs(big - flat(8.0)) < 1e-3, abs(big - flat(7.7)) < 1e-3)
g = rng.standard_normal(N)
draws = np.sort([rng.choice((1.0, -1.0), TAU) @ g[rng.choice(N, TAU, replace=False)] / sqrt(TAU) for _ in range(200000)])
top = draws[-2000:].mean()
check(f"the saddle point meets the mean over the top 1% of 200,000 sampled challenges ({top:.2f}) within 2%; control: the top 3%",
      abs(real_mean(g, 0.01) / top - 1) < 0.02, abs(real_mean(g, 0.03) / top - 1) < 0.02)
sys.exit(0 if good else 1)
