# The wide dummy key for key generation on a chain. The key opens as o = s + K, where K sums the m = f + 1 masks that stay
# hidden, each uniform on [0, 2^34). The last game opens o = d + K for a dummy d with mean zero: +-2^15 on s1, and on s2 a point
# of r + qZ, whose residue r is fixed by t. Printed: log2 of the bits that one run costs, a Renyi divergence at the worst s and r.
# Run: python3 adaptive-gyre-wide-dummy.py
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial, log, log2
import numpy as np

L = np.longdouble
q, W, ETA = 8380417, 2.0 ** 34, 1 / 32


def density(m, x):
    """The sum of m uniform values on [0, 1], read from the nearer end."""
    x = np.minimum(x, m - x)
    out = np.zeros_like(x)
    for k in range(m // 2 + 1):
        out += (-1) ** k * comb(m, k) * np.clip(x - k, 0, None) ** (m - 1)
    return out / factorial(m - 1)


def lift(t):
    """Points r0 - q, r0, r0 + q for r0 = tq, in units of q, with weights of mean zero."""
    return [(t - 1, ETA + max(t, 0)), (t, 1 - 2 * ETA - abs(t)), (t + 1, ETA + max(-t, 0))]


def bits(m, a, s, dummy):
    """log2 E[(P/Q)^(a-1)]/(a-1) for one coefficient. s and the points of the dummy are in units of W."""
    reach = max(abs(p) for p, w in dummy)
    off = np.concatenate([[0], np.geomspace(reach * 2.0 ** -24, 0.5, 500)])
    knots = sorted({k + p for k in range(m + 1) for p in [s] + [p for p, w in dummy]})
    xs = np.unique(np.concatenate([k + sg * off for k in knots for sg in (1, -1)]).astype(L))
    xs = xs[(xs >= s) & (xs <= m + s)]
    mid, dx = (xs[1:] + xs[:-1]) / 2, np.diff(xs)
    f = density(m, mid - s)
    g = sum(L(w) * density(m, mid - L(p)) for p, w in dummy)
    if (g[f > 0] == 0).any():
        return float("inf")
    lr = np.log(f / g)
    u = (a - 1) * lr
    if u.max() > 600:
        return float(np.max(u + np.log(f * dx))) / (a - 1) / log(2)
    excess = np.sum(f * dx * (np.expm1(u) + (a - 1) * np.expm1(-lr)))  # each term is at least 0
    outside = sum(w * (max(s - p, 0) ** m + max(p - s, 0) ** m) for p, w in dummy) / factorial(m)  # mass of Q off the support of P
    return float(np.log1p(excess + (a - 1) * outside)) / (a - 1) / log(2)


def run(m, a, rule=lift):
    one = max(bits(m, a, s / W, [(-2 ** 15 / W, .5), (2 ** 15 / W, .5)]) for s in (0, 15))
    two = max(bits(m, a, s / W, [(p * q / W, w) for p, w in rule(t / 16)]) for s in (-3, 3) for t in (0, 2, 4, 6, 8))
    return 1280 * one, 1536 * two


print("N, m | order | log2 bits a run: s1, s2 | bits at 2^8 and 2^16 runs")
for n in (4, 7, 10, 25):
    m = (n - 1) // 3 + 1
    for a in (2 ** 9, 2 ** 13):
        x, y = run(m, a)
        print(n, m, "| 2^%d |" % log2(a), round(log2(x), 1), round(log2(y), 1), "|", round((x + y) * 2 ** 8, 3), round((x + y) * 2 ** 16, 2))
print("runs at which N = 4 has lost log2(3) bits, order 2^13: 2^%.1f" % log2(log2(3) / sum(run(2, 2 ** 13))))
print("check, variance over W^2 at m = 2, in bits a run:", round(log2(1536 * (2 * ETA + .25) * (q / W) ** 2 / log(2)), 1))
print("control, the centred residue alone (mean not zero), m = 2, 4 at order 2^13, bits a run:",
      [round(run(m, 2 ** 13, lambda t: [(t - 1, ETA), (t, 1 - 2 * ETA), (t + 1, ETA)])[1]) for m in (2, 4)])
print("control, a dummy narrower than the key, m = 2:", bits(2, 2 ** 13, -15 / W, [(k / W, 1 / 29) for k in range(-14, 15)]))
print("the static factor, log2 of the mass of the wider box outside the real one:", round(log2((1280 * 30 + 1536 * 6) / W), 2))

# Exact toy of the step by Jensen's inequality: one coefficient in each block, the residue of the dummy follows s, A and d1.
def toy(a, pick):
    w, p, b, m = 20, 5, 2, 2
    k = {}
    for u in product(range(w), repeat=m):
        k[sum(u)] = k.get(sum(u), 0) + Fr(1, w ** m)
    f = lambda x: k.get(x, 0)
    def g2(r, x):
        r0 = r if r <= p // 2 else r - p
        t = Fr(r0, p)
        e = Fr(1, 8)
        return (e + max(t, 0)) * f(x - r0 + p) + (1 - 2 * e - abs(t)) * f(x - r0) + (e + max(-t, 0)) * f(x - r0 - p)
    xs = range(-1, 2 * w)
    mom = lambda P, Q: sum(P(x) ** a / Q(x) ** (a - 1) for x in xs if P(x))
    worst = 0
    for s1, s2, A in product((-1, 0, 1), (-1, 0, 1), range(p)):
        Q = lambda x, y: sum(Fr(1, 2) * f(x - d) * g2((s2 + A * (s1 - d)) % p, y) for d in (-b, b))
        joint = sum((f(x - s1) * f(y - s2)) ** a / Q(x, y) ** (a - 1) for x in xs for y in xs if f(x - s1) and f(y - s2))
        bound = mom(lambda x: f(x - s1), lambda x: (f(x - b) + f(x + b)) / 2) * pick(mom(lambda y: f(y - s2), lambda y: g2(r, y)) for r in range(p))
        worst = max(worst, joint / bound)
    return float(worst)
print("toy, joint moment over the product bound, largest (at most 1):", round(toy(4, max), 4), " control, best residue in place of the worst:", round(toy(4, min), 4))

# Weights of edges for the lopsided key, as in the lemma on planting for a stock key: the mean of 1/(mass of the values left).
s1 = sorted(sum(c * x for c, x in zip(sg, (1, 2, 4, 8, 15))) // 2 for sg in product((1, -1), repeat=5))
s2 = sorted(sum(c * x for c, x in zip(sg, (1, 1, 2, 2))) // 2 for sg in product((1, -1), repeat=4))
def edge(v, d):
    """The weights 1/max(m - d, 0.17 m) of that lemma, for keys that fail the test with chance d, summed over both ends."""
    mass = [sum(y <= x for y in v) / len(v) for x in range(v[0], v[-1])]
    return 2 * sum(1 / max(m - d, 0.17 * m) for m in mass)
stock = [-(-10 * log2(2816 * edge(list(range(-4, 5)), d) / W) // 1) / 10 for d in (0.104, 0.0095)]
print("edges, log2 of the mean weight: lopsided key, with no test and at F_key = 1.064",
      [round(log2((1280 * edge(s1, d) + 1536 * edge(s2, d)) / W), 1) for d in (0, 1 - 1 / 1.064)],
      " control, stock key, rounded up (the lemma has -15.3 and -16.8)", stock)
assert stock == [-15.3, -16.8]

# All erased masks: the ratio of the masses of a sum of m masks at points g apart, at distance x or more from the ends.
def slope(m, w, x, g):
    p = [Fr(1)]
    for _ in range(m):
        p = [sum(p[max(0, i - w + 1):i + 1]) / w for i in range(len(p) + w - 1)]
    return max(log(p[i + g] / p[i]) for i in range(x, len(p) - x - g))
print("toy, largest ln ratio; bound g(m - 1)/x; control, bound with no factor m - 1:",
      [(round(slope(m, w, x, g), 3), round(g * (m - 1) / x, 3), round(g / x, 3)) for m, w, x, g in ((3, 40, 17, 3), (5, 30, 12, 3), (9, 30, 5, 3))])
