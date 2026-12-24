"""Theorem 14 of proofs/lower-bounds/reject-gap.md: its weights and its bound (shared by reject-gap-reads.py and reject-widths.py).

A weight is w phi = q^2 N(centre, variance), where q is the Lagrange polynomial at the largest of 'nodes' Gauss nodes.
Each weight gives a bound. The ones listed are the best of 480 tried for each theta at the reference widths.
"""
import math
from mpmath import mp, mpf
from numpy.polynomial import hermite_e

mp.dps = 120
B0, GAMMA, EPS, TAU = 0.020277, 0.96465, 2.0 ** -64, 49
RATIOS = (6.3 ** 2 / 124000 ** 2, 1.41 ** 2 / 24500 ** 2)      # variance of the key part over that of the nonce, on each block
LEVELS = (0.05, 0.065, 0.08, 0.1, 0.12, 0.14, 0.16, 0.2)      # values of chi bar
WEIGHTS = {0.1: [(11, 0.95, 0), (12, 0.93, 0), (13, 0.9789, 0), (15, 0.9789, 0)],         # (nodes, variance, centre)
           0.2: [(12, 0.86, 0.5), (13, 0.86, 0.25), (16, 0.86, 0), (14, 0.9222, 0.5), (18, 0.9556, 0)],
           0.3: [(15, 0.79, 0.5), (19, 0.79, 0), (14, 0.8765, 1), (17, 0.8765, 1)],
           0.5: [(20, 0.65, 0.5), (18, 0.65, 1), (19, 0.65, 1), (15, 0.7667, 1.5), (20, 0.7667, 1), (23, 0.75, 0.5)]}
REACH, MARGIN = 60, 0.5
rises = []


def times(a, b):
    out = [mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def hermite(m):
    """He_m in monomials."""
    return [mpf((-1) ** ((m - n) // 2) * (math.factorial(m) // (2 ** ((m - n) // 2) * math.factorial((m - n) // 2) * math.factorial(n))))
            if (m - n) % 2 == 0 else mpf(0) for n in range(m + 1)]


def lagrange(nodes):
    """He_nodes divided by (u - its largest root), in monomials."""
    p, x = hermite(nodes), mpf(float(hermite_e.hermeroots([0] * nodes + [1]).max()))
    for _ in range(9):
        x -= mp.polyval(p[::-1], x) / mp.polyval([i * v for i, v in enumerate(p)][:0:-1], x)
    q, carry = [mpf(0)] * nodes, mpf(0)
    for i in range(nodes, 0, -1):
        carry = p[i] + carry * x
        q[i - 1] = carry
    return q


def to_hermite(p):
    c = [mpf(0)] * len(p)
    for n, v in enumerate(p):
        for k in range(n // 2 + 1):
            c[n - 2 * k] += v * (math.factorial(n) // (2 ** k * math.factorial(k) * math.factorial(n - 2 * k)))
    return c


def from_hermite(c):
    p = [mpf(0)] * len(c)
    for m, v in enumerate(c):
        for n, h in enumerate(hermite(m)):
            p[n] += v * h
    return p


def affine(p, s, t):
    """p(s u + t)."""
    out = [mpf(0)]
    for v in reversed(p):
        out = times(out, [t, s])
        out[0] += v
    return out[:len(p)]


def log_sup(p, centre, sd):
    """ln sup of |p(u)| N(y; centre, sd^2) / phi(y) at y = centre + sd u: the largest value on a grid of step 1/4, plus the
    margin. It also records how far a grid of step 1/32 rises above the coarse one."""
    whole, centre, sd = [int(v * mpf(2) ** 700) for v in reversed(p)], float(centre), float(sd)
    values = []
    for i in range(-32 * REACH, 32 * REACH + 1):
        s = 0
        for n, v in enumerate(whole):
            s = s * i + (v << (5 * n))
        u = i / 32
        values.append(math.log(abs(s) + 1) - (700 + 5 * (len(p) - 1)) * math.log(2) - u * u / 2 + (centre + sd * u) ** 2 / 2 - math.log(sd))
    coarse = max(values[::8])
    assert values[0] < values[64] < coarse - 5 and values[-1] < values[-65] < coarse - 5      # it falls at both ends
    rises.append(max(values) - coarse)
    return coarse + MARGIN


def undo(c, centre, sd, theta, damping=1):
    """g with T g = w, for w phi = (sum c_m He_m(u)) N(centre, sd^2): its Hermite coefficients, centre and deviation."""
    sd_g = mp.sqrt((sd * sd - (1 - theta)) / theta)
    r = mp.sqrt(theta) * sd_g / sd * damping
    return [v / r ** m for m, v in enumerate(c)], centre / mp.sqrt(theta), sd_g


def log_range(c, centre, sd, theta):
    """ln(2 sup |g|)."""
    h, centre_g, sd_g = undo(c, centre, sd, theta)
    return log_sup(from_hermite(h), centre_g, sd_g) + math.log(2)


def log_omega(c, centre, sd, chi):
    """ln E w(N) exp(-chi N), from E He_m(U) exp(-s U) = (-s)^m exp(s^2 / 2)."""
    return float(-chi * centre + (chi * sd) ** 2 / 2 + mp.log(sum(v * (-chi * sd) ** m for m, v in enumerate(c))))


def square(nodes):
    q2 = times(lagrange(nodes), lagrange(nodes))
    c = to_hermite(q2)
    return [v / c[0] for v in q2], [v / c[0] for v in c]


def weight(nodes, variance, centre, theta):
    """ln sup w, ln(2 sup |g|), ln |w|^2, ln(2 sup |g_2|) and ln Omega at each level. The second form is None if it does not apply."""
    sd, centre, theta = mp.sqrt(mpf(variance)), mpf(centre), mpf(theta)
    q2, c = square(nodes)
    precision = 2 / sd ** 2 - 1                                # w^2 phi = scale q^4 N(centre2, 1 / precision)
    sd2, centre2, second = 1 / mp.sqrt(precision), 2 * centre / sd ** 2 / precision, None
    if sd2 ** 2 > 1 - theta:
        scale = sd2 / sd ** 2 * mp.exp(-centre ** 2 / sd ** 2 + centre2 ** 2 * precision / 2)
        c2 = [scale * v for v in to_hermite(affine(times(q2, q2), sd2 / sd, (centre2 - centre) / sd))]
        if log_omega(c2, centre2, sd2, mpf(max(LEVELS))) <= float(mp.log(c2[0])):
            second = float(mp.log(c2[0])), log_range(c2, centre2, sd2, theta)
    return log_sup(q2, centre, sd), log_range(c, centre, sd, theta), second, {chi: log_omega(c, centre, sd, mpf(chi)) for chi in LEVELS}


def tail(t, level, ratios):
    """Chernoff's bound on Pr[chi(y + v) > level] at the worst spectrum of a challenge."""
    a1, a2 = (t * x * TAU ** 2 for x in ratios)
    wide = 1 + max(a1, a2)
    steps = ((0.01 + 0.989 * i / 199) / (2 * wide * max(a1, a2)) for i in range(200))
    return math.exp(min(-s * level ** 2 - 128 / TAU * (5 * math.log1p(-2 * s * wide * a1) + 6 * math.log1p(-2 * s * wide * a2)) for s in steps))


def bound(w, t, adv, error=EPS, b0=B0, gamma=GAMMA, ratios=RATIOS):
    """ln(1/p) by Theorem 14, the better of its two forms at the best level."""
    sup_w, range_g, second, omega = w
    best, eps = 0.0, 1.011 * error
    for level, log_om in omega.items():
        eps_chi = tail(t, level, ratios)
        p0, kappa = 0.4 - eps_chi, min(2, -log_om / level * math.sqrt(gamma * t) * b0)
        if eps_chi > 0.004 or kappa <= 0:
            continue
        s0 = (1 - math.sqrt(eps)) ** 2 - adv * (1 + math.exp(range_g)) / p0
        s = (math.sqrt(s0) - math.sqrt(eps * math.exp(sup_w))) ** 2 if s0 > eps * math.exp(sup_w) else 0.0
        if second and (1 + math.sqrt(eps)) ** 2 + adv / p0 <= 1.02:
            norm2, range_g2 = map(math.exp, second)
            s = max(s, s0 - math.sqrt(eps) * (math.sqrt(norm2 / p0) + math.sqrt(1.02 * norm2 + adv * range_g2 / p0)))
        if s > 0:
            best = max(best, -t * math.log(max(0.4, math.exp(-kappa) / s + eps_chi)))
    return best
