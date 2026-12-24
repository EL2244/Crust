"""The computed steps of Sections G and H: Lemma 15, Facts N1 and N2, Lemma 19 and Theorem H1.

Arithmetic is in double precision. The sweeps bound each quantity over a whole
interval of angles, and add SLACK wherever they evaluate an oscillating function.
"""

from math import asin, ceil, cosh, log, log2, pi, sinh, sqrt, tanh

import numpy as np

SLACK = 1e-6
PHI0 = 1e-3  # smaller angles are treated by rescaling
TRIALS = 200  # later trials are bounded by a geometric series
EXACT = 60  # later trials use only bounds that do not oscillate


def check(name, value, limit):
    print(f"  {name} = {value:.6g} < {limit:g}")
    assert value < limit


def intervals(start, end):
    """Cover [start, end] by intervals whose ends have a ratio of at most 1 + 10^-4."""
    ends = np.geomspace(start, end, ceil(log(end / start) / log(1 + 1e-4)) + 1)
    return ends[:-1], ends[1:]


def moments(trial, first, last_length):
    """Upper bounds on a_k and b_k at k = first, from bounds on (mu, nu, f, h).

    From trial K on, m_k >= 100 and f_k <= 0.55. Then m_(k+1) <= 1.31 m_k, and
    geometric series give a_K <= 3.6 m_K and b_K <= 200 m_K^2.
    """
    assert np.all(trial(TRIALS)[2] <= 0.55)
    a, b = 3.6 * last_length, 200 * last_length**2
    for k in range(TRIALS - 1, first - 1, -1):
        mu, nu, f, h = trial(k)
        a, b = mu + f * a, nu + 2 * h * a + f * b
    return a, b


print("Lemma 15")
a0 = 3.1
beta0 = cosh(a0) ** -2
area = beta0 * (a0 / 2 * sinh(2 * a0) - (cosh(2 * a0) - 1) / 4 - a0**2 / 2)
check("slope / l^2 at l = 101", tanh(a0) / tanh(a0 / 101) / 101, 0.322)
check("beta_0", beta0, 0.00809)
check("l^2 times the integral of f", area, 2.553)
check("failure of the two tests", 2 * beta0 + area / 32, 0.0961)

print("Fact N1")
n = 2**13.7
span = asin(sqrt(0.32)) - asin(sqrt(0.06))
check("d_f / n at the least n", (15.7 * (2.13 * n + 2) / span + 1) / n, 94.53)
beta, chi = 25.5, 1 - 1e-10


def s(theta, steps=10**6):
    """Lower and upper Riemann sums for s(theta), whose integrand decreases."""
    y = np.sinh(beta * np.cos(np.linspace(theta, pi / 2, steps + 1)))
    width = (pi / 2 - theta) / steps
    return y[1:].sum() * width, y[:-1].sum() * width


whole, edge = s(0)[0], s(asin(5.899 / beta))[1]
eps = 1 / (beta * chi * whole)
check("log2 epsilon", log2(eps), -38.45)
check("1 - g below Theta_i", edge / (2 * chi * whole) + 2 * eps, 0.122)

print("Fact N2, angles from 10^-3 to pi/4")
lo, hi = intervals(PHI0, pi / 4)
mid, half = (lo + hi) / 2, (hi - lo) / 2


def trial(k):
    """With u = (4m + 2) phi and v = sin 2 phi, summing cosines gives

        f = 1/2 - 1/(4m) + sin u / (4mv)                       <= 1/2 + 1/(4mv),
        h = mu/2 + (2m + 1) sin u / (8mv)
                 + (cos u cos 2 phi - 1) / (8mv^2)             <= mu/2 + 1/(2v).

    Their slopes in phi are at most 2 mu and 2 nu.
    """
    m = float(-(-(13**k) // 10**k))
    mu, nu = (m + 1) / 2, (m + 1) * (2 * m + 1) / 6
    f = np.minimum(1, 0.5 + 1 / (4 * m * np.sin(2 * lo)))
    h = np.minimum(mu, mu / 2 + 1 / (2 * np.sin(2 * lo)))
    if k <= EXACT:
        u, v = (4 * m + 2) * mid, np.sin(2 * mid)
        f_mid = 0.5 - 1 / (4 * m) + np.sin(u) / (4 * m * v)
        h_mid = mu / 2 + (2 * m + 1) * np.sin(u) / (8 * m * v) + (np.cos(u) * np.cos(2 * mid) - 1) / (8 * m * v**2)
        f = np.minimum(f, f_mid + 2 * mu * half + SLACK)
        h = np.minimum(h, h_mid + 2 * nu * half + SLACK)
    return mu, nu, f, h


a, b = moments(trial, 1, 1.3**TRIALS + 1)
mean = square = -np.inf
# The largest values of lambda and of 1 - lambda on the interval, in either role.
for lam, miss in (np.sin(hi) ** 2, np.cos(lo) ** 2), (np.cos(lo) ** 2, np.sin(hi) ** 2):
    mean = max(mean, np.max(1 + miss * a - 1.4 / np.sqrt(lam)))
    square = max(square, np.max(lam * (1 + miss * (2 * a + b))))
print(f"  {len(lo)} intervals")
check("E c - 1.4 / sqrt(lambda)", mean, 0.586)
check("lambda E c^2", square, 6.99)

print("Fact N2, angles below 10^-3")
lo, hi = intervals(1.3 * PHI0, 1.69 * PHI0)  # the range of x = t_(k_0)


def scaled_trial(k):
    """Bounds on (phi mu, phi^2 nu, f, phi h) for trial k_0 + k, where t = 1.3^k x.

    The mean of cos^2(2ty) over y in [0, 1] is 1/2 + sin(4t) / (8t), of slope at most 1.
    """
    t_lo, t_hi = 1.3**k * lo, 1.3**k * hi
    smooth = 0.5 + 1 / (8 * t_lo)
    if k <= EXACT:
        t = (t_lo + t_hi) / 2
        smooth = np.minimum(smooth, 0.5 + np.sin(4 * t) / (8 * t) + (t_hi - t_lo) / 2 + SLACK)
    mu = t_hi / 2 + PHI0
    return mu, (t_hi + 2 * PHI0) ** 2 / 3, np.minimum(1, smooth + 2 * PHI0), mu


a, b = moments(scaled_trial, 0, 1.3**TRIALS * hi + PHI0)
print(f"  {len(lo)} intervals")
check(
    "phi times the operations before trial k_0",
    (max(k * 1.3**-k for k in range(1, 20)) + 1 / 0.3) * 1.69 * PHI0,
    0.0085,
)
check("phi a", np.max(a), 1.38)
check("phi^2 b", np.max(b), 4.9)

print("Lemma 19 and Theorem H1, at the worst n from 2^13.7 to 2^16")
n = np.arange(ceil(2**13.7), 2**16 + 1, dtype=float)
steps = np.ceil(2.13 * n)
allowance = n / np.sqrt(2 * steps)
theta0, theta1, leak = asin(sqrt(0.06)), asin(sqrt(0.32)), 2**-76.9
check("failure of the tests that copy", 0.0961 + 0.02 * (1 + 1e-20) + 2**-13 * sqrt(0.0961) + 2**-28, 0.1164)
check("log10 of a failed start", 1024 * log(1 - 0.023) / log(10), -10)
check("log2 of the leak at the start", log2(leak / 0.023), -70)
operations = 32 * n + 0.4 * n * (n + 1) / allowance + steps * (0.8 * allowance + 2.2) + 512
check("operations over 1.652 n^1.5 + 37 n", np.max(operations / (1.652 * n**1.5 + 37 * n)), 1)
check("4 * 94.53 * 1.652", 4 * 94.53 * 1.652, 624.7)
check("4 * 94.53 * 37", 4 * 94.53 * 37, 14000)
check("other work over 0.3 n^2.5 l", np.max((7 * n**1.5 + 170 * n) / (0.3 * n**2.5 * 101)), 1)
omega = leak * (steps + 2329.6 * (n + 2) * steps) + 2.0**-70
check("log2 Omega", log2(np.max(omega)), -32.5)
check("V_0", np.max(13.35 * n * steps / (32 * n) ** 2 + 9.1 / 582.4), 0.0434)
check("E Y^2 / n", np.max((9.1 * (n + 2) + (0.8 * n / allowance + 0.8 * allowance + 2.2) ** 2) / n), 13.35)
check("leak into V", np.max(2 * np.sqrt(steps * 2**-32.5) + 2**-32.5), 0.01)
integral = lambda x: np.sin(2 * x) / 2 + sqrt(2) / 4 * np.cos(x) - x / 64
check("0.4867 over the mean of rho", 0.4867 * (theta1 - theta0) / (integral(theta1) - integral(theta0)), 1)
check("1.03 n over the sum of rho", np.max(1.03 * n / (0.4867 * (steps + 1) - 1)), 1)
check(
    "weight that finishes",
    np.max(np.exp(-2 * (0.03 * n) ** 2 / steps) + 2 * 2**-32.5 + 2 * np.sqrt(2 * steps * 2**-32.5)),
    0.015,
)
check("log2 of a missed key", -2 * log2(cosh(57)), -160)
