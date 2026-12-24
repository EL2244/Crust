# exact Dephase and Test laws, shared by energy_epoch.py and energy_join.py
import numpy as np, math


def amp(d, n):  # amplitude at bin distance d, centred window (real)
    den = -2 * np.sin(np.pi * (2 * d + 1) / (2 * n)) * np.sin(np.pi * (2 * d - 1) / (2 * n))
    bad = abs(abs(d) - 0.5) < 1e-9
    return np.where(
        bad, math.sqrt(0.5), math.sqrt(2) / n * np.cos(np.pi * d) * math.sin(math.pi / n) / np.where(bad, 1, den)
    )


def mean_cos(x, m):  # mean_{j=1..m} cos(2jx)
    s = np.sin(x)
    b = abs(s) < 1e-13
    return np.where(b, 1, np.sin(m * x) * np.cos((m + 1) * x) / np.where(b, 1, s) / m)


def dephase(lam, nb, eta):
    n = 2 * math.ceil(math.pi * math.sqrt(nb) / eta / 2)
    th = np.arcsin(np.sqrt(lam / nb))
    y = n * th / np.pi
    gm = int(n * math.asin(1 / math.sqrt(nb)) / math.pi)
    g = np.arange(-gm, gm + 1)
    p, m = amp(g[:, None] - y[None, :], n), amp(g[:, None] + y[None, :], n)
    nr = math.ceil(32 * math.sqrt(nb))
    a, b = mean_cos(th[:, None] - th[None, :], nr), mean_cos(th[:, None] + th[None, :], nr)
    S, C = (a - b) / 2, (a + b) / 2
    K = np.zeros_like(S)
    R = np.ones_like(S)
    for _ in range(99):
        K += R * S
        R = R * C
    return nb * np.sin(np.pi * g / n) ** 2, (p + m) / 2, (p - m) / 2, K


def Ft(x, tau):
    r = math.sqrt(tau)
    mu = (math.sqrt(1 + tau) - r) ** 2
    n = math.ceil(5 / -math.log(mu))
    g = np.exp(2j * np.arcsin(np.sqrt(np.clip(x, 0, 1))))
    return tau / (tau + x) * abs(1 - mu**n * g**n) ** 2 / (1 - mu**n) ** 2
