"""The late check with a tilt (ideas/test-hidden/glaze-pooled-keys.md): the chance that a rest is open, for each count t of honest signers."""
from scipy.special import logsumexp

from _group_keys import C
from _pick_keys_tail import *


def apart(row, t):
    """For a rest with t honest signers: the sums of squared weights on inner and on other copies, and the variance of the hidden vector in each part."""
    key = row.key; w = key.weights(row.T); m = key.m
    inner = float(sum(w[z, j] ** 2 * key.kappa[z] * C(t - 1, j - 1) * C(m - t, z - j) for z, j in w))
    hidden = [1 / float(sum(C(m, z) * key.omega[z] * 1024 / (key.steps(z, x) - 4) for z in key.alpha)) for x in row.rho]
    return inner, row.weights - inner, np.array([hidden[0], hidden[1], hidden[1]])


def given(row, t, a, y):
    """log of masses, at the upper ends of the cells of y, of a value over the root of the target when the known part has the root a: Chernoff's bound on its tail."""
    c = row.unit * apart(row, t)[2] / t ** 2; x = 1 - np.geomspace(0.03, 1, 48)      # lambda times the largest c
    head = -sum(n * np.log1p(-x * b / c.max()) for n, b in zip(row.shape, c))
    tail = np.minimum(np.min(head + (x / c.max()) * ((a ** 2)[:, None, None] / (1 - x) - (y ** 2)[None, :, None]), axis=2), 0)
    with np.errstate(divide="ignore"):
        return np.hstack([tail[:, :-1] + np.log(-np.expm1(np.minimum(np.diff(tail, axis=1), 0))), tail[:, -1:]])


def opened(row, mean, t, bits, cells=1500):
    """log2 of a bound on the chance that a rest is open, where a closed rest fails with chance under 2^-bits given the known part; and the constants of the test."""
    inner, other, hidden = apart(row, t); dev, top = row.caps; end = sqrt(top * mean)
    e, p, far = spectrum(row, row.var - hidden / t ** 2); a, y = np.linspace(0, end, 300), np.linspace(0, end, 400)
    at = np.searchsorted(a, np.sqrt(e) + row.eps(1.5, other)); q = np.bincount(np.minimum(at, len(a)), p, len(a) + 1); far, q = far + q[-1], q[:-1]
    mass, up, best = given(row, t, a, y), (np.append(y[1:], 10 * end) + row.eps(4, inner)) ** 2, (1., None, None)
    for lam in LAMS:
        sums, cap = tests(row, mean, lam)
        if row.floor(mean) > lam * mean or 1 - lam >= dev or (cap + 83 - mean) ** 2 + 127 * ((1 - lam) * mean) ** 2 <= 128 * (dev * mean - 9) ** 2:
            continue      # the last test: a value past the cap of (iii) breaks (ii)
        need, out, used = bits * LN2 + log(len(sums) + 1), 128 * np.exp(-120.), []
        for f, low, bar in sums:
            whole = 128 * (bar - low); g = np.minimum(f(up) - low, whole) / whole
            x = min((over(logsumexp(mass + th * g, axis=1), q, far, (th - need) / 128, cells), th) for th in need * np.array([1.05, 1.15, 1.3, 1.6, 2, 3, 5]))
            out += x[0]; used.append(round(x[1]))
        best = min(best, (min(out, 1.), lam, used), key=lambda z: z[0])
    return log2(best[0]), best[1], best[2]


def eta(row, mean, bits=93):
    """The counts of rests, their chances of being open (log2, with 1.02 for the draws), and eta."""
    m, T = row.key.m, row.T; n = {t: m * C(m - 1, t - 1) * C(T - 1, T - t) for t in range(1, m + 1)}
    b = {t: min(opened(row, mean, t, bits + log2(m * n[t]))[0] + log2(1.02), 0) for t in n}
    return n, b, 1 + sum(n[t] * 2 ** b[t] for t in n)
