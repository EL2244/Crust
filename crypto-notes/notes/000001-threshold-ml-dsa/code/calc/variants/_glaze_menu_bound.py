"""Models behind glaze_menu_bound.py: the floor of proofs/lower-bounds/whole-root.md at a row's widths and count, the level under masked sums on normal scores,
and the longest and the rare long shifts over admissible challenges. No lever here pays, so nothing is applied to a row; masked(r, rho2, order, budget) gives a level to compare."""
import ast

from _glaze_menu import *
from scipy.optimize import brentq
from scipy.special import log_ndtr

_keep = {"tail", "both", "spread", "kept", "gap", "rests", "level", "cut", "row", "shift"}
_tree = ast.parse(open(os.path.join(HERE, "call_price_rests.py")).read())
_named = lambda x: {y.id for t in x.targets for y in ast.walk(t) if isinstance(y, ast.Name)}
_tree.body = [x for x in _tree.body if isinstance(x, (ast.Import, ast.ImportFrom)) or isinstance(x, ast.FunctionDef) and x.name in _keep
              or isinstance(x, ast.Assign) and _named(x) <= {"tau", "n", "T", "N", "m", "_x", "_w", "GX", "GW", "tail"}]
root = dict(CONTROLS=False, EPS=2.0 ** -64)
exec(compile(_tree, "call_price_rests.py", "exec"), root)
CUTS = np.arange(4.6, 8.6, 0.05)


def shift_of(r, more=1.0):
    """b_0 and the largest weight of a polynomial, at the deviations of the row (the second ones times more) and the widths of its key."""
    a = 256 * r.fmt.tau * np.array([(r.rho[0] / 1e3 / r.dev1) ** 2] * r.fmt.l + [(r.rho[1] / 1e3 / r.dev2 / more) ** 2] * (r.fmt.k - 1) + [(r.rho[1] / 1e3 / r.dev0) ** 2])
    return sqrt(a.sum()), a.max() / a.sum()


def fixed(count, each):
    """The least N with N >= count(eps) for the error eps = each * N per pass."""
    return exp(brentq(lambda y: y - log(count(each * exp(y))), 0.1, 8, xtol=1e-3))


def floor(factor, b0, w, each, kind="latent", equal=True, top=None):
    return fixed(lambda e: root["rests"](factor, b0, w, kind, equal, top, e, CUTS), each)


def some_set(factor, b0, w, each):
    """The least count over all mean lengths from factor to 2^24, on unequal rests, as in Corollary 3."""
    g = sorted({factor * x for x in (1, 1.01, 1.03, 1.1, 1.3, 2, 4)} | {min(factor * 4 * 16.0 ** i, 2.0 ** 24) for i in range(1, 7)})
    n = floor(factor, b0, w, each, equal=False, top=g[1])
    rest = min(root["rests"](lo, b0, w, top=hi, eps=each * n, cuts=CUTS if lo < 1.5 * factor else np.arange(1, 7, .5)) for lo, hi in zip(g[1:-1], g[2:]))
    return min(n, rest)


def cut(b, each):
    def at(e):
        root["EPS"] = e
        x = root["cut"](b)
        root["EPS"] = 2.0 ** -64
        return x
    return fixed(at, each)


# ---- masked sums, on normal scores
XS, US = np.linspace(-3, 13, 321), np.linspace(-6, 15, 1681)
WU = np.exp(-US * US / 2) / np.exp(-US * US / 2).sum()


@functools.cache
def charge(rho2, order):
    """For each gap x, in deviations of the honest total: the clipped share, or less, the moment of this order of a release over the order."""
    bar = np.exp(log_ndtr(-XS))
    if order is None:
        return bar
    d = np.exp(log_ndtr(-(XS[:, None] - sqrt(rho2) * US) / sqrt(1 - rho2)))
    mean = d @ WU
    y = (mean[:, None] - d) / (1 - mean[:, None])
    z = order * np.log1p(np.maximum(y, -1 + 1e-15))
    term = np.where(np.abs(order * y) < 1e-4, order * (order - 1) / 2 * y * y, np.expm1(np.minimum(z, 600)) - order * y)
    return np.minimum(bar, (1 - bar) * (term @ WU) / order)


def cost(r, level, h, rho2, order, edge):
    """The count at h honest signers times the mean charge of an attempt."""
    b, vc = r.big_b, (r.signers - h) * r.big_b ** 2
    vh = XS * b * sqrt(h) + h * b * b / 2
    over = np.exp(log_ndtr((vh - vc / 2 + (r.signers - h) * edge - level) / sqrt(vc))) if vc else 1.0 * (vh >= level)
    return r.units / h * float(np.trapezoid(np.exp(-vh) * charge(rho2, order) * over, vh))


def masked(r, rho2, order, budget, edge=None):
    """The least level at which each h keeps the budget. rho2 maps h to the share of the honest total that the summed response shows."""
    return brentq(lambda x: log(max(cost(r, x, h, round(rho2(h), 4), order, row_margin(r) if edge is None else edge) for h in r.honest) / budget + 1e-300), 0.05, 9)


# ---- challenges
ROOTS = np.exp(1j * np.pi * np.outer(np.arange(256), 4 * np.arange(128) + 1) / 256)


def spectrum(r, rng, count=1):
    return sum(rng.gamma(a, w, (count, 128)) for a, w in gamma_weights(r))


def longest(g, tau, bound, rng, starts=6, squares=False):
    """A search for the admissible challenge with the longest shift on the spectrum g, of mean 1. It gives the mean of g |c|^2 / tau, or |c|^2 at the roots."""
    best, found = 0, None
    for _ in range(starts):
        at, sign = rng.choice(256, tau, replace=False), rng.choice([-1.0, 1.0], tau)
        for weight in (0.02, 0.1, 0.5, 3.0):
            value = lambda f: (p := np.abs(f) ** 2) @ g / 128 - weight * np.maximum(((p - tau) ** 2).mean(-1) - bound ** 2, 0)
            for _ in range(400):
                f, free = sign @ ROOTS[at], np.setdiff1d(np.arange(256), at)
                i = rng.choice(tau, 12, replace=False)
                base = f - sign[i, None] * ROOTS[at[i]]
                spots = np.concatenate([ROOTS[free], -ROOTS[free]])
                v = value(base[:, None, :] + spots[None])
                flip = value(base - sign[i, None] * ROOTS[at[i]])
                a, b = np.unravel_index(v.argmax(), v.shape)
                if max(v[a, b], flip.max()) <= value(f) + 1e-9:
                    if rng.random() < 0.34:
                        break
                elif flip.max() > v[a, b]:
                    sign[i[flip.argmax()]] *= -1
                else:
                    at[i[a]], sign[i[a]] = free[b % len(free)], 1.0 if b < len(free) else -1.0
        p = np.abs(sign @ ROOTS[at]) ** 2
        if ((p - tau) ** 2).mean() <= bound ** 2 and p @ g / 128 / tau > best:
            best, found = p @ g / 128 / tau, p
    return found if squares else best


def rare(g, tau, bound, rng, bits, chains=96, steps=1500):
    """The value of the mean of g |c|^2 / tau that a uniform admissible challenge passes with chance 2^-bits, by tempered walks and a saddle point."""
    at = np.array([rng.choice(256, tau, replace=False) for _ in range(chains)])
    sign, rows = rng.choice([-1.0, 1.0], at.shape), np.arange(chains)
    f = np.einsum("ct,ctz->cz", sign, ROOTS[at])
    score = lambda f: ((p := np.abs(f) ** 2) @ g / 128 / tau, np.maximum(((p - tau) ** 2).mean(1) - bound ** 2, 0))
    (x, over), ss, means, devs = score(f), np.concatenate([[0.0], np.arange(0, 481, 40.0)]), [], []
    for s in ss:
        seen = []
        for step in range(steps):
            i, j, e = rng.integers(0, tau, chains), rng.integers(0, 256, chains), rng.choice([-1.0, 1.0], chains)
            ok = ~(at == j[:, None]).any(1) | (at[rows, i] == j)
            new = f - sign[rows, i, None] * ROOTS[at[rows, i]] + e[:, None] * ROOTS[j]
            y, o = score(new)
            take = ok & (o <= over) & (np.log(rng.random(chains)) < s * (y - x))
            f[take], x[take], over[take] = new[take], y[take], o[take]
            at[rows[take], i[take]], sign[rows[take], i[take]] = j[take], e[take]
            if step > steps // 3 and step % 10 == 0:
                seen.append(x.copy())
        means.append(np.mean(seen))
        devs.append(np.std(seen))
    ss, means, devs = ss[1:], np.array(means[1:]), np.array(devs[1:])
    logz = np.concatenate([[0], np.cumsum(np.diff(ss) * (means[1:] + means[:-1]) / 2)])
    tail = (logz - ss * means)[1:] - np.log(np.maximum(ss * devs, 1e-9)[1:] * sqrt(2 * math.pi))
    return [float(np.interp(b * LN2, -tail, means[1:])) if b * LN2 <= -tail[-1] else math.nan for b in bits], devs[0]


def normal_form(g, tau, rng, bits, draws=300):
    """The same level, support by support: the median over supports of the Chernoff bound on det(1 - 2 s A)^(-1/2)."""
    first, out = (ROOTS @ g).real / 128, []
    for _ in range(draws):
        at = np.sort(rng.choice(256, tau, replace=False))
        a = first[np.abs(at[:, None] - at[None])] * (1 - np.eye(tau))
        lam = np.linalg.eigvalsh(a)
        s = np.linspace(0.01, 0.999, 200) / (2 * lam[-1])
        k = -np.log1p(-2 * np.outer(s, lam)).sum(1) / 2
        out.append([1 + ((k + b * LN2) / s).min() / tau for b in bits] + [1 + lam[-1]])
    return np.median(out, 0)


def by_draws(r, rng, bits, draws=2000):
    """The level, over the mean shift, that the mean of the Chernoff bound over normal rests and admissible challenges passes with chance 2^-bits, on plain draws. They serve small values of bits only."""
    parts, mean, seen = gamma_weights(r), mean_gamma(r), []
    while len(seen) < draws:
        p = np.abs(rng.choice([-1.0, 1.0], r.fmt.tau) @ ROOTS[rng.choice(256, r.fmt.tau, replace=False)]) ** 2
        if ((p - r.fmt.tau) ** 2).mean() <= r.fmt.spread ** 2:
            seen.append(p / (128 * r.fmt.tau * mean))
    p = np.array(seen)
    s = np.linspace(0.02, 0.999, 300)[None] / (p.max(1, keepdims=True) * max(w for _, w in parts))
    k = np.array([sum(-a * np.log1p(-np.outer(u, v) * w).sum(1) for a, w in parts) for u, v in zip(s, p)])
    return brentq(lambda x: logsumexp((k - s * x).min(1)) - log(draws) + bits * LN2, 1, 9)


def exponent(r, p, x, u, turns):
    """For each line p of |c|^2 at the roots, the Chernoff exponent of a shift of x times the mean on normal rests, by Newton's steps from u, and the last u."""
    a, w = np.array(gamma_weights(r)).T
    q = p[:, None] * w[:, None] / (128 * r.fmt.tau * mean_gamma(r))
    top = q.max((1, 2))
    q = q / top[:, None, None]
    for _ in range(turns):
        v = q / (1 - u[:, None, None] * q)
        u = np.clip(u - (v.sum(2) @ a - x / top) / ((v * v).sum(2) @ a), u / 2, 1 - (1 - u) / 3)
    return -np.log1p(-u[:, None, None] * q).sum(2) @ a - u * x / top, u


def over_keys(r, rng, bits, near, stages=16, steps=1500, chains=64):
    """The same level by walks on admissible challenges, tempered in stages toward those that carry the mean at the level near. It also gives the mean peak of |c|^2 on these."""
    tau, at, sign, rows = r.fmt.tau, [], [], np.arange(chains)
    fits = lambda p: ((p - tau) ** 2).mean(-1) <= r.fmt.spread ** 2
    while len(at) < chains:
        i, e = rng.choice(256, tau, replace=False), rng.choice([-1.0, 1.0], tau)
        if fits(np.abs(e @ ROOTS[i]) ** 2):
            at, sign = at + [i], sign + [e]
    at, sign = np.array(at), np.array(sign)
    f = np.einsum("ct,ctz->cz", sign, ROOTS[at])
    (g, u), logz = exponent(r, np.abs(f) ** 2, near, np.full(chains, 0.9), 14), 0
    for heat in np.linspace(0, 1, stages):
        seen, last = [], []
        for step in range(steps):
            i, j, e = rng.integers(0, tau, chains), rng.integers(0, 256, chains), rng.choice([-1.0, 1.0], chains)
            new = f - sign[rows, i, None] * ROOTS[at[rows, i]] + e[:, None] * ROOTS[j]
            k = np.flatnonzero((~(at == j[:, None]).any(1) | (at[rows, i] == j)) & fits(np.abs(new) ** 2))
            y, v = exponent(r, np.abs(new[k]) ** 2, near, u[k], 5)
            take = np.log(rng.random(len(k))) < heat * (y - g[k])
            k = k[take]
            f[k], g[k], u[k], at[k, i[k]], sign[k, i[k]] = new[k], y[take], v[take], j[k], e[k]
            if step > steps // 3 and step % 10 == 0:
                seen, last = seen + [g.copy()], last + [np.abs(f) ** 2]
        logz += (heat < 1) * (logsumexp(np.array(seen) / (stages - 1)) - log(np.size(seen)))
    p = np.concatenate(last)[::7]
    value = lambda x: exponent(r, p, x, np.full(len(p), 0.9), 14)[0]
    return brentq(lambda x: logz + logsumexp(value(x) - value(near)) - log(len(p)) + bits * LN2, near - 0.2, near + 0.2), p.max(1).mean()
