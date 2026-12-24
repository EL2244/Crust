"""Keys on small groups under counts (proofs/glaze-set-counts.md): the leak of a release, the search for weights, and keys with integer weights.
Variances are in units of rho^2. A release with t honest signers leaks w(t) = (1 - t p(t))^2 / t and spends t counts. r is the share of all counts of the
honest parties that a precision of one allows, and rs the same for the count of one signer set."""
from functools import cache

from _group_keys import *

SPARE = 0.01  # the least share of the budget for the single copies, which define the key
sets_with = lambda t, n: np.array([C(n - t + 1, x) * C(t - 1, t - x) for x in range(1, min(t, n - t + 1) + 1)], float)


class Bare(Key):
    def fit(self):
        return {}


def worst(w, cap, total):
    """The releases at each t that leak most, under a cap for each t and a total of counts."""
    t, out = np.arange(1.0, len(w) + 1), np.zeros(len(w))
    for i in np.argsort(-w / t):
        out[i] = min(cap[i], total / t[i])
        total -= out[i] * t[i]
    return out


@cache
def search(t, n, h, r, rs, top=99, g0=None, turns=1200):
    """The factor, the leak, the largest w, the values t p(t), the variances and the weights, for copies of sets of at most top parties."""
    key, cap, total = Bare(t, n, h, min(h, 3) if g0 is None else g0), sets_with(t, n) / rs, 1 / r
    ts, terms = key.terms(t)
    x, zs = np.array(ts[:len(cap)], float), [z for z in key.omega if z <= top]
    if worst(1 / x, cap, total) @ (1 / x) < 1 - 2 * SPARE:
        return 0.0, float(worst(1 / x, cap, total) @ (1 / x)), 1.0, 0 * x, None, None
    unit = {p: sqrt(count * C(key.m, p[0]) * key.omega[p[0]]) for p, count, _ in terms}
    cols = {z: np.array([np.array(col[:len(x)]) * x / unit[p] for p, _, col in terms if p[0] == z]) for z in zs}
    grams, share, load, factor, best = np.array([c.T @ c for c in cols.values()]), np.ones(len(zs)) / len(zs), np.minimum(cap, total / x / len(x)), 2.0, (np.inf,)
    for u in np.linspace(0.01, 0.99, 99) if top >= key.m else ():  # only the copy of a signer and all absent parties, in part
        tp = (1 - u) * (x == 1)
        leak, cost = worst((1 - tp) ** 2 / x, cap, total) @ ((1 - tp) ** 2 / x), (1 - u) ** 2 * key.omega[key.m] / key.kappa[key.m]
        if leak < 1 - SPARE and cost / (1 - SPARE - leak) < best[0]:
            best = cost / (1 - SPARE - leak), float(leak), float(((1 - tp) ** 2 / x).max()), tp, None, None
    for i in range(turns):
        m = np.tensordot(share, grams, 1)
        whole = m + np.diag(x / np.maximum(load, 1e-12 * load.max())) / factor
        d = np.sqrt(np.diag(whole))
        lam = np.linalg.solve(whole / np.outer(d, d) + 1e-14 * np.eye(len(x)), 1 / d) / d
        q, tp = np.sqrt(np.maximum(np.einsum("i,gij,j->g", lam, grams, lam), 0)), m @ lam
        w, cost = (1 - tp) ** 2 / x, float(share @ q)
        if not cost > 1e-9:
            break
        most = worst(w, cap, total)
        leak = float(most @ w)
        if leak < 1 - SPARE and cost ** 2 / (1 - SPARE - leak) < best[0]:
            alpha = {z: C(key.m, z) * key.omega[z] / ((1 - SPARE - leak) * s * y / cost + SPARE * (z == 1) + 1e-9) for z, s, y in zip(zs, share, q)}
            places = [p for p, *_ in terms if p[0] <= top]
            best = cost ** 2 / (1 - SPARE - leak), leak, float(w.max()), tp, alpha, dict(zip(places, np.concatenate([s * c @ lam for s, c in zip(share, cols.values())]) / [unit[p] for p in places]))
        factor = 0.5 * factor + 0.5 * min(20, lam @ m @ lam / max(1 - SPARE - load @ w, 0.05))
        share = np.maximum(share * q / cost, 1e-9)
        share, load = share / share.sum(), load + 2 / (i + 20) * (most - load)
    return best


class Counted(Bare):
    """A key with copies for sets of at most len(alpha) parties. For T signers p(t) is the sum of a_d C(m - t, d) / D."""

    def __init__(self, t, n, h, alpha, a, many):
        super().__init__(t, n, h, min(h, 3))
        self.alpha, self.a, self.many, self.scale = dict(enumerate(map(Fr, alpha.split()), start=1)), a, many, lcm(*range(1, self.m + 1))
        self.omega, self.kappa = ({z: x[z] for z in self.alpha} for x in (self.omega, self.kappa))

    def terms(self, size):
        m, ts = self.m, range(size - self.t + 1, self.m + 1)
        return list(ts), [((z, j), count, [C(t - 1, j - 1) * C(m - t, z - j) * self.kappa[z] for t in ts]) for z in self.alpha
                          for j in range(1, (z if z <= self.g0 else 1) + 1) if (count := C(size - 1, j - 1) * C(self.n - size, z - j) * self.kappa[z])]

    def share(self, t):
        return sum(Fr(x, self.scale) * C(self.m - t, d) for d, x in enumerate(self.a))

    def weights(self, size):
        if size > self.t:
            assert self.n - size < len(self.alpha)
            return super().weights(size)
        ts, terms = self.terms(size)
        out = {p: Fr(x, 2 ** BITS) for p, x in zip([p for p, *_ in terms if p[1] > 1], self.many, strict=True)}
        left = {t: self.share(t) - sum(out[p] * col[a] for p, _, col in terms if p[1] > 1) for a, t in enumerate(ts)}
        for z in self.alpha:
            out[z, 1] = left[self.m - z + 1] / self.kappa[z]
            for t in ts:
                left[t] -= out[z, 1] * self.kappa[z] * C(self.m - t, z - 1)
        assert not any(left.values())
        return out

    def leak(self):
        """The sum over all sets of w(t), and the values t p(t)."""
        tp = [t * self.share(t) for t in range(1, self.m + 1)]
        return sum(int(c) * (1 - x) ** 2 / t for t, (c, x) in enumerate(zip(sets_with(self.t, self.n), tp), start=1)), tp


def freeze(t, n, h, rs, top):
    """Integer weights near the optimum, and variances of four digits. With the leak over rs they first fill 0.9995 of the budget. Each then rises by 0.3%, so about 0.997 is filled."""
    _, _, _, tp, alpha, w = search(t, n, h, 1e-12, rs, top)
    m, many = n - t + 1, tuple(round(x * 2 ** BITS) for p, x in w.items() if p[1] > 1)
    d, x = lcm(*range(1, m + 1)), np.arange(1, m + 1)
    real = np.linalg.lstsq(np.array([[C(m - a, k) for k in range(top)] for a in x], float), tp / x, rcond=None)[0] * d
    up = lambda v, e: ceil(v / 10.0 ** e) * Fr(10) ** e
    best = None
    for step in np.ndindex(*(5,) * top):
        key = Counted(t, n, h, " ".join(str(float(v)) for v in alpha.values()), tuple(round(v) + s - 2 for v, s in zip(real, step)), many)
        room, ws = 0.9995 - float(key.leak()[0]) / rs, key.weights(t)
        size = {z: sqrt(C(m, z) * key.omega[z] * sum(c * float(ws[p]) ** 2 for p, c, _ in key.terms(t)[1] if p[0] == z)) for z in alpha}
        size = {z: max(x, SPARE * sum(size.values())) for z, x in size.items()}
        if room > 0 and (best is None or sum(size.values()) ** 2 / room < best[0]):
            best = sum(size.values()) ** 2 / room, key.a, {z: C(m, z) * key.omega[z] * sum(size.values()) / (room * size[z]) for z in alpha}
    return " ".join(str(float(up(v * 1.003, floor(log10(v)) - 3))) for v in best[2].values()), best[1], many
