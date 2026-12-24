"""Opened sums on the key on small groups at 17 of 25 (proofs/glaze-menu.md): classes, exact weights and the variance of a rest.

For a set P of d <= 3 parties and integers c_z with sum_z c_z C(m - d, z - d) = 0, the sum U_P adds c_z times each copy n_Z with P inside Z and z = |Z| <= h.
It is cut to one signed byte for each coefficient, and a rest subtracts these bytes under weights that read d, whether P holds the signer, and how many other signers it holds.
A form names the sums: "none", "one" (one for each single party), "two" (one for each single party and pair), "kept" (one for a party, two for a pair, and one for each triple that its members keep and nobody sends),
"three" (one for each set of up to three). Opened(h, tune, form) is a Key, so variance(size), budget(rho) and steps(z, rho) serve as for other classes.
In the join: start(no, fmt, size, h, opened_tune(h, tune, form)) gives a Menu row on this class, since this module adds such names to the table that _glaze_menu.stored reads.
Run this file to search the classes again (about five minutes)."""
import json
from math import isqrt as GK_isqrt
from pathlib import Path

import numpy as np
from scipy.linalg import null_space

import _group_keys as GK
from _group_keys import BITS, C, GRID, Fr, Key

STORE = Path(__file__).resolve().parent / "_glaze_menu_sharing.json"
FORMS = {"none": (), "one": ((1, 1),), "two": ((1, 1), (2, 1)), "kept": ((1, 1), (2, 1), (2, 1), (3, 0)), "three": ((1, 1), (2, 1), (3, 1))}  # degree, and whether it is sent
MIX = {"17": {17: 1}, "mix": {17: 1, 19: 1}}
STEPS, WBITS, T, N, M = 16, 24, 17, 25, 9  # steps of a byte in a deviation of the sum, at the least; bits of the weights on bytes


class Shape:
    """Orbits of copies under the stabiliser of a signer and its set, and the kinds of sums that a rest may subtract."""

    def __init__(s, h, size, form):
        k, o, s.h = N - size, size - 1, h
        kap = lambda z: 1 if z <= h else h // GK.gcd(z, h)
        s.own = [(z, a) for z in range(1, M + 1) for a in range(z) if C(k, a) * C(o, z - 1 - a) and (z <= h or a == z - 1)]
        s.other = [(z, a) for z in range(1, h + 1) for a in range(z + 1) if C(k, a) * C(o, z - a)]
        s.count = np.array([kap(z) * C(k, a) * C(o, z - 1 - a) for z, a in s.own] + [C(k, a) * C(o, z - a) for z, a in s.other], float)
        s.z = np.array([z for z, _ in s.own + s.other])
        s.free = [n for n, (z, a) in enumerate(s.own) if a == z - 1 or z <= 3]
        s.kinds = [(v, mine, d - mine - a, a) for v, (d, sent) in enumerate(FORMS[form]) for mine in ((0, 1) if sent else (1,)) for a in range(d - mine + 1) if C(k, a) * C(o, d - mine - a)]
        s.sets = np.array([C(o, b) * C(k, a) for _, _, b, a in s.kinds], float)
        s.hits = np.array([[C(z - 1 - y, b) * C(y, a) * (z <= h) for z, y in s.own] + [(1 - mine) * C(z - y, b) * C(y, a) for z, y in s.other] for _, mine, b, a in s.kinds], float).reshape(len(s.kinds), len(s.z))
        ts = range(size - T + 1, M + 1)
        rule = np.array([[kap(s.own[n][0]) * C(M - t, s.own[n][1]) * C(t - 1, s.own[n][0] - 1 - s.own[n][1]) for n in s.free] for t in ts], float)
        s.start = np.linalg.lstsq(rule, 1 / np.array(ts, float), rcond=None)[0]
        s.slack = null_space(rule / np.linalg.norm(rule, axis=1)[:, None], 1e-12)


spread = lambda h, d, c, alpha: sum(x * x * C(N - d, z - d) * float(alpha[z]) for z, x in zip(range(d, h + 1), c))
along = lambda s, d, c: np.array([c[z - d] if d <= z <= s.h else 0 for z in s.z], float)


def least(s, form, cs, alpha):
    """Weights on own copies and on sums, the variance of the rest, and its part for each size of copy."""
    root = np.sqrt(s.count * np.array([float(alpha[z]) for z in s.z]))
    lift = np.zeros((len(s.z), len(s.free)))
    lift[s.free, range(len(s.free))] = 1
    sums = np.array([-s.hits[n] * along(s, FORMS[form][v][0], cs[v]) for n, (v, *_) in enumerate(s.kinds)]).reshape(len(s.kinds), len(s.z)).T
    cut = np.sqrt(s.sets * np.array([spread(s.h, FORMS[form][v][0], cs[v], alpha) for v, *_ in s.kinds]) / 12) / STEPS
    a = np.vstack([np.hstack([lift @ s.slack, sums]) * root[:, None], np.hstack([np.zeros((len(cut), s.slack.shape[1])), np.diag(cut)])])
    b = np.concatenate([lift @ s.start * root, 0 * cut])
    scale = np.linalg.norm(a, axis=0)
    x = np.linalg.lstsq(a / scale, -b, rcond=1e-12)[0] / scale
    r = a @ x + b
    return s.start + s.slack @ x[:s.slack.shape[1]], x[s.slack.shape[1]:], r @ r, {z: (r[:len(s.z)][s.z == z] ** 2).sum() for z in alpha}


def refit(shapes, form, weights, pull, alpha, h):
    """The numbers c for fixed weights on the sums, by least squares over all sizes of the tuning."""
    base = [null_space(np.ones((1, h + 1 - d))) / np.array([C(M - d, z - d) for z in range(d, h + 1)])[:, None] for d, _ in FORMS[form]]
    at = np.cumsum([0] + [x.shape[1] for x in base])
    rows, rhs, more = [], [], sum(s.slack.shape[1] for s in shapes)
    place = at[-1]
    for s, w, p in zip(shapes, weights, pull):
        root = np.sqrt(p * s.count * np.array([float(alpha[z]) for z in s.z]))
        a = np.zeros((len(s.z), at[-1] + more))
        for n, (v, *_) in enumerate(s.kinds):
            for j in range(base[v].shape[1]):
                a[:, at[v] + j] -= w[n] * s.hits[n] * along(s, FORMS[form][v][0], base[v][:, j])
        lift = np.zeros((len(s.z), len(s.free)))
        lift[s.free, range(len(s.free))] = 1
        a[:, place:place + s.slack.shape[1]] = lift @ s.slack
        place += s.slack.shape[1]
        rows.append(a * root[:, None]), rhs.append(lift @ s.start * root)
        for v, (d, _) in enumerate(FORMS[form]):
            mass = p * sum(s.sets[n] * w[n] ** 2 for n, k in enumerate(s.kinds) if k[0] == v) / 12 / STEPS ** 2
            a = np.zeros((h + 1 - d, at[-1] + more))
            a[:, at[v]:at[v + 1]] = base[v] * np.sqrt([mass * C(N - d, z - d) * float(alpha[z]) for z in range(d, h + 1)])[:, None]
            rows.append(a), rhs.append(np.zeros(h + 1 - d))
    a, b = np.vstack(rows), np.concatenate(rhs)
    scale = np.linalg.norm(a, axis=0) + 1e-300
    x = np.linalg.lstsq(a / scale, -b, rcond=1e-12)[0] / scale
    return [(lambda c: c / abs(c[0]))(base[v] @ x[at[v]:at[v + 1]]) for v in range(len(base))]


def search_one(h, tune, form, seed, turns=400):
    rng, shapes = np.random.default_rng(seed), [Shape(h, t, form) for t in MIX[tune]]
    omega = {z: 1 if z <= h else z // GK.gcd(z, h) for z in range(1, M + 1)}
    share, cs = {z: 1 / M for z in omega}, []
    for d, _ in FORMS[form]:
        u = rng.random(h - d) + 0.2
        cs.append(np.array([-1.0, *(u / u.sum() / [C(M - d, z - d) for z in range(d + 1, h + 1)])]))
    for _ in range(turns):
        alpha = {z: C(M, z) * omega[z] / share[z] for z in share}
        got = [least(s, form, cs, alpha) for s in shapes]
        pull = [lam * t ** 1.5 / x[2] ** 0.5 for (t, lam), x in zip(MIX[tune].items(), got)]
        part = {z: (share[z] * sum(p * x[3][z] for p, x in zip(pull, got))) ** 0.5 for z in share}
        share = {z: max(part[z] / sum(part.values()), 1e-9) for z in share}
        if cs:
            cs = refit(shapes, form, [x[1] for x in got], pull, alpha, h)
    return sum(t ** 1.5 * x[2] ** 0.5 for t, x in zip(MIX[tune], got)), alpha, cs


def search(classes):
    out = json.loads(STORE.read_text()) if STORE.exists() else {}
    up = lambda x, e: GK.ceil(x / 10.0 ** e) * Fr(10) ** e
    for h, tune, form in classes:
        _, alpha, cs = min((search_one(h, tune, form, seed) for seed in range(4)), key=lambda x: x[0])
        alpha = {z: up(a / 0.9994, GK.floor(GK.log10(a / 0.9994)) - 3) for z, a in alpha.items()}
        whole = []
        for (d, _), c in zip(FORMS[form], cs):
            x = [round(y * 2 ** 16) for y in c[1:]]
            whole.append([-sum(y * C(M - d, z - d) for z, y in zip(range(d + 1, h + 1), x))] + x)
        row = dict(alpha=" ".join("%g" % a for a in alpha.values()), c=whole)
        for size in range(T, N + 1):
            s = Shape(h, size, form)
            g, w, *_ = least(s, form, whole, alpha)
            many = {(s.own[n][0], s.own[n][0] - s.own[n][1]): round(x * 2 ** BITS) for n, x in zip(s.free, g)}
            unit = [spread(h, FORMS[form][v][0], whole[v], alpha) ** 0.5 / STEPS for v, *_ in s.kinds]
            row[str(size)] = [[many[p] for p in sorted(many) if p[1] > 1], [round(x * u * 2 ** WBITS) for x, u in zip(w, unit)]]
        out["%d|%s|%s" % (h, tune, form)] = row
        STORE.write_text(json.dumps(out).replace("},", "},\n"))
        print(h, tune, form, " ".join("%.4f" % Opened(h, tune, form).variance(t) for t in range(T, N + 1)), flush=True)


class Opened(Key):
    """A class with sums. A byte of the sum v in part b stands for step(v, rho_b) units of c times the grid, and on(size) gives the weight of each kind in units of rho / 2^24."""

    def __init__(s, h, tune, form):
        s.data, s.form = json.loads(STORE.read_text())["%d|%s|%s" % (h, tune, form)], form
        s.c, s.sums = s.data["c"], FORMS[form]
        super().__init__(T, N, h, 3)

    def fit(s): return dict(enumerate(map(Fr, s.data["alpha"].split()), start=1))

    def least(s, size, alpha):
        terms, whole = s.terms(size)[1], iter(s.data[str(size)][0])
        return terms, [next(whole) / 2 ** BITS if p[1] > 1 else 0 for p, *_ in terms], None

    def on(s, size): return dict(zip(Shape(s.h, size, s.form).kinds, s.data[str(size)][1], strict=True))
    def dev(s, v): return spread(s.h, s.sums[v][0], s.c[v], s.alpha) ** 0.5
    def step(s, v, rho): return GK_isqrt(sum(x * x * C(N - s.sums[v][0], z - s.sums[v][0]) * s.steps(z, rho) for z, x in zip(range(s.sums[v][0], s.h + 1), s.c[v]))) // STEPS
    def unit(s): return 2 ** BITS * 2520 * GK.lcm(*s.kappa.values())

    def whole(s, size, rho):
        """The integer weights on bytes for one part, in the unit of the sum: 32 D kappa-bar rho x, rounded to the nearest integer, ties upward."""
        return {k: GK.floor(2 ** GRID * s.unit() // 2 ** BITS * Fr(str(rho)) * x + Fr(1, 2)) for k, x in s.on(size).items()}

    def exact(s, size, rho):
        """The variance of a rest over rho^2 on the integers of one part, with a byte read as its sum over the step and a uniform rounding."""
        shape, g, w, u = Shape(s.h, size, s.form), s.weights(size), s.whole(size, rho), s.unit()
        total = [g.get((z, z - a), 0) * u for z, a in shape.own] + [Fr(0)] * len(shape.other)
        for n, k in enumerate(shape.kinds):
            d, c, q = s.sums[k[0]][0], s.c[k[0]], Fr(w[k], s.step(k[0], rho))
            total = [t - q * int(hit) * (c[z - d] if d <= z <= s.h else 0) for t, hit, z in zip(total, shape.hits[n], shape.z)]
        more = sum(int(n) * w[k] ** 2 for n, k in zip(shape.sets, shape.kinds))
        return (sum(int(n) * s.steps(int(z), rho) * t * t for n, z, t in zip(shape.count, shape.z, total)) + Fr(more, 12)) / (u * 2 ** GRID * Fr(str(rho))) ** 2

    def moved(s, size, rho):
        """The most by which a list moves an entry of D times a rest if each byte moves by one, on the sums without the signer. Bytes from -128 to 127 against true ones in [-127, 127] move it 255 times as far at most."""
        shape, w = Shape(s.h, size, s.form), s.whole(size, rho)
        return sum(int(n) * abs(w[k]) for n, k in zip(shape.sets, shape.kinds) if not k[1]) * Fr(2520, s.unit() * 2 ** GRID)
    def null(s): return all(sum(x * C(M - d, z - d) for z, x in zip(range(d, s.h + 1), c)) == 0 for (d, _), c in zip(s.sums, s.c))

    def variance(s, size, weights=None, cut=True):
        shape, g = Shape(s.h, size, s.form), weights or s.weights(size)
        w = np.array([x / 2 ** WBITS for x in s.data[str(size)][1]])
        total = np.array([float(g.get((z, z - a), 0)) for z, a in shape.own] + [0.0] * len(shape.other))
        for n, (v, *_) in enumerate(shape.kinds):
            total -= w[n] * STEPS / s.dev(v) * shape.hits[n] * along(shape, s.sums[v][0], s.c[v])
        return float(shape.count * np.array([float(s.alpha[z]) for z in shape.z]) @ total ** 2 + cut * shape.sets @ w ** 2 / 12)

    def vectors(s):
        """Sums that a party sends in the mean, that it is sent, and that it keeps."""
        return sum(C(N, d) / N for d, x in s.sums if x), sum(C(N - 1, d) for d, x in s.sums if x), sum(C(N, d) if x else C(N - 1, d - 1) for d, x in s.sums)


opened_tune = lambda h, tune, form: "%s+%s" % (tune, form)
try:
    import _glaze_menu as menu
    _stored = menu.stored
    menu.stored = __import__("functools").cache(lambda h, tune: Opened(h, *tune.split("+")) if "+" in tune else _stored(h, tune))
except ImportError:
    pass

if __name__ == "__main__":
    import sys
    search([tuple(int(y) if y.isdigit() and i == 0 else y for i, y in enumerate(x.split(":"))) for x in sys.argv[1:]] or [(h, t, f) for h in (9, 7, 6) for t in MIX for f in ("one", "two", "kept", "three")])
