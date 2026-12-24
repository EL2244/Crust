"""The folded check of all coins of a pool: the field, the layout, and the forms and claims of its steps. Values of K are arrays of five residues."""
import numpy as np

from _lasting_late import LINK, P, words

DEG = 5
obj = lambda x: np.array([int(v) for v in x], object)
base = lambda c: obj([c % P, 0, 0, 0, 0])
UNIT = [obj(np.arange(DEG) == c) for c in range(DEG)]


def kmul(a, b):
    c = np.convolve(a, b)
    return (c[:DEG] + 2 * np.append(c[DEG:], 0)) % P


def lagrange(nodes, r):
    out = []
    for a in nodes:
        top, low = base(1), 1
        for b in nodes:
            if b != a:
                top, low = kmul(top, r - base(b)), low * (a - b) % P
        out.append(top * pow(low, -1, P) % P)
    return out


def weights(seed, count): return obj(words(seed, "weights", DEG * count + 12)).reshape(-1)[12:].reshape(count, DEG), words(seed, "weights", 12)
def point(seed): return next(x for x in obj(words(seed, "point", DEG * 4)).reshape(4, DEG) if any(x[1:]))
def sets_of(size, blocks, link): return [list(range(b * size + a, b * size + min(a + link, size))) for b in range(blocks) for a in range(0, size, link)]


def layout(size, blocks, link, width, cols, units, sources, masks, shared=False, one_mask=False):
    """Places of all values, the number of slots, the products, the first of the last samples and the number of samples that the check reads."""
    coins, where = range(size * blocks), {}
    wide = [(k, u, 0) for n in (4, 3) for k in coins for u in units if len(u) == n]
    two = [(k, u) for k in coins for u in units if len(u) == 2]
    for at, group in enumerate([[x] for x in wide] + [[(*x, 2 * e) for e, x in enumerate(two[i:i + 2])] for i in range(0, len(two), 2)]):
        four, slot = divmod(at, cols)
        for k, u, off in group:
            where.update({("s", k, i): (4 * four + off + e) * cols + slot for e, i in enumerate(u)})
    rest = [x for k in coins for x in [("s", k, i) for i in range(sources)] + [("m", k, i) for i in range(masks)] if x not in where]
    read = max(-(-(len(where) + len(rest)) // cols), max(where.values()) // (4 * cols) * 4 + 4)
    where.update(zip(rest, sorted(set(range(read * cols)) - set(where.values()))))
    where.update({("z", p): p for p in set(range(read * cols)) - set(where.values())})
    bundles = -(-read // width)
    where.update({("b", g, c, i): (read + DEG * g * (not shared) + c) * cols + i for g in range(bundles) for c in range(DEG) for i in range(cols)})
    at, late = (read + DEG * bundles) * cols, [("u", k) for k in coins] + [("mu", g, j) for g in range(len(sets_of(size, blocks, link))) for j in range(LINK)]
    where.update({("w", i, c): at + DEG * i * (not one_mask) + c for i in range(2 * width) for c in range(DEG)})
    n = cols * -(-(at + 2 * width * DEG + len(late)) // cols)
    where.update(zip(late, range(n - len(late), n)))
    inside = lambda g: range(g * width, min(read, g * width + width))
    prods = [(a, a) for a in range(read)] + [(a, b) for g in range(bundles) for b in inside(g) for a in inside(g) if a < b] + [(a, where["b", g, c, 0] // cols) for g in range(bundles) for a in inside(g) for c in range(DEG)]
    return where, n, prods, (n - len(late)) // cols, read


class Fold:
    """forms and values list all opened values of the coins. A form maps None, a slot, ("sq", slot) or ("pr", coin, i, j) to its factor."""

    def __init__(x, place, cols, width, read, forms, values, psi, spare=True, masked=True):
        x.place, x.cols, x.k, x.bundles, x.g, x.lin, x.total, x.spare, x.masked = place, cols, width, -(-read // width), {}, {}, base(0), spare, masked
        x.name = {p: v for v, p in place.items() if v[0] in "smz"}
        for f, t, w in zip(forms, values, psi):
            x.total = (x.total + w * (int(t) - f.get(None, 0))) % P
            for v, c in f.items():
                if v is not None and v[0] in ("sq", "pr"):
                    a = (place[v[1]],) * 2 if v[0] == "sq" else (place["s", v[1], v[2]], place["s", v[1], v[3]])
                    assert a[0] % cols == a[1] % cols and a[0] // cols // width == a[1] // cols // width
                    x.g[a] = (x.g.get(a, 0) + w * c) % P
                elif v is not None:
                    x.lin[v] = (x.lin.get(v, 0) + w * c) % P
        x.inside = lambda g: [s for s in range(g * width, min(read, g * width + width))]

    def points(x, product, slot):
        """Shares of h(i) less its mask, for i below 2k. product(a, b) gives the shares of the product of two samples, and slot(v) the share of a slot. Products with spare samples enter by the sum of their slots."""
        k, m, n = x.k, {}, [base(0) for _ in range(x.k)]
        for (t, u), w in x.g.items():
            for s in x.inside(t // x.cols // k):
                at = s % k, t // x.cols % k
                m[at] = (m.get(at, 0) + w * int(product(*sorted((s, u // x.cols)))[t % x.cols])) % P
        for g in range(x.bundles):
            for s in x.inside(g):
                n[s % k] = (n[s % k] + obj(sum(product(s, x.place["b", g, c, 0] // x.cols)) for c in range(DEG))) % P
        out = []
        for i in range(2 * k):
            e, f = ([int(y[0]) for y in lagrange(nodes, base(i))] for nodes in (range(1, k + 1), range(k + 1)))
            h = sum(e[s] * f[t + 1] % P * w for (s, t), w in m.items()) + x.spare * f[0] * sum(e[s] * n[s] for s in range(k))
            out.append((h - x.masked * obj(slot(("w", i, c)) for c in range(DEG))) % P)
        return np.concatenate(out)

    def forms(x, r):
        """The five coordinates of f(r), for each bundle and slot number."""
        f = lagrange(range(x.k + 1), r)
        spare, out = [kmul(f[0], u) * x.spare for u in UNIT], {(g, i): {} for g in range(x.bundles) for i in range(x.cols)}
        for (g, i), y in out.items():
            y.update({("b", g, c, i): spare[c] for c in range(DEG)})
        for (t, u), w in x.g.items():
            y = out[t // x.cols // x.k, t % x.cols]
            y[x.name[u]] = (y.get(x.name[u], 0) + kmul(f[t // x.cols % x.k + 1], w)) % P
        return [{v: int(w[c]) for v, w in y.items()} for y in out.values() for c in range(DEG)]

    def claims(x, r, opened, values):
        """The claims on the sum and on the point, as pairs of a form and a value. opened holds the masked points, and values the opened f(r)."""
        k, h, v = x.k, opened.reshape(-1, DEG), values.reshape(x.bundles, x.cols, DEG)
        e, big = lagrange(range(1, k + 1), r), lagrange(range(2 * k), r)
        total = [({**{y: int(w[c]) for y, w in x.lin.items()}, **{("w", s, c): int(x.masked) for s in range(1, k + 1)}}, int((x.total[c] - h[1:k + 1, c].sum()) % P)) for c in range(DEG)]
        at = {("w", i, c): kmul(big[i], UNIT[c]) * x.masked for i in range(2 * k) for c in range(DEG)}
        at.update({y: -kmul(e[p // x.cols % k], v[p // x.cols // k, p % x.cols]) % P for p, y in x.name.items()})
        right = -sum(kmul(a, b) for a, b in zip(big, h)) % P
        return total, [({y: int(w[c]) for y, w in at.items()}, int(right[c])) for c in range(DEG)]
