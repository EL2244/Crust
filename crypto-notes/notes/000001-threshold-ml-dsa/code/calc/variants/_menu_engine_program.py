"""The wired coin (section 6 of proofs/glaze-menu.md): the chain as a polynomial in one weighted sum of its bits, the comb on few masks, and the lane by forms.
A form is a dict: () holds the constant, (x,) the factor of slot x and (x, y) that of a product of two slots."""
import functools
import hashlib
import itertools
import json
import os

from _lasting_late import P, residue, root

SUMS = {int(n): v for n, v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "_menu_engine_sums.json"))).items()}
# name: inverse, the ranges of exponents and rounds of the further wires, the wires that multiply a dependent one, rounds, least exponent, values reached
PLANS = {
    "3a": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-8, 8, 2), (-8, 8, 2)], [6], 3, -18, 37),
    "3b": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-4, 3, 1), (-8, 8, 2), (-8, 8, 2)], [6], 3, -20, 41),
    "3c": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-7, 7, 2), (-7, 7, 2), (-6, 7, 2), (-13, 12, 3)], [8], 3, -24, 49),
    "3d": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-7, 7, 2)], [5], 3, -14, 29),
    "3e": (0, [(0, 2, 0), (0, 3, 1), (0, 6, 2)], [3], 3, 0, 16),
    "4a": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-8, 8, 2), (-15, 15, 3), (-15, 15, 3)], [7], 4, -26, 53),
    "4b": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-8, 8, 2), (-5, 8, 2), (-15, 15, 3), (-15, 15, 3)], [7], 4, -29, 60),
    "4c": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-8, 8, 2), (-8, 8, 2), (-8, 8, 2), (-16, 16, 3), (-16, 16, 3)], [8], 4, -36, 73),
    "4d": (1, [(2, 2, 0), (-1, 4, 1), (-2, 4, 1), (-4, 6, 2), (-4, 8, 2), (-8, 16, 3), (-8, 12, 3), (-16, 32, 4)], [8, 9], 4, -26, 79),
    "4e": (1, [(2, 2, 0), (-2, -2, 0), (-4, 4, 1), (-3, 4, 1), (-6, 8, 2), (-12, 16, 3), (-6, 16, 3), (-12, 10, 3), (-20, 29, 4)], [7, 10], 4, -36, 82),
    "4f": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 16, 3), (0, 14, 3)], [4], 4, 0, 31),
    "4g": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 9, 3), (0, 11, 3), (0, 22, 4)], [6], 4, 0, 41),
    "4h": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 12, 3)], [3], 4, 0, 23),
    "5a": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 9, 3), (0, 16, 3), (0, 26, 4), (0, 31, 4)], [6], 5, 0, 55),
    "5b": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 16, 3), (0, 13, 3), (0, 32, 4), (0, 32, 4), (0, 25, 4)], [6], 5, 0, 67),
    "5c": (0, [(0, 2, 0), (0, 4, 1), (0, 6, 2), (0, 12, 3), (0, 9, 3), (0, 24, 4), (0, 18, 4), (0, 48, 5)], [6, 8], 5, 0, 77),
    "5d": (0, [(0, 2, 0), (0, 4, 1), (0, 8, 2), (0, 4, 2), (0, 11, 3), (0, 16, 3), (0, 26, 4), (0, 32, 4), (0, 52, 5)], [6, 9], 5, 0, 89),
}
COMBS = {16: (4, 1, 0, []), 32: (5, 1, 0, [5]), 64: (6, 2, 0, [6]), 128: (7, 3, 1, [10, 7])}  # bits, masks of round 1, fixed masks of round 2, factors of dependent masks
factor = lambda *a: 1 + hashlib.sha256(repr(a).encode()).digest()[0]
both = lambda n: list(itertools.combinations_with_replacement(range(n), 2))


def solver(rows, p=P):
    """rows are vectors. It gives a function that writes a vector as a combination of the rows, or None."""
    piv = {}
    for i, v in enumerate(rows):
        v, c = list(v), {i: 1}
        for j in range(len(v)):
            if v[j] % p:
                if j not in piv:
                    u = pow(v[j], -1, p)
                    piv[j] = [x * u % p for x in v], {k: x * u % p for k, x in c.items()}
                    break
                t, (w, d) = v[j], piv[j]
                v = [(x - t * y) % p for x, y in zip(v, w)]
                for k, x in d.items():
                    c[k] = (c.get(k, 0) - t * x) % p

    def solve(v):
        v, c = list(v), {}
        for j in range(len(v)):
            if v[j] % p:
                if j not in piv:
                    return None
                t, (w, d) = v[j], piv[j]
                v = [(x - t * y) % p for x, y in zip(v, w)]
                for k, x in d.items():
                    c[k] = (c.get(k, 0) + t * x) % p
        return c
    return solve


def terms(wires, early, factors):
    """The terms of the last form: 1, wires, products of two wires, and each factor times the same terms on the early wires."""
    span = lambda n: [()] + [(i,) for i in range(n)] + both(n)
    return [(None, t) for t in span(wires)] + [(f, t) for f in range(len(factors)) for t in span(early)]


@functools.cache
def plan(name, p=P):
    """The definitions of the wires, and for each exponent its combination of terms."""
    inverse, spec, factors, rounds, low, reach = PLANS[name]
    mul = lambda a, b: functools.reduce(lambda o, t: o.update({t[0]: (o.get(t[0], 0) + t[1]) % p}) or o, ((i + j, x * y) for i, x in a.items() for j, y in b.items()), {})
    poly, at, defs = [{1: 1}] + [{-1: 1}] * inverse, [-1] * (1 + inverse), []
    for lo, hi, rd in spec:
        use = [(a, b) for a, b in both(len(poly)) if at[a] < rd and at[b] < rd and lo <= min(poly[a]) + min(poly[b]) and max(poly[a]) + max(poly[b]) <= hi and (a, b) != (0, inverse or -1)]
        d, q = {t: 1 if rd == 0 else factor(name, len(poly), t) for t in use}, {}
        for (a, b), c in d.items():
            for e, x in mul(poly[a], poly[b]).items():
                q[e] = (q.get(e, 0) + c * x) % p
        poly.append(q), at.append(rd), defs.append(d)
    early = sum(r < rounds for r in at)
    ts = terms(len(poly), early, factors)
    value = lambda f, t: functools.reduce(mul, [poly[i] for i in t] + ([poly[factors[f]]] if f is not None else []), {0: 1})
    rows = [value(*t) for t in ts]
    span = range(min(min(r) for r in rows), max(max(r) for r in rows) + 1)
    solve = solver([[r.get(e, 0) for e in span] for r in rows], p)
    return dict(defs=defs, at=at, terms=ts, early=early, by=[solve([int(e == x) for e in span]) for x in range(low, low + reach + 1)])


@functools.cache
def comb_plan(points, p=P):
    bits, first, second, factors = COMBS[points]
    pts = range(points)
    val, defs = [[j >> i & 1 for j in pts] for i in range(bits)], []
    for n, top in [(i, bits) for i in range(first)] + [(first + i, bits + first) for i in range(second)]:
        d = {t: factor(points, n, t) for t in both(top) if t[0] != t[1] or t[0] >= bits}
        defs.append(d)
        val.append([sum(c * val[a][j] * val[b][j] for (a, b), c in d.items()) % p for j in pts])
    ts = terms(len(val), bits + first, factors)
    row = lambda f, t: [functools.reduce(lambda x, i: x * val[i][j] % p, list(t) + ([factors[f]] if f is not None else []), 1) for j in pts]
    return dict(defs=defs, terms=ts, solve=solver([row(*t) for t in ts], p))


def shape(name, points):
    """Masks, rounds, values that open in the round of Multiply beside the squares of sources, samples of a band and its crosses."""
    inverse, spec, factors, rounds, _, _ = PLANS[name]
    bits, first, second, more = COMBS[points]
    w, v = 1 + inverse + len(spec), bits + first + second
    pairs = {t for n in (w, v) for t in itertools.combinations(range(n), 2)} | {(f, w + i) for i, f in enumerate(factors)} | {(f, v + i) for i, f in enumerate(more)}
    return w + len(factors) + first + second + len(more), rounds, inverse + sum(r == 0 for *_, r in spec), max(w + len(factors), v + len(more)), len(pairs)


def add(*parts, p=P):
    out = {}
    for c, f in parts:
        for k, x in f.items():
            out[k] = (out.get(k, 0) + c * x) % p
    return out


def times(f, g, p=P): return add(*[(x * y, {tuple(sorted(a + b)): 1}) for a, x in f.items() for b, y in g.items()], p=p)


def through(xs, ys, p=P):
    """The coefficients of the polynomial through these points."""
    whole = [1]
    for x in xs:
        whole = [(a - x * b) % p for a, b in zip([0] + whole, whole + [0])]
    out = [0] * len(xs)
    for x, y in zip(xs, ys):
        q, c = [], 0
        for a in whole[:0:-1]:
            c = (a + x * c) % p
            q.append(c)
        w = y * pow(functools.reduce(lambda s, a: (s * x + a) % p, q, 0), -1, p) % p
        out = [(o + w * a) % p for o, a in zip(out, q[::-1])]
    return out


def coin(n, name, points, chain, comb, opened, p=P, void=True, sqrt=root, sums=None):
    """Runs the program. opened(round, form) gives the opened value. Slots: sources 0 to n + bits - 1, then masks, and "u" is the last one.
    chain[K] and comb[J] are the two parts of the value. It gives the list of (round, form, value), or None if the coin is void."""
    inverse, spec, factors, rounds, low, _ = PLANS[name]
    bits, first, second, more = COMBS[points]
    x, y, half, log, nxt = plan(name, p), comb_plan(points, p), (p + 1) // 2, [], itertools.count(n + bits)

    def show(rd, form):
        log.append((rd, form, opened(rd, form)))
        return log[-1][2]

    def wire(rd, form, m): return {(m,): 1, (): show(rd, add((1, form), (-1, {(m,): 1}), p=p))}
    def quad(d, w): return add(*[(c, times(w[a], w[b], p)) for (a, b), c in d.items()], p=p)

    def last(ts, by, w, factors, rd, masks):
        part = lambda f: add(*[(c, functools.reduce(lambda u, i: times(u, w[i], p), ts[k][1], {(): 1})) for k, c in by.items() if ts[k][0] == f], p=p)
        return add((1, part(None)), *[(1, times(w[f], wire(rd, part(i), masks[i]), p)) for i, f in enumerate(factors)], p=p)
    m = [next(nxt) for _ in range(1 + inverse + len(spec) + len(factors))]
    k = [next(nxt) for _ in range(first + second + len(more))]
    squares = [show(0, {(i, i): 1}) for i in range(n + bits)]
    c = show(0, {(m[0], m[1]): 1}) if inverse else 1
    w = [{(m[0],): 1}] + [{(m[1],): 1}] * inverse
    w += [wire(0, quad(d, w), m[len(w) + i]) for i, d in enumerate(x["defs"]) if spec[i][2] == 0]
    if not all(squares) or void and not c or None in [sqrt(s) for s in squares]:
        return None
    if inverse:
        u = pow(c, p - 2, p)
        w = [add((pow(u, max(0, -e), p), f), p=p) for e, f in zip([1, -1] + [s[0] for s in spec], w)]
    b = [{(i,): half * pow(sqrt(s), -1, p) % p, (): half} for i, s in enumerate(squares)]
    weights, count = (sums or SUMS[n])["weights"], (sums or SUMS[n])["count"]
    t = show(1, add(*zip(weights, b), (-1, {(m[0],): 1}), p=p))
    values = [s for s, K in enumerate(count) if K >= 0]
    if inverse and t in values and void:
        return None
    v = b[n:] + [wire(1, quad(d, b[n:]), k[i]) for i, d in enumerate(y["defs"][:first])]
    for rd in range(1, rounds + 1):
        w += [wire(rd, quad(d, w), m[1 + inverse + i]) for i, d in enumerate(x["defs"]) if spec[i][2] == rd]
        if rd == 2:
            v2 = v + [wire(2, quad(d, v), k[first + i]) for i, d in enumerate(y["defs"][first:])]
            second_part = last(y["terms"], y["solve"](comb), v2, more, 2, k[first + second:])
    rs = [(s - t) % p for s in values]
    co = through(rs, [chain[count[s]] * pow(r, -low, p) % p for s, r in zip(values, rs)], p)
    by = add(*[(a, x["by"][e]) for e, a in enumerate(co)], p=p)
    show(rounds + 1, add((1, last(x["terms"], by, w, factors, rounds, m[1 + inverse + len(spec):])), (1, second_part), (-1, {("u",): 1}), p=p))
    return log


def squares_of(g, size, p=P, sqrt=root, seven=7):
    """g maps pairs of slots to factors. It gives size forms of weight 1 and one of weight seven, whose weighted squares sum to the quadratic form."""
    half = (p + 1) // 2
    a = [[(g.get((min(i, j), max(i, j)), 0) * (1 if i == j else half)) % p for j in range(size)] for i in range(size)]
    plain, odd = [], []
    while any(map(any, a)):
        i = next((i for i in range(size) if a[i][i]), None)
        if i is None:
            i, j = next((i, j) for i in range(size) for j in range(size) if a[i][j])
            form, d = [(x + y) % p for x, y in zip(a[i], a[j])], pow(2 * a[i][j], -1, p)
        else:
            form, d = list(a[i]), pow(a[i][i], -1, p)
        a = [[(x - d * u * v) % p for x, v in zip(row, form)] for row, u in zip(a, form)]
        s = sqrt(d)
        (plain if s is not None else odd).append([x * (s if s is not None else sqrt(d * pow(seven, -1, p) % p)) % p for x in form])
    al = next(x for x in range(1, p) if sqrt((seven - x * x) % p) is not None)
    be = sqrt((seven - al * al) % p)
    while len(odd) > 1:
        u, v = odd.pop(), odd.pop()
        plain += [[(al * x + be * y) % p for x, y in zip(u, v)], [(be * x - al * y) % p for x, y in zip(u, v)]]
    return plain + [[0] * size] * (size - len(plain)) + (odd or [[0] * size])


safe_root = lambda x: root(x) if residue(x) else None
