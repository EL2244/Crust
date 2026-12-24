"""Programs of a coin in stacks, under the folded check (ready pools of proofs/glaze-menu-rounds.md).
A coin has sources and then masks, numbered from 0. A form maps None, a number, a pair of numbers (a product) or "u" to its factor."""
import functools
import json
import os

import _corner_coins_ahead_fold as fold
import _corner_short as short
import _lasting_program as program
import _menu_engine_program as wired
import lasting_samples_levers as lev
from _corner_coins_ahead_fold import DEG, LINK, P, Fold, base, obj, sets_of

TABLES = {**program.COMB, 60: json.load(open(os.path.join(program.HERE, "_glaze_menu_combs.json")))["60"]}
size_of = lambda points: 64 if points == 60 else points


class Wait(Exception):
    pass


class Coin:
    """open(known) gives the forms that can open next, by label. The label "last" names E less u."""

    def __init__(c, n, points): c.n, c.points, c.sources = n, points, n + size_of(points).bit_length() - 1
    def squares(c): return {("sq", i): {(i, i): 1} for i in range(c.sources)}
    def told(c, known): return [known["sq", i] for i in range(c.sources)]
    def tests(c, known): return {}
    def count(c, bits): return next((i for i in range(c.n) if not bits[i]), c.n)
    def value(c, bits, far=program.FAR): return ((far if c.count(bits) == c.n else c.count(bits) * program.LN2) + TABLES[c.points][sum(x << i for i, x in enumerate(bits[c.n:]))]) % P


class Plan(Coin):
    def __init__(c, n, points, name, far=program.FAR):
        super().__init__(n, points)
        inverse, spec, factors, c.rounds, _, _ = wired.PLANS[name]
        bits, first, second, more = wired.COMBS[size_of(points)]
        c.name, c.inverse, w, v = name, inverse, 1 + inverse + len(spec) + len(factors), first + second + len(more)
        c.masks, c.chain = w + v, [i * program.LN2 for i in range(n)] + [far]
        c.units = [list(range(c.sources, c.sources + w)), list(range(n, c.sources)) + list(range(c.sources + w, c.sources + w + v))]

    def count(c, bits): return wired.SUMS[c.n]["count"][sum(w * x for w, x in zip(wired.SUMS[c.n]["weights"], bits))]
    def label(c, r, e): return "last" if r == c.rounds + 1 else ("sq", e) if r == 0 and e < c.sources else (r, e)

    def open(c, known):
        out, seen, now = {}, {}, []

        def opened(r, f):
            x = c.label(r, seen.setdefault(r, 0))
            seen[r] += 1
            if x in known:
                return known[x]
            now[:] = now or [r]
            if r > now[0]:
                raise Wait
            out[x] = {(None if not k else k[0] if len(k) == 1 else k): y for k, y in f.items() if y}
            return 10 ** 9 if r else 1
        try:
            wired.coin(c.n, c.name, size_of(c.points), c.chain, TABLES[c.points], opened, void=False, sqrt=wired.safe_root)
        except Wait:
            pass
        return out

    def tests(c, known):
        values = [s for s, k in enumerate(wired.SUMS[c.n]["count"]) if k >= 0]
        return dict(iv_is_not_zero=known.get((0, c.sources)) != 0, t_is_no_value=known.get((1, 0)) not in values) if c.inverse else {}


@functools.cache
def two_low_bits():
    """The program of Lemma C2, as glaze_menu_constants.py builds it."""
    from _menu_finer_relation import changed
    program.FORMS[60] = [[program.moebius([pow(t[i], e, P) for t in [program.moebius(TABLES[60][4 * b:4 * b + 4]) for b in range(16)]]) for i in range(4)] for e in (1, 2)]
    return changed("lasting_samples_levers", "_two_low_bits", [("monomials(n, 3), monomials(n + 3, 4 if points == 128 else 3)", "monomials(n, 2), monomials(n + 2, 4)"), ("for i in range(1, 8)]", "for i in range(1, 4)]")], 'if __name__ == "__main__":')


class Levers(Coin):
    def __init__(c, n, points, tree):
        super().__init__(n, points)
        c.crossed = (two_low_bits() if points == 60 else lev).crossed_coin
        c.name, c.tree, c.masks, c.units = "tree" if tree else "line", tree, lev.coin(n, size_of(points), tree, True)[1] - (points == 60), [list(u) for u in c.crossed(n, points, tree, [1] * c.sources, {})[1]]

    def open(c, known):
        if ("sq", 0) not in known:
            return c.squares()
        name = lambda x: x if x is None else "u" if x[0] == "u" else x[1] if x[0] == "s" else c.sources + x[1] if x[0] == "m" else (c.sources + x[1],) * 2 if x[0] == "sq" else x[1:]
        label = lambda j: "last" if j == c.masks else ("m", j)
        forms = c.crossed(c.n, c.points, c.tree, c.told(known), {j: known[label(j)] for j in range(c.masks + 1) if label(j) in known})[0]
        return {label(j): {name(x): y for x, y in f.items()} for j, f in forms.items() if label(j) not in known}


class Wires(Coin):
    def __init__(c, n, points):
        super().__init__(n, points)
        big, two, src, masks = short.plan(n, size_of(points))
        c.at = {x: e for e, x in enumerate(src + [m for r in sorted(masks) for m in masks[r]])}
        c.name, c.masks, c.units = "wires", len(c.at) - len(src), [[c.at[u[x]] for x in sorted(u)] for u in big] + [[c.at[x] for x in p] for p in two]

    def open(c, known):
        program.COMB, kept = {**program.COMB, size_of(c.points): TABLES[c.points]}, program.COMB
        first = ("sq", 0) not in known
        forms = short.coin(c.n, size_of(c.points), None if first else c.told(known), {(("u",) if x == "last" else x): y for x, y in known.items() if x[0] != "sq"})
        program.COMB = kept
        name = lambda x: x if x is None else "u" if x == ("u",) else tuple(sorted((c.at[x[1]], c.at[x[2]]))) if x[0] == "x" else c.at[x]
        out = {("last" if m == ("u",) else m): {name(x): y for x, y in f.items()} for m, f in forms.items()}
        return {**(c.squares() if first else {}), **{m: f for m, f in out.items() if m not in known}}


def stacks(units, width):
    """First fit by falling size: for each value of a unit its stack and its place, and the number of stacks."""
    room, where = [], {}
    for u in sorted(units, key=lambda u: -len(u)):
        at = next((e for e, x in enumerate(room) if x >= len(u)), len(room))
        room += [width] * (at == len(room))
        where.update({v: (at, width - room[at] + e) for e, v in enumerate(u)})
        room[at] -= len(u)
    return (where, len(room)) if min(room) >= 0 else None


def layout(c, size, blocks, link, width, cols, shared=False):
    """Places of all values, the number of slots, the products, the first of the last samples and the number of samples that the check reads."""
    (inside, rho), coins = stacks(c.units, width), range(size * blocks)
    where = {("s", k, v): ((rho * k + s) // cols * width + e) * cols + (rho * k + s) % cols for k in coins for v, (s, e) in inside.items()}
    rest = [("s", k, v) for k in coins for v in range(c.sources + c.masks) if v not in inside]
    read = max(-(-(len(where) + len(rest)) // cols), max(where.values()) // cols + 1)
    where.update(zip(rest, sorted(set(range(read * cols)) - set(where.values()))))
    where.update({("z", p): p for p in set(range(read * cols)) - set(where.values())})
    bundles = -(-read // width)
    where.update({("b", g, e, i): (read + DEG * g * (not shared) + e) * cols + i for g in range(bundles) for e in range(DEG) for i in range(cols)})
    at, late = (read + DEG * bundles) * cols, [("u", k) for k in coins] + [("mu", g, j) for g in range(len(sets_of(size, blocks, link))) for j in range(LINK)]
    where.update({("w", i, e): at + DEG * i + e for i in range(2 * width) for e in range(DEG)})
    n = cols * -(-(at + 2 * width * DEG + len(late)) // cols)
    where.update(zip(late, range(n - len(late), n)))
    own = lambda g: range(g * width, min(read, g * width + width))
    prods = [(a, b) for g in range(bundles) for b in own(g) for a in own(g) if a <= b] + [(a, where["b", g, e, 0] // cols) for g in range(bundles) for a in own(g) for e in range(DEG)]
    return where, n, prods, (n - len(late)) // cols, read


def named(k, f): return {(x if x is None else ("u", k) if x == "u" else ("x", ("s", k, x[0]), ("s", k, x[1])) if isinstance(x, tuple) else ("s", k, x)): y for x, y in f.items()}


class Stacked(Fold):
    """The fold on forms whose products are ("x", slot, slot)."""

    def __init__(x, place, cols, width, read, forms, values, psi, spare=True, masked=True):
        Fold.__init__(x, place, cols, width, read, [{v: y for v, y in f.items() if v is None or v[0] != "x"} for f in forms], values, psi, spare, masked)
        for f, w in zip(forms, psi):
            for v, y in f.items():
                if v is not None and v[0] == "x":
                    a = tuple(sorted((place[v[1]], place[v[2]])))
                    assert a[0] % cols == a[1] % cols and a[0] // cols // width == a[1] // cols // width
                    x.g[a] = (x.g.get(a, 0) + w * y) % P
