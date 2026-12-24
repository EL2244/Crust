"""The coin in one round of wires, its layout on sixes and its lanes, for a short session (proofs/glaze-samples-short.md)."""
import random

import _lasting_program as program
from _lasting_late import P, root, up

HALF, LN2, mix, inv = program.HALF, program.LN2, program.mix, program.inv
I = root(P - 1)
CROSS = {(0, 1), (3, 4)} | {(x, y) for x in range(3) for y in range(3, 6)}
quarters = lambda n: [n // up(n, 4) + (i < n % up(n, 4)) for i in range(up(n, 4))]


def plan(n, points):
    """Units of one coin as dicts sample -> name, the sources, and the masks by the round of their opening (0 is Multiply). Units of two come apart."""
    big, two, src, at = [], [], [("s", i) for i in range(n + points.bit_length() - 1)], 0
    masks = {0: [], 1: [], 2: []}

    def bits(first, size, tag):
        s = src[first:first + size]
        if size >= 3:
            big.append({0: s[0], 1: s[1], 2: ("r", tag, 0), 3: s[2], **({4: s[3], 5: ("r", tag, 1)} if size == 4 else {})})
            masks[0].extend(("r", tag, e) for e in range(size - 2))
        elif size == 2:
            two.append((s[0], s[1]))
    for i, size in enumerate(quarters(n)):
        bits(at, size, "q%d" % i)
        at += size

    def top(count, tag, late=False):
        m = lambda x: ("m", tag, x)
        if count == 2:
            two.append((m("A1"), m("G2")))
            names = ["A1", "G2"]
        elif count == 3:
            big.append({0: m("A1"), 3: m("A2"), 4: m("G3"), 5: m("W")})
            names = ["A1", "A2", "G3", "W"]
        else:
            big.append({0: m("A1"), 1: m("A2"), 2: m("X"), 3: m("A3"), 4: m("G4"), 5: m("W")})
            two.append((m("A1'"), m("G2")))
            names = ["A1", "A2", "X", "A3", "G4", "W", "A1'", "G2"]
        for x in names:
            masks[2 if late and x == "G3" else 1].append(m(x))
    q = len(quarters(n))
    if q > 4:
        top(q - 2, "tail")
        top(3, "head", True)
    elif q > 1:
        top(q, "head")
    bits(len(src) - 4, 4, "high")
    if points == 64:
        big.append({0: src[n], 1: src[n + 1], 2: ("r", "low", 0), 3: ("m", "F", 1), 4: ("m", "F", 2), 5: ("m", "F", 3)})
        masks[0].append(("r", "low", 0))
        masks[1].extend(("m", "F", i) for i in (1, 2, 3))
    else:
        bits(n, 3, "low")
        two.extend((("m", "M", i), ("m", "F", i)) for i in range(1, 8))
        masks[1].extend(("m", x, i) for x in "MF" for i in range(1, 8))
    return big, two, src, masks


def shape(n, points):
    """Sources, masks that open at Multiply, later masks, slot numbers in sixes (in thirds) and rounds of wires."""
    big, two, src, masks = plan(n, points)
    return len(src), len(masks[0]), len(masks[1]) + len(masks[2]), 3 * len(big) + len(two), 1 + bool(masks[2])


def layout(n, points, coins, links, spare):
    """coins coins, links plain slots for links, spare slots in spare sets: samples, products, the number of last samples and the number of values."""
    s, a, b, thirds, _ = shape(n, points)
    big, two, _, _ = plan(n, points)
    places = coins * len(big) + up(coins * len(two), 3)
    values = coins * (s + a + b + 1) + links + spare
    sixes = up(places, 256)
    samples = max(6 * sixes, up(values, 256))
    free = [256] * samples
    crosses = set()
    rows = [u for u in big for _ in range(coins)] + [None] * up(coins * len(two), 3)
    left = coins * len(two)
    for y, u in enumerate(rows):
        f = y // 256
        used = list(u) if u else [x for e in range(min(3, left)) for x in (e, e + 3)]
        if not u:
            crosses |= {(f, e, e + 3) for e in range(min(3, left))}
            left -= 3
        else:
            crosses |= {(f, x, z) for x, z in CROSS if x in u and z in u}
        for x in used:
            free[6 * f + x] -= 1
    need, last = coins + links, 0
    while need > 0:
        last += 1
        need -= free[samples - last]
    return samples, samples + len(crosses), last, values


def coin(n, points, opened, known, now=None):
    """The forms of all openings that can be built from the opened squares and the values known so far, by the name of the mask; ("u",) names the last opening.
    A form has a constant (None), slots and products ("x", slot, slot)."""
    big, two, src, masks = plan(n, points)
    forms = {}
    order = {v: x for u in big for x, v in u.items()} | {v: e for p in two for e, v in enumerate(p)}

    def times(f, g):
        if f is None or g is None:
            return None
        out = {}
        for x, c in f.items():
            for y, d in g.items():
                k = y if x is None else x if y is None else ("x", *sorted((x, y), key=order.get))
                out[k] = (out.get(k, 0) + c * d) % P
        return out

    def wire(f, m):
        """Opens f less the mask m, and gives f as a form that is linear in m."""
        if f is None:
            return None
        forms[m] = mix((1, f), (-1, {m: 1}))
        if now and m not in known:
            now(m, forms[m])
        return {None: known[m], m: 1} if m in known else None
    rho = [inv(root(x)) for x in opened] if opened else None
    sign = lambda i: rho and {src[i]: rho[i]}

    def pair(i, tag):
        w = wire({("x", src[i], src[i + 1]): 1}, tag)
        return w and rho and mix((rho[i] * rho[i + 1], w))

    def signs(first, size, tag):
        """All products of the signs of up to four sources, by the mask of their set."""
        lo = {0: {None: 1}, 1: sign(first)}
        if size >= 2:
            lo[2] = sign(first + 1)
            lo[3] = pair(first, ("r", tag, 0)) if size >= 3 or tag == "low" else times(lo[1], lo[2])
        hi = {0: {None: 1}}
        if size >= 3:
            hi[1] = sign(first + 2)
        if size == 4:
            hi[2], hi[3] = sign(first + 3), pair(first + 2, ("r", tag, 1))
        return {x + 4 * y: times(f, g) for x, f in lo.items() for y, g in hi.items()}

    def table(sg, values):
        """The form that takes values[j] on the bits j, where a sign 1 is the bit 1."""
        size = len(values).bit_length() - 1
        c = [sum(v * (-1) ** bin(t & ~j).count("1") for j, v in enumerate(values)) * inv(len(values)) % P for t in range(len(values))]
        return mix(*[(c[t], sg[t]) for t in range(1 << size)])
    A, G, at, q = [], [], 0, quarters(n)
    for i, size in enumerate(q):
        sg = signs(at, size, "q%d" % i)
        lead = [next((e for e in range(size) if not j >> e & 1), size) for j in range(1 << size)]
        A.append(table(sg, [int(x == size) for x in lead]))
        G.append(table(sg, [(program.FAR - at * LN2 if x == size and i == len(q) - 1 else x * LN2) % P for x in lead]))
        at += size

    def chain(A, G, tag):
        m = lambda x: ("m", tag, x)
        if len(G) == 1:
            return G[0]
        if len(G) == 2:
            return mix((1, G[0]), (1, times(wire(A[0], m("A1")), wire(G[1], m("G2")))))

        def inner(a, g, z, ma, mz):
            """g + a z as a form that is linear in three masks."""
            wa, wz, w = wire(a, ma), wire(z, mz), wire(mix((1, g), (1, {("x", ma, mz): 1})), m("W"))
            return wa and wz and w and mix((1, w), (wa[None], {mz: 1}), (wz[None], {ma: 1}), (1, {None: wa[None] * wz[None]}))
        if len(G) == 3:
            return mix((1, G[0]), (1, times(wire(A[0], m("A1")), inner(A[1], G[1], G[2], m("A2"), m("G3")))))
        w1, w2, x = wire(A[0], m("A1")), wire(A[1], m("A2")), wire({("x", m("A1"), m("A2")): 1}, m("X"))
        both = w1 and w2 and x and mix((1, x), (w1[None], {m("A2"): 1}), (w2[None], {m("A1"): 1}), (1, {None: w1[None] * w2[None]}))
        return mix((1, G[0]), (1, times(wire(A[0], m("A1'")), wire(G[1], m("G2")))), (1, times(both, inner(A[2], G[2], G[3], m("A3"), m("G4")))))
    value = chain(A[:2] + [None], G[:2] + [chain(A[2:], G[2:], "tail")], "head") if len(q) > 4 else chain(A, G, "head")
    low = len(src) - n - 4
    lo, hi = signs(n, low, "low"), signs(len(src) - 4, 4, "high")
    comb = program.COMB[points]
    c = [[sum(comb[j + (h << low)] * (-1) ** bin(t & ~j).count("1") for j in range(1 << low)) * inv(1 << low) % P for h in range(16)] for t in range(1 << low)]
    F = [table(hi, x) if rho else None for x in c]
    key = lambda t: t if low == 2 else t % 4 + 4 * (t >> 2)
    parts = [times(lo[key(t)] if low == 2 else wire(lo[key(t)], ("m", "M", t)), wire(F[t], ("m", "F", t))) for t in range(1, 1 << low)]
    total = mix((1, value), (1, F[0]), *[(1, x) for x in parts], (-1, {("u",): 1}))
    if total is not None:
        forms["u",] = total
        if now and ("u",) not in known:
            now(("u",), total)
    return forms


def lane(n, points, forms, words):
    """One lane. words(name) gives a uniform residue. It returns the weights on openings, those on the squares of sources, and the forms whose squares add up to the products and squares of the weighted sum; None if a pivot is zero."""
    big, two, src, _ = plan(n, points)
    psi = {m: words(("psi", m)) for m in forms}
    g = {}
    for m, f in forms.items():
        for k, c in f.items():
            if k is not None and k[0] == "x":
                g[k[1:]] = (g.get(k[1:], 0) + psi[m] * c) % P
    on, out = {}, []
    for unit in [[u[x] for x in sorted(u)] for u in big] + [list(p) for p in two]:
        q = {(x, y): g.get((x, y), 0) for i, x in enumerate(unit) for y in unit[i + 1:]}
        at = lambda x, y: q.get((x, y), q.get((y, x), 0))
        rest, diag = list(unit), {x: 0 for x in unit}
        for x, y in pivots(unit):
            if y[0] == "s":      # a source takes a uniform weight on its square, and the product is y times all that meets it
                on[y] = words(("on", y))
                rest.remove(x), rest.remove(y)
                X, Y = {y: 1}, {y: on[y], x: at(x, y), **{z: at(y, z) for z in rest}}
                assert all(at(x, z) == 0 for z in rest) and diag[x] == diag[y] == 0
            else:
                p = at(x, y)
                if p == 0:
                    return None
                rest.remove(x), rest.remove(y)
                assert diag[x] == diag[y] == 0
                X, Y = {x: p, **{z: at(y, z) for z in rest}}, {y: 1, **{z: at(x, z) * inv(p) % P for z in rest}}
                for i, z in enumerate(rest):
                    diag[z] = (diag[z] - X[z] * Y[z]) % P
                    for w in rest[i + 1:]:
                        q[z, w] = (q[z, w] - X[z] * Y[w] - X[w] * Y[z]) % P
            out += [mix((HALF, X), (HALF, Y)), mix((I * HALF, X), (-I * HALF, Y))]
        for i, x in enumerate(rest):
            assert x[0] == "s"
            om = words(("omega", x)) or 1
            form = {x: om, **{z: at(x, z) * inv(2 * om) % P for z in rest[i + 1:]}}
            on[x] = (om * om - diag[x]) % P
            for j, z in enumerate(rest[i + 1:]):
                diag[z] = (diag[z] - form[z] ** 2) % P
                for w in rest[i + 2 + j:]:
                    q[z, w] = (q[z, w] - 2 * form[z] * form[w]) % P
            out.append(form)
    held = {x for u in big for x in u.values()} | {x for p in two for x in p}
    for x in src:
        if x not in held:
            om = words(("omega", x)) or 1
            on[x] = om * om % P
            out.append({x: om})
    return psi, on, out


def pivots(unit):
    """The pairs of a unit that leave as a product of two forms, in order."""
    m = [x for x in unit if x[0] != "s"]
    if len(m) == len(unit):
        return {2: [(0, 1)], 4: [(3, 0), (1, 2)], 6: [(2, 5), (0, 1), (3, 4)]}[len(m)] and [(unit[a], unit[b]) for a, b in {2: [(0, 1)], 4: [(3, 0), (1, 2)], 6: [(2, 5), (0, 1), (3, 4)]}[len(m)]]
    if len(m) == 4:
        return [(unit[2], unit[5]), (unit[4], unit[1]), (unit[3], unit[0])]
    if len(m) == 2:
        return [(m[0], m[1])]
    return [(m[0], unit[3])] if m else []


def played(n, points, pair, rng, lie=None):
    """One coin in the clear: whether u plus the last opening is E, the rounds after Multiply, the count of forms, and the gap of a lane beside the weighted errors."""
    big, two, src, masks = plan(n, points)
    bits = [1 if i < pair[0] else 0 if i == pair[0] else rng.randrange(2) for i in range(n)] + [pair[1] >> i & 1 for i in range(len(src) - n)]
    v = {x: (lambda y: y if b else P - y)(rng.randrange(1, P // 2)) for x, b in zip(src, bits)}
    v.update({m: rng.randrange(P) for r in masks.values() for m in r} | {("u",): rng.randrange(P)})
    at = lambda f: sum(c * (1 if x is None else v[x[1]] * v[x[2]] if x[0] == "x" else v[x]) for x, c in f.items()) % P
    opened = [v[x] ** 2 * (4 if lie == x else 1) % P for x in src]
    known, true, rounds = {}, {}, -1
    while ("u",) not in known:
        new = {m: f for m, f in coin(n, points, opened if rounds >= 0 else None, known).items() if m not in known}
        true.update({m: at(f) for m, f in new.items()})
        known.update({m: (true[m] + (lie == m)) % P for m in new})
        rounds += 1
    forms = coin(n, points, opened, known)
    psi, on, out = lane(n, points, forms, lambda _: rng.randrange(P))
    plain = lambda f: {x: c for x, c in f.items() if x is None or x[0] != "x"}
    linear = sum(psi[m] * (known[m] - at(plain(f))) for m, f in forms.items()) + sum(on[x] * y for x, y in zip(src, opened))
    errors = sum(psi[m] * (known[m] - true[m]) for m in forms) + sum(on[x] * (y - v[x] ** 2) for x, y in zip(src, opened))
    crosses = {k[1:] for f in forms.values() for k in f if k is not None and k[0] == "x"}
    fits = all(any(x in u.values() and y in u.values() and tuple(sorted(e for e in u if u[e] in (x, y))) in CROSS for u in big) or (x, y) in two for x, y in crosses)
    return (v["u",] + known["u",]) % P == program.value(n, points, *pair), rounds - 1, len(out), (linear - sum(at(f) ** 2 for f in out)) % P, errors % P, fits
