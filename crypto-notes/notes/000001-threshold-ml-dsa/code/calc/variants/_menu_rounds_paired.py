"""The coin on pairs (proofs/glaze-menu-rounds.md): each product that a later formula reads opens as a pair at Multiply, so wires and last openings are linear in slots.
A form is a dict: None holds the constant, a slot its factor, and ("x", slot, slot) the factor of a product."""
import functools

import _lasting_program as program
from _lasting_late import P, root, up

HALF, LN2, mix, inv = program.HALF, program.LN2, program.mix, program.inv
count = lambda n: 2 if n <= 6 else 3 if n <= 10 else 4 if n <= 16 else 5
sizes = lambda n, q=None: [n // (q or count(n)) + (i < n % (q or count(n))) for i in range(q or count(n))]


@functools.cache
def plan(n, bits, q=None):
    """Sources; pairs as mask -> list of products, in the order of opening; masks of wires; units; and the order of the change of variables."""
    src, pairs, wires, units, order, slots = [("s", i) for i in range(n + bits)], {}, [], [], [], {}

    def pair(x, y, keep=True):
        m = ("p", x, y)
        pairs[m] = [(x, y)]
        order.append(m)
        return m

    def part(first, size):
        s = src[first:first + size]
        lo = s[:2] + [pair(s[0], s[1])]
        hi = s[2:] + ([pair(s[2], s[3])] if size == 4 else [])
        slots[first] = lo + hi + [pair(x, y) for x in lo for y in hi]
        return lo + hi if size > 2 else s

    def wire(name):
        wires.append(("w", name))
        order.append(("w", name))
        return "w", name
    at, parts = 0, sizes(n, q)
    for z in parts:
        units.append(part(at, z))
        at += z
    units.append(part(n + bits - 4, 4))
    low = part(n, bits - 4)
    marks = [wire("F%d" % e) for e in range(len(slots[n]))]
    left = [wire("C%d" % e) if e > 1 and x in low else x for e, x in enumerate(slots[n])]
    units.append(low + marks[:2])
    units.extend([x, m] for x, m in zip(left[2:], marks[2:]))
    shared, last = list(zip(left, marks)), len(parts)
    reads = [wire("W%d" % last)]
    top = list(reads)
    for i in range(last - 1, 2 if last > 3 else 1, -1):
        m = wire("A%d" % i)
        made = [pair(m, x) for x in reads]
        reads = [wire("W%d" % i), m] + reads + made[1:]
        top = list(reads)
    left = [wire("A1")]
    if last > 3:
        left.append(wire("A2"))
        left.append(pair(*left))
        left.append(wire("G2"))
        shared.append((left[0], left[3]))
    lead = left[2] if last > 3 else left[0]
    for x in left[:3]:
        for y in reads:
            if (x, y) == (lead, reads[0]):
                shared.append((x, y))
            else:
                pair(x, y)
    units.append(left + top)
    pairs["p", "all"] = shared
    order.append(("p", "all"))
    return src, pairs, wires, units, order, slots


def shape(n, bits, q=None):
    """Values of a coin beside u, those that open at Multiply, wires, and the sizes of its units."""
    src, pairs, wires, units, _, _ = plan(n, bits, q)
    return len(src) + len(pairs) + len(wires), len(src) + len(pairs), len(wires), tuple(sorted(map(len, units), reverse=True))


@functools.cache
def stacks(units, coins, width):
    """The units of a coin by falling size, each into the first stack of this coin with room. It gives the number of stacks, or None."""
    if units[0] > width:
        return None
    rooms = []
    for u in units:
        at = next((i for i, x in enumerate(rooms) if x >= u), None)
        if at is None:
            rooms.append(width - u)
        else:
            rooms[at] -= u
    return len(rooms) * coins


def layout(n, bits, size, blocks, stages, width, link, cols=256):
    """Places of all values, the number of samples, the products and the members of each used stack. A stage has blocks blocks of size coins."""
    src, pairs, wires, units, _, _ = plan(n, bits)
    rooms, at = [], {}
    for u in sorted(units, key=len, reverse=True):
        i = next((i for i, x in enumerate(rooms) if x + len(u) <= width), len(rooms))
        rooms += [0] * (i == len(rooms))
        at.update({x: (i, rooms[i] + e) for e, x in enumerate(u)})
        rooms[i] += len(u)
    coins, sets = size * blocks * stages, blocks * stages * up(size, link)
    bundles, where, members = up(coins * len(rooms), cols), {}, {}
    slot = lambda stack, e: (stack // cols * (width + 5) + e) * cols + stack % cols
    for k in range(coins):
        for x, (i, e) in at.items():
            where[k, x] = slot(k * len(rooms) + i, e)
            members.setdefault(k * len(rooms) + i, {})[e] = k, x
    where.update({("sp", y, c): slot(y, width + c) for y in members for c in range(5)})
    rest = [(k, x) for k in range(coins) for x in src + list(pairs) + wires if x not in at] + [("mk", t, i, c) for t in range(stages) for i in range(2 * width) for c in range(5)]
    late = [(k, ("u",)) for k in range(coins)] + [("mu", g, j) for g in range(sets) for j in range(4)]
    samples = max(bundles * (width + 5), up(len(where) + len(rest) + len(late), cols))
    free = sorted(set(range(samples * cols)) - set(where.values()))
    where.update(zip(rest, free))
    where.update(zip(late, free[len(free) - len(late):]))
    first = lambda b: b * (width + 5)
    prods = [(first(b) + x, first(b) + y) for b in range(bundles) for x in range(width) for y in range(x, width + 5)]
    return where, samples, prods, members, len({where[x] // cols for x in late})


def first_forms(n, bits, q=None):
    """The values that open at Multiply: squares of sources, then pairs."""
    src, pairs, *_ = plan(n, bits, q)
    return {**{x: {("x", x, x): 1} for x in src}, **{m: {**{("x", *y): 1 for y in xs}, m: P - 1} for m, xs in pairs.items()}}


def later_forms(n, bits, table, far, seen, q=None, wired=None):
    """seen holds the opened squares and pairs. It gives the forms of the wires, and with their opened values wired the form of the last opening. All are linear."""
    src, pairs, wires, _, _, slots = plan(n, bits, q)
    rho = {x: inv(root(seen[x])) for x in src}

    def times(f, g):
        out = {}
        for x, c in f.items():
            for y, d in g.items():
                if c * d % P == 0:
                    continue
                if x is None or y is None:
                    term = {y if x is None else x: 1}
                elif ("p", x, y) in pairs:
                    term = {None: seen["p", x, y], ("p", x, y): 1}
                else:
                    assert (x, y) in pairs["p", "all"] and c * d % P == 1
                    term = {("all", x, y): 1}
                out = mix((1, out), (c * d, term))
        return out

    def signs(first, size):
        s = [{x: rho[x]} for x in src[first:first + size]]
        lo = {0: {None: 1}, 1: s[0], 2: s[1], 3: times(s[0], s[1])}
        hi = {0: {None: 1}, **({1: s[2]} if size > 2 else {}), **({2: s[3], 3: times(s[2], s[3])} if size > 3 else {})}
        return {x + 4 * y: times(f, g) for x, f in lo.items() for y, g in hi.items()}

    def tabled(sg, values):
        c = [sum(v * (-1) ** bin(t & ~j).count("1") for j, v in enumerate(values)) * inv(len(values)) % P for t in range(len(values))]
        return mix(*[(c[t], sg[t]) for t in range(len(values))])
    A, G, at, parts = {}, {}, 0, sizes(n, q)
    for i, z in enumerate(parts, 1):
        sg, lead = signs(at, z), [next((e for e in range(z) if not j >> e & 1), z) for j in range(1 << z)]
        A[i] = tabled(sg, [int(x == z) for x in lead])
        G[i] = tabled(sg, [(far - at * LN2 if x == z and i == len(parts) else x * LN2) % P for x in lead])
        at += z
    low = bits - 4
    lo, hi = signs(n, low), signs(n + low, 4)
    c = [[sum(table[j + (h << low)] * (-1) ** bin(t & ~j).count("1") for j in range(1 << low)) * inv(1 << low) % P for h in range(16)] for t in range(1 << low)]
    F = [tabled(hi, x) for x in c]
    on = lambda x: mix(*[(lo[t].get(x, 0), F[t]) for t in range(1 << low)])
    forms, last = {}, len(parts)

    def wire(name, f):
        forms["w", name] = mix((1, f), (-1, {("w", name): 1}))
        return {None: wired["w", name] if wired else 0, ("w", name): 1}
    comb = [times(wire("C%d" % e, {x: 1}) if ("w", "C%d" % e) in wires else {x: 1}, wire("F%d" % e, on(x))) for e, x in enumerate(slots[n])]
    H = wire("W%d" % last, G[last])
    for i in range(last - 1, 2 if last > 3 else 1, -1):
        a, m, w = wire("A%d" % i, A[i]), ("w", "A%d" % i), ("w", "W%d" % (i + 1))
        whole = times({m: 1}, {w: 1})
        H = mix((1, wire("W%d" % i, mix((1, G[i]), (1, whole)))), (1, times(a, H)), (-1, whole))
    a = wire("A1", A[1])
    chain = mix((1, times(a, wire("G2", G[2]))), (1, times(times(a, wire("A2", A[2])), H))) if last > 3 else times(a, H)
    if wired:
        total = mix((1, G[1]), (1, chain), (1, on(None)), *[(1, x) for x in comb], (-1, {("u",): 1}))
        shared = [k for k in total if k is not None and k[0] == "all"]
        assert sorted(k[1:] for k in shared) == sorted(pairs["p", "all"]) and all(total[k] == 1 for k in shared)
        forms["u",] = mix((1, {k: v for k, v in total.items() if k not in shared}), (1, {None: seen["p", "all"], ("p", "all"): 1}))
    return forms
