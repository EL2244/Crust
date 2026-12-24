"""Shallow circuits on shared bits for tables, coins and kits. A gate keeps one sum of products, and its round is one more than that of its newest factor."""
from functools import lru_cache

import numpy as np


class Wire:
    def __init__(s, v, d=0, const=None):
        s.v, s.d, s.const = v, d, const

    def __add__(s, o):
        if o.const == 0:
            return s
        if s.const == 0:
            return o
        both = s.const is not None and o.const is not None
        return Wire(s.v ^ o.v, max(s.d, o.d), s.const ^ o.const if both else None)


class Circuit:
    """Wires hold one bit for each test vector. A form is a list of pairs of wires."""

    def __init__(s, size):
        s.size, s.gates, s.products = size, 0, 0
        s.zero, s.one = Wire(np.zeros(size, np.uint8), 0, 0), Wire(np.ones(size, np.uint8), 0, 1)

    def keep(s, form):
        v, d = np.zeros(s.size, np.uint8), 0
        for a, b in form:
            if a.const == 0 or b.const == 0:
                continue
            v, d = v ^ (a.v & b.v), max(d, a.d, b.d)
            s.products += a.const is None and b.const is None
        s.gates += 1
        return Wire(v, d + 1)

    def monomials(s, bits):
        """All products of these bits, each from two halves."""
        m = {0: s.one}
        for i, b in enumerate(bits):
            m[1 << i] = b
        for x in sorted(range(1, 1 << len(bits)), key=lambda x: bin(x).count("1")):
            if x not in m:
                on = [i for i in range(len(bits)) if x >> i & 1]
                half = sum(1 << i for i in on[:len(on) // 2])
                m[x] = s.keep([(m[half], m[x ^ half])])
        return m

    def linear(s, mono, table):
        """The wire with this truth table, as a sum of monomials."""
        a = list(table)
        for i in range(len(a).bit_length() - 1):
            for x in range(len(a)):
                if x >> i & 1:
                    a[x] ^= a[x ^ (1 << i)]
        out = s.zero
        for x, on in enumerate(a):
            out = out + mono[x] if on else out
        return out


# ---- plans. A stretch of fair bits gives the product z of their complements and the forms K = sum over i of [the first 1 is at i] t_i.
def front(entries):
    best = {}
    for g, tf, tz, plan in entries:
        if (tf, tz) not in best or g < best[tf, tz][0]:
            best[tf, tz] = (g, plan)
    rows = sorted((g, tf, tz, plan) for (tf, tz), (g, plan) in best.items())
    out = []
    for r in rows:
        if not any(o[1] <= r[1] and o[2] <= r[2] for o in out):
            out.append(r)
    return out


@lru_cache(None)
def prefixes(n):
    """All prefix products of n bits: gates, round of the newest, round of the last."""
    if n == 1:
        return [(0, 0, 0, ("bit",))]
    out = [(g + 1, max(tf, tz + 1), tz + 1, ("more", p)) for g, tf, tz, p in prefixes(n - 1)]
    for w in range(2, min(n, 9)):
        out += [(g + h + w, max(tf, max(tz, uf) + 1), max(tz, uz) + 1, ("times", p, q)) for g, tf, tz, p in prefixes(n - w) for h, uf, uz, q in prefixes(w)]
    return front(out)


@lru_cache(None)
def stretch(n, c, t0, last):
    """c forms on n bits, with factors t_i that stand in round t0. The last stretch needs no z beyond its own bits."""
    out = [(g, max(tf, t0), tz, p) for g, tf, tz, p in prefixes(n)]
    if n > 1:
        out += [(g + 1, max(tf, tz + 1), tz + 1, ("more", p)) for g, tf, tz, p in stretch(n - 1, c, t0, False)]
    for w in range(2, n):
        left = stretch(n - w, c, t0, False)
        if w < 9:
            out += [(g + h + w, max(tf, max(tz, uf) + 1), max(tz, uz) + 1, ("times", p, q)) for g, tf, tz, p in left for h, uf, uz, q in prefixes(w)]
        out += [(g + h + c + (not last), max(tf, tz, uf + 1), max(tz, uz) + 1, ("then", p, q)) for g, tf, tz, p in left for h, uf, uz, q in stretch(w, c, t0, last)]
    out = [x for x in out if x[0] <= n + 50]
    return front([(g, tf, 0, p) for g, tf, tz, p in out] if last else out)


size = lambda p: 1 if p[0] == "bit" else size(p[1]) + (1 if p[0] == "more" else size(p[2]))


def build(C, plan, e, t, end, wrong=False):
    """e: fair bits. t[i]: the factors of row i. end: those of the row of all zeros, in the last stretch. Gives forms, z and all prefix products if they stand."""
    c = len(t[0])
    close = lambda K, z: [k + [(z, end[o])] for o, k in enumerate(K)] if end else K
    if plan[0] == "bit":
        z = C.one + e[0]
        return close([[(e[0], t[0][o])] for o in range(c)], z), z, [z]
    a = size(plan[1])
    K, z, ps = build(C, plan[1], e[:a], t[:a], None, wrong)
    if plan[0] == "then":
        K2, z2, _ = build(C, plan[2], e[a:], t[a:], end, wrong)
        K = [k + [(C.one if wrong else z, C.keep(k2))] for k, k2 in zip(K, K2)]
        return K, None if end else C.keep([(z, z2)]), None
    new = [C.keep([(z, C.one + e[a])])] if plan[0] == "more" else [C.keep([(z, p)]) for p in build(C, plan[2], e[a:], t[a:], None)[2]]
    for i, (x, y) in enumerate(zip([z] + new, new)):
        K = [k + [(x + y, t[a + i][o])] for o, k in enumerate(K)]
    return close(K, new[-1]), new[-1], ps and ps + new


def options(kind, index, n, outs):
    """(gates, round of the outputs, plan) for a table with 2^index cells and n further bits. choice: one form picks the cell's value or its alias.
    bit: the form itself is the output."""
    mono, t0 = 2 ** index - index - 1, max(index - 1, 0).bit_length()
    return [(mono + g + 1 + outs * (kind == "choice"), tf + 1 + (kind == "choice"), p) for g, tf, _, p in stretch(n, 1, t0, True)]


def best(opts):
    out = []
    for x in sorted(opts, key=lambda x: (x[1], x[0])):
        if not out or x[0] < out[-1][0]:
            out.append(x)
    return out


# ---- tables
def alias(masses, n):
    """Thresholds in [0, 2^n] and aliases for masses in units of 2^-n over the number of cells."""
    m, full = list(masses), 1 << n
    small, large, keep, to = [j for j, x in enumerate(m) if x < full], [j for j, x in enumerate(m) if x >= full], [full] * len(m), list(range(len(m)))
    while small:
        a, b = small.pop(), large.pop()
        keep[a], to[a], m[b] = m[a], b, m[b] - (full - m[a])
        (small if m[b] < full else large).append(b)
    return keep, to


def keep_rows(keep, n):
    """Row i has the mass 2^-(i + 1), and the row of all zeros 2^-n. Entry 1 keeps the cell's own value."""
    return [[1 if k == 1 << n else k >> (n - 1 - i) & 1 for k in keep] for i in range(n)] + [[int(k == 1 << n) for k in keep]]


def vectors(index, n, fills, rng):
    """Each cell with each place of the first 1, and random bits after it. Gives index bits, fair bits, and for each vector its cell and the place of its first 1 (n if it has none)."""
    cell, row = np.repeat(np.arange(2 ** index), (n + 1) * fills), np.tile(np.repeat(np.arange(n + 1), fills), 2 ** index)
    e = [np.where(row == i, 1, np.where(row < i, rng.integers(0, 2, len(row)), 0)).astype(np.uint8) for i in range(n)]
    return [(cell >> i & 1).astype(np.uint8) for i in range(index)], e, cell, row


def choice(C, plan, idx, e, keep, wrong=False):
    """The kept bit that picks the cell's own value, and the monomials of the index."""
    mono = C.monomials(idx)
    t = [[C.linear(mono, r)] for r in keep]
    return C.keep(build(C, plan, e, t[:-1], t[-1], wrong)[0][0]), mono


def table(C, plan, idx, e, own, other, keep, wrong=False):
    """Outputs of an alias table. own[o], other[o]: truth tables of output o on the value of the cell and on its alias."""
    k, mono = choice(C, plan, idx, e, keep, wrong)
    return [C.keep([(C.one, C.linear(mono, y)), (k, C.linear(mono, [a ^ b for a, b in zip(x, y)]))]) for x, y in zip(own, other)]


def masses_of(outs, cell, row, n, fills, values):
    """The exact masses that a circuit gives, in units of 2^-n over the number of cells, or None if bits after the first 1 are read."""
    v = sum(o.v.astype(np.int64) << i for i, o in enumerate(outs)).reshape(-1, fills)
    if (v != v[:, :1]).any():
        return None
    m = [0] * values
    for x, r in zip(v[:, 0], row[::fills]):
        m[x] += 1 << max(n - 1 - int(r), 0)
    return m


def run(plan, masses, index, n, rng, wrong=False, fills=3):
    """Builds the table on bits, and gives gates, products, rounds and whether its masses are the asked ones."""
    idx, e, cell, row = vectors(index, n, fills, rng)
    C, bit, (keep, to) = Circuit(len(cell)), lambda xs, o: [x >> o & 1 for x in xs], alias(masses, n)
    got = table(C, plan, [Wire(x) for x in idx], [Wire(x) for x in e], [bit(range(len(masses)), o) for o in range(index)], [bit(to, o) for o in range(index)], keep_rows(keep, n), wrong)
    return C.gates, C.products, max(o.d for o in got), masses_of(got, cell, row, n, fills, len(masses)) == list(masses)
