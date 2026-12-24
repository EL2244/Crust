"""Section 7: layout, program, lanes and claims, with each value as a form in its unknowns."""
import os
import re

from base import H, P, digest, le, num

HERE = os.path.dirname(os.path.abspath(__file__)) + "/../../../.."
TEXTS = open(HERE + "/code/calc/variants/comb-128.txt").read(), open(HERE + "/proofs/glaze-lean.md").read().split("*A comb of 64 points.*")[1].split("\x60" * 3)[1]
COMB = {len(c): c for c in ([int(v) for v in re.findall(r"\d+", t)] for t in TEXTS)}
LN2, HALF = 3 << 37, (P + 1) // 2
FAR = P // 2 + 5 * LN2
ones = lambda l: sum(bin(i).count("1") for i in range(l))
square = lambda x: x % P == 0 or pow(x, (P - 1) // 2, P) == 1
hat = lambda f: [sum((-1) ** bin(S ^ U).count("1") * f[U] for U in range(len(f)) if U & S == U) % P for S in range(len(f))]


def root(x):
    """The root below P/2 (Tonelli and Shanks)."""
    if x % P == 0:
        return 0
    e, odd = 17, (P - 1) >> 17
    c, t, r = pow(7, odd, P), pow(x, odd, P), pow(x, (odd + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, e) if pow(t, 1 << i, P) == 1)
        b = pow(c, 1 << e - i - 1, P)
        e, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return min(r, P - r)


def mix(*parts):
    out = {}
    for c, f in parts:
        for x, v in f.items():
            out[x] = (out.get(x, 0) + c * v) % P
    return out


class Layout:
    def __init__(l, per, blocks, groups, n, points, tree):
        l.per, l.blocks, l.groups, l.n, l.points, l.tree, l.d, l.h = per, blocks, groups, n, points, tree, points.bit_length() - 1, (n + 1) // 2
        l.ns, l.nm = n + l.d, (ones(l.h) + ones(n - l.h) if tree else n - 2) + 12 + (11 if points == 128 else 4)
        l.nq, l.n7, l.coins = l.ns + l.nm, l.nm // 2, per * blocks
        l.join = 1 + (l.h - 1).bit_length() if tree else l.h
        l.R, l.used = max(l.join, 3), l.spare(groups, 0, 0)
        l.w = [7] * l.n7 + [1] * (l.nq - l.n7)

    def a(l, k, s): return k * (l.nq + 1) + s
    def mu(l, b, j): return l.a(l.coins, 4 * b + j)
    def spare(l, group, lane, i): return l.mu(l.blocks, 0) + (5 * group + lane) * (l.nq + 1) + i


def coin(l, squares, opening, far=FAR):
    """The formulas of a coin with their rounds. Unknowns: s for a_s, ("sq", j), "u" and 1. opening gives the value of a formula."""
    forms, one = [], {"one": 1}
    bit = lambda i: {i: HALF * pow(root(squares[i]), -1, P) % P, "one": HALF}

    def times(r, x, y, x2, y2):
        j = len(forms)
        forms.append((r, mix((1, x), (1, y), (-1, {l.ns + j: 1}))))
        t = opening(j, forms[j][1])
        return mix((HALF, {"one": t * t, l.ns + j: 2 * t, ("sq", j): 1}), (-HALF, x2), (-HALF, y2))

    both = lambda r, x, y: times(r, x, y, x, y)
    halves, wide = [[bit(i) for i in range(l.h)], [bit(i) for i in range(l.h, l.n)]], l.points == 128
    M, Mh = ({0: one, **{1 << e: bit(at + e) for e in range(k)}} for at, k in ((l.n, 3), (l.n + 3, l.d - 3)))
    g = [i * LN2 for i in range(l.n - l.h)] + [far - l.h * LN2]
    U = lambda e: mix(*[(g[i + 1] ** e - g[i] ** e, x) for i, x in enumerate(halves[1])])
    c = list(zip(*(hat(COMB[l.points][8 * h:8 * h + 8]) for h in range(l.points // 8))))
    F = lambda I, e: mix(*[(w, Mh[S]) for S, w in enumerate(hat([v**e for v in c[I]]))])
    pair, terms = lambda r, m, S: both(r, m[S & -S], m[S & S - 1]), []
    for r in range(1, l.R + 1):
        for x in halves:
            old = list(x)
            for i in range(1, len(x)):
                if (i >> r - 1 & 1) if l.tree else i == r:
                    x[i] = both(r, old[(i >> r - 1 << r - 1) - 1 if l.tree else i - 1], old[i])
        if r == l.join:
            terms.append(times(r, halves[0][-1], U(1), halves[0][-1], U(2)))
        if r == 1:
            M.update({S: pair(r, M, S) for S in (3, 5, 6)})
            Mh.update({S: pair(r, Mh, S) for S in (3, 5, 6, 9, 10, 12)[:3 + 3 * wide]})
        if r == 2:
            M[7] = both(r, M[3], M[4])
            Mh.update({S: both(r, Mh[a], Mh[b]) for S, a, b in ((7, 4, 3), (11, 8, 3), (13, 8, 5), (14, 8, 6), (15, 5, 10))[:1 + 4 * wide]})
        if r == 3:
            terms += [times(r, M[I], F(I, 1), M[I], F(I, 2)) for I in range(1, 8)]
    forms.append((l.R + 1, mix(*[(LN2, x) for x in halves[0]], (1, F(0, 1)), *[(1, x) for x in terms], (-1, {"u": 1}))))
    opening(l.nm, forms[-1][1])
    assert len(forms) == l.nm + 1
    return forms


def lanes(l, k, group, view, squares, forms, t):
    out = []
    for lane in range(5):
        s = H("lane", view, bytes([lane]))
        word = lambda least: next(x for x in iter(lambda: num(s.read(6)) & (1 << 44) - 1, None) if least <= x < P)
        psi, omega = [word(0) for _ in forms], [word(1) for _ in range(l.ns)]
        F = lambda x: sum(p * f.get(x, 0) for p, (_, f) in zip(psi, forms)) % P
        if sum(not square(F(("sq", j))) for j in range(l.nm)) > l.n7:
            psi = [7 * p % P for p in psi]
        g = [F(("sq", j)) for j in range(l.nm)]
        order = [l.ns + j for j in range(l.nm) if not square(g[j])] + list(range(l.ns)) + [l.ns + j for j in range(l.nm) if square(g[j])]
        pl = [order.index(x) for x in range(l.nq)]
        sc = omega + [root(g[j] * pow(l.w[pl[l.ns + j]], -1, P) % P) for j in range(l.nm)]
        C = sum(p * v for p, v in zip(psi, t)) + sum(l.w[pl[x]] * omega[x] ** 2 * squares[x] for x in range(l.ns)) - F("one")
        out.append(dict(pl=pl, sc=sc, C=C, F=[F(x) for x in range(l.nq)], Fu=F("u")))
    return out


def claims(l, k, group, made, df, spare, weights, link):
    u, sp, out = l.a(k, l.nq), lambda lane, i: l.spare(group, lane, i), []
    for lane, x in enumerate(made):
        out += [([(l.a(k, s), x["sc"][s]), (sp(lane, x["pl"][s]), -1)], df[lane][s]) for s in range(l.nq)]
    out += [([(l.mu(k // l.per, j), 1), (u, weights[j])], link[j]) for j in range(4)]
    for lane, x in enumerate(made):
        terms = [(l.a(k, s), -x["F"][s]) for s in range(l.nq)] + [(u, -x["Fu"])]
        terms += [(sp(lane, x["pl"][s]), -2 * l.w[x["pl"][s]] * df[lane][s]) for s in range(l.nq)] + [(sp(lane, l.nq), -1)]
        out.append((terms, spare[5 * group + lane] - x["C"] + sum(l.w[x["pl"][s]] * df[lane][s] ** 2 for s in range(l.nq))))
    return [([(a, f % P) for a, f in terms], v % P) for terms, v in out]


def lines(given):
    name = "slots, of which each layout takes the first"
    a, text, words = [int(x) for x in given[name].split()], lambda x: " ".join(map(str, x)), lambda x: digest(b"".join(le(v, 8) for v in x))
    for n, points, tree in ((13, 128, True), (11, 128, False), (22, 64, True)):
        l, tail, t, forms = Layout(1, 2, 2, n, points, tree), f" {n} {points} {str(tree).lower()}", {}, []
        for k in range(l.coins):
            value = lambda x: 1 if x == "one" else a[l.a(k, l.nq)] if x == "u" else a[l.a(k, l.ns + x[1])] ** 2 if isinstance(x, tuple) else a[l.a(k, x)]
            opening = lambda j, f: t.setdefault((k, j), sum(c * value(x) for x, c in f.items()) % P)
            forms.append(coin(l, [a[l.a(k, s)] ** 2 % P for s in range(l.ns)], opening))
            bits = [a[l.a(k, s)] < P // 2 for s in range(l.ns)]
            count = (bits[:n] + [False]).index(False)
            assert (t[k, l.nm] + value("u") - (FAR if count == n else count * LN2) - COMB[points][sum(b << e for e, b in enumerate(bits[n:]))]) % P == 0
        counts = [l.coins * sum(r == x for x, _ in forms[0]) + 5 * l.groups * (r == 1) for r in range(1, l.R + 2)]
        yield "counts" + tail, f"{[l.ns, l.nm, l.n7, l.used, l.R]} {counts}"
        if n == 22:
            yield name, given[name]
        yield "opened" + tail, text(t[k, j] for k in range(l.coins) for j in range(l.nm + 1))
        spare = [(sum(w * a[l.spare(g, x, i)] ** 2 for i, w in enumerate(l.w)) - a[l.spare(g, x, l.nq)]) % P for g in range(2) for x in range(5)]
        yield "spare sums" + tail, text(spare)
        made = lanes(l, 1, 1, b"\x09" * 64, [a[l.a(1, s)] ** 2 % P for s in range(l.ns)], forms[1], [t[1, j] for j in range(l.nm + 1)])
        df = [[(x["sc"][s] * a[l.a(1, s)] - a[l.spare(1, lane, x["pl"][s])]) % P for s in range(l.nq)] for lane, x in enumerate(made)]
        yield "differences" + tail, words(sum(df, []))
        found = claims(l, 1, 1, made, df, spare, [1, 2, 3, 4], [a[l.mu(1, j)] + (j + 1) * a[l.a(1, l.nq)] for j in range(4)])
        assert all((sum(f * a[x] for x, f in terms) - v) % P == 0 for terms, v in found)
        yield "terms" + tail, words(v for terms, _ in found for pair in terms for v in pair)
        yield "values of lanes" + tail, text(v for _, v in found[-5:])
