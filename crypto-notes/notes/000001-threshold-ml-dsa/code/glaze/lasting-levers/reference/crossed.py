"""Section 3 of specs/glaze-lasting-levers.md: units, slots, products, the program with crosses, forms and claims."""
from base import H, P, digest, le, num
from coins import COMB, FAR, HALF, LN2, hat, mix, ones, root, square

up = lambda a, b: -(-a // b)


class Layout:
    def __init__(l, per, blocks, groups, n, points, tree):
        l.n, l.points, l.tree, l.d, l.h, l.per, c = n, points, tree, points.bit_length() - 1, (n + 1) // 2, per, per * blocks
        pairs = [(at + i - 1, at + i) for at, size in ((0, l.h), (l.h, n - l.h)) for i in range(1, size if tree else 2, 2)]
        l.units, wide = [tuple(range(n + 3, n + l.d)), tuple(range(n, n + 3))] + pairs, points == 128
        l.ns, l.nm = n + l.d, (ones(l.h) + ones(n - l.h) if tree else n - 2) + 12 + (11 if wide else 4) - len(pairs) - 6 - 3 * wide
        l.nq, l.n7, l.join = l.ns + l.nm, l.nm // 2, 1 + (l.h - 1).bit_length() if tree else l.h
        l.R, l.w, l.at = max(l.join, 3) - 1, [7] * l.n7 + [1] * (l.nq - l.n7), {}
        slot = lambda y, a: 256 * (4 * (y // 256) + a) + y % 256
        for k in range(c):
            for u, unit in enumerate(l.units):
                z = len(pairs) * k + u - 2
                l.at.update({(k, s): slot(*((u * c + k, a) if u < 2 else (2 * c + z // 2, 2 * (z % 2) + a))) for a, s in enumerate(unit)})
        l.samples = max(4 * up(2 * c + up(len(pairs) * c, 2), 256), up((c + 5 * groups) * (l.nq + 1) + 4 * blocks, 256))
        l.crosses = sorted({(l.at[k, s] // 256, l.at[k, t] // 256) for k in range(c) for u in l.units for s in u for t in u if s < t})
        empty = sorted(set(range(256 * l.samples)) - set(l.at.values()))
        late = [(k, l.nq) for k in range(c)] + [("mu", b, j) for b in range(blocks) for j in range(4)]
        rest = [(k, s) for k in range(c) for s in range(l.nq) if (k, s) not in l.at] + [("sp", g, x, i) for g in range(groups) for x in range(5) for i in range(l.nq + 1)]
        l.at.update([*zip(late, empty[-len(late):]), *zip(rest, empty)])
        l.last = empty[-len(late)] // 256


def coin(l, squares, opening, table=None, far=FAR):
    """The formulas of a coin with their rounds, by those of L7. Unknowns: s for a_s, ("sq", j), ("pr", s, t), n_q for u, and 1.
    The first two units hold the high and the low bits of the index into the comb, or into another table."""
    forms, one, f = [], {"one": 1}, [HALF * pow(root(x), -1, P) % P for x in squares]
    bit = lambda s: {s: f[s], "one": HALF}
    cross = lambda s, t: {"one": HALF * HALF, s: f[s] * HALF, t: f[t] * HALF, ("pr", s, t): f[s] * f[t]}

    def times(r, x, y, x2, y2):
        j = len(forms)
        forms.append((r - 1, mix((1, x), (1, y), (-1, {l.ns + j: 1}))))
        t = opening(j, forms[j][1])
        return mix((HALF, {"one": t * t, l.ns + j: 2 * t, ("sq", j): 1}), (-HALF, x2), (-HALF, y2))

    both = lambda r, x, y: times(r, x, y, x, y)
    halves, (high, low) = [[bit(i) for i in range(l.h)], [bit(i) for i in range(l.h, l.n)]], (1 << len(u) for u in l.units[:2])
    for s, t in l.units[2:]:
        halves[t >= l.h][t - l.h * (t >= l.h)] = cross(s, t)
    sets = lambda u: {0: one, **{1 << e: bit(s) for e, s in enumerate(u)}, **{1 << a | 1 << b: cross(u[a], u[b]) for b in range(len(u)) for a in range(b)}}
    Mh, M, terms = sets(l.units[0]), sets(l.units[1]), []
    g = [i * LN2 for i in range(l.n - l.h)] + [far - l.h * LN2]
    U = lambda e: mix(*[(g[i + 1] ** e - g[i] ** e, x) for i, x in enumerate(halves[1])])
    c = list(zip(*(hat((table or COMB[l.points])[low * h:low * h + low]) for h in range(high))))
    F = lambda I, e: mix(*[(w, Mh[S]) for S, w in enumerate(hat([v**e for v in c[I]]))])
    for r in range(2, l.R + 2):
        for x in halves:
            old = list(x)
            for i in range(1, len(x)):
                if (i >> r - 1 & 1) if l.tree else i == r:
                    x[i] = both(r, old[(i >> r - 1 << r - 1) - 1 if l.tree else i - 1], old[i])
        if r == l.join:
            terms.append(times(r, halves[0][-1], U(1), halves[0][-1], U(2)))
        if r == 2:
            M.update({S: both(r, M[a], M[b]) for S, a, b in ((7, 3, 4),) if S < low})
            Mh.update({S: both(r, Mh[a], Mh[b]) for S, a, b in ((7, 4, 3), (11, 8, 3), (13, 8, 5), (14, 8, 6), (15, 5, 10)) if S < high})
        if r == 3:
            terms += [times(r, M[I], F(I, 1), M[I], F(I, 2)) for I in range(1, low)]
    forms.append((l.R + 1, mix(*[(LN2, x) for x in halves[0]], (1, F(0, 1)), *[(1, x) for x in terms], (-1, {l.nq: 1}))))
    opening(l.nm, forms[-1][1])
    assert len(forms) == l.nm + 1
    return forms


def lanes(l, view, squares, forms, t):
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
        w, c = [l.w[p] for p in pl], {}
        for u in l.units:
            for a, b in ((a, b) for a in u for b in u if a < b):
                c[a, b] = (F(("pr", a, b)) - 2 * sum(w[r] * c[r, a] * c[r, b] for r in u if r < a)) * pow(2 * w[a] * omega[a], -1, P) % P
        on = [w[a] * omega[a] ** 2 + sum(w[r] * x * x for (r, b), x in c.items() if b == a) for a in range(l.ns)]
        form = [[(a, omega[a])] + [(b, x) for (r, b), x in c.items() if r == a] for a in range(l.ns)]
        form += [[(l.ns + j, root(g[j] * pow(w[l.ns + j], -1, P) % P))] for j in range(l.nm)]
        C = sum(p * v for p, v in zip(psi, t)) + sum(x * y for x, y in zip(on, squares)) - F("one")
        out.append(dict(pl=pl, form=form, C=C, F=[F(x) for x in range(l.nq + 1)]))
    return out


def lines(given):
    text, words = lambda x: " ".join(map(str, x)), lambda x: digest(b"".join(le(v, 8) for v in x))
    for n, points, tree in ((13, 128, True), (11, 128, False), (22, 64, True)):
        l, tail, t, forms = Layout(2, 2, 2, n, points, tree), f" {n} {points} {str(tree).lower()}", {}, {}
        a = lambda *name: 1 + ((l.at[name] ** 3 + 7 * l.at[name]) << 20) % (P - 1)
        for k in (2, 3):
            value = lambda x: 1 if x == "one" else a(k, x) if isinstance(x, int) else a(k, l.ns + x[1]) ** 2 if x[0] == "sq" else a(k, x[1]) * a(k, x[2])
            forms[k] = coin(l, [a(k, s) ** 2 % P for s in range(l.ns)], lambda j, f: t.setdefault((k, j), sum(c * value(x) for x, c in f.items()) % P))
            bits = [a(k, s) < P // 2 for s in range(l.ns)]
            count = (bits[:n] + [False]).index(False)
            assert (t[k, l.nm] + a(k, l.nq) - (FAR if count == n else count * LN2) - COMB[points][sum(b << e for e, b in enumerate(bits[n:]))]) % P == 0
        counts = [2 * sum(r == x for x, _ in forms[2]) for r in range(1, l.R + 2)]
        yield "counts" + tail, f"{[l.ns, l.nm, l.n7, l.R, l.samples, l.last]} {counts} {[list(x) for x in l.crosses]}"
        yield "slots of coin 3, of the last mu, the first sp and the last u'" + tail, f"{[l.at[3, s] for s in range(l.nq + 1)]} {[l.at['mu', 1, 3], l.at['sp', 0, 0, 0], l.at['sp', 1, 4, l.nq]]}"
        yield "opened in block 1" + tail, text(t[k, j] for k in (2, 3) for j in range(l.nm + 1))
        spare = [(sum(w * a("sp", g, x, i) ** 2 for i, w in enumerate(l.w)) - a("sp", g, x, l.nq)) % P for g in range(2) for x in range(5)]
        yield "spare sums" + tail, text(spare)
        made = lanes(l, b"\x09" * 64, [a(3, s) ** 2 % P for s in range(l.ns)], forms[3], [t[3, j] for j in range(l.nm + 1)])
        sp = lambda lane, i: ("sp", 1, lane, i)
        df = [[(sum(c * a(3, v) for v, c in f) - a(*sp(lane, p))) % P for f, p in zip(x["form"], x["pl"])] for lane, x in enumerate(made)]
        yield "differences" + tail, words(sum(df, []))
        found = [([(sp(lane, p), -1)] + [((3, v), c) for v, c in f], d) for lane, x in enumerate(made) for f, p, d in zip(x["form"], x["pl"], df[lane])]
        found += [([(("mu", 1, j), 1), ((3, l.nq), j + 1)], a("mu", 1, j) + (j + 1) * a(3, l.nq)) for j in range(4)]
        for lane, x in enumerate(made):
            terms = [((3, s), -f) for s, f in enumerate(x["F"])] + [(sp(lane, p), -2 * l.w[p] * d) for p, d in zip(x["pl"], df[lane])] + [(sp(lane, l.nq), -1)]
            found.append((terms, spare[5 + lane] - x["C"] + sum(l.w[p] * d * d for p, d in zip(x["pl"], df[lane]))))
        assert all((sum(c * a(*v) for v, c in terms) - y) % P == 0 for terms, y in found)
        yield "terms" + tail, words(z for terms, _ in found for v, c in terms for z in (l.at[v], c % P))
        yield "values of lanes" + tail, text(y % P for _, y in found[-5:])
