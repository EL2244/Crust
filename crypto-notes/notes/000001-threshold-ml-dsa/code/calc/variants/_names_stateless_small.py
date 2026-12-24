"""The checks of proofs/exact-stateless.md under replays, on real seeds in one prime field and on a few products. Each play asks all honest parties on many views."""
import hashlib
from itertools import combinations

F = 2**61 - 1
def H(*a): return int.from_bytes(hashlib.shake_256(repr(a).encode()).digest(16), "little") % F
def prod(xs):
    r = 1
    for x in xs: r = r * x % F
    return r
inv = lambda a: pow(a, -1, F)
def at(pts, x): return sum(v * prod((x - l) * inv(j - l) for l in pts if l != j) for j, v in pts.items()) % F
def fits(pts, d): base = dict(list(pts.items())[:d + 1]); return all(at(base, j) == v % F for j, v in pts.items())
def solve(rows, rhs):
    m = [list(r) + [b] for r, b in zip(rows, rhs)]
    for c in range(len(m)):
        q = next(i for i in range(c, len(m)) if m[i][c] % F); m[c], m[q] = m[q], m[c]; v = inv(m[c][c]); m[c] = [x * v % F for x in m[c]]
        for i in range(len(m)):
            if i != c: m[i] = [(a - m[i][c] * b) % F for a, b in zip(m[i], m[c])]
    return [r[-1] for r in m]


class Wire(dict):
    def __add__(a, b): return Wire({j: (v + (b[j] if isinstance(b, dict) else b)) % F for j, v in a.items()})
    def __mul__(a, b): return Wire({j: v * (b[j] if isinstance(b, dict) else b) % F for j, v in a.items()})
    def __sub__(a, b): return a + (b * -1)
    __radd__, __rmul__ = __add__, __mul__


class World:
    """The first f parties are corrupt. 'want' holds the messages of another world, which this one explains by setting pieces of the hidden seed, each once."""
    def __init__(s, N, f, drop=(), shift=None, want=None):
        s.N, s.f, s.all, s.sets, s.drop = N, f, range(1, N + 1), list(combinations(range(1, N + 1), f)), drop
        s.C, s.over, s.want, s.sent, s.set, s.good = s.sets[0], dict(shift or {}), want, {}, set(), True
    def phi(s, U, x): return prod((x - u) * inv(-u) for u in U)
    def piece(s, U, lab): return (H(U, lab) + (s.over.get(lab, 0) if U == s.C else 0)) % F
    def wire(s, *lab, own=None, has=None): return Wire({j: sum(s.piece(U, lab) * s.phi(U, j) for U in s.sets if j not in U and own not in U and (has is None or has in U)) % F for j in s.all})
    def val(s, w, d=None): return at({j: w[j] for j in list(s.all)[:(d or s.f) + 1]}, 0)
    def fix(s, lab, by):
        if by % F: s.good &= lab not in s.set; s.over[lab] = s.over.get(lab, 0) + by
        s.set.add(lab)
    def show(s, name, pts):
        pts = dict(pts); s.sent[name] = pts
        if s.want is not None: s.good &= s.want.get(name) == pts
        return pts
    def kept(s, view, name, form, delta=0):
        """A kept place: all points, the reply plus an error, and the wire."""
        lab = (0 if "view in masks" in s.drop else view, name)
        msg = lambda: form - s.wire("mask", lab) + sum(s.wire("zero", lab, t) * Wire({j: pow(j, t + 1, F) for j in s.all}) for t in range(s.f))
        if s.want is not None:
            hon = [j for j in s.all if j not in s.C][:s.f + 1]; m = msg()
            c = solve([[pow(j, t, F) for t in range(s.f + 1)] for j in hon], [(m[j] - s.want[view, name][j]) * inv(s.phi(s.C, j)) for j in hon])
            s.fix(("mask", lab), c[0])
            for t in range(s.f): s.fix(("zero", lab, t), -c[t + 1])
        e = (s.val(s.show((view, name), msg()), 2 * s.f) + delta) % F
        return e, s.wire("mask", lab) + e
    def match(s, lab, name, value, slope):      # sets a blind so that a shown value stays
        if s.want is not None and slope % F and name in s.want: s.fix(lab, (s.want[name][0] - value()) * inv(slope))
        return s.show(name, {0: value()})[0]

    def products(s, n, false=None, bits=False):
        s.x = [s.wire("x", i) for i in range(n)]; s.y = [s.wire("y", i) for i in range(n)]
        if bits: s.y = [y - s.val(y) + (H("bit", i) & 1) for i, y in enumerate(s.y)]
        out = [s.kept("g0", i, s.x[i] * s.y[i], int(i == false)) for i in range(n)]
        s.g = H("g0", [e for e, _ in out]); s.rows = [(s.x[i], s.y[i], z) for i, (_, z) in enumerate(out)]
    def claim(s):
        w = [H(s.g, i) for i in range(len(s.rows))]
        return [x * a for (x, _, _), a in zip(s.rows, w)], [y for _, y, _ in s.rows], sum(z * a for (_, _, z), a in zip(s.rows, w))
    def by_all(s):
        X, Y, Z = s.claim(); D = sum(x * y for x, y in zip(X, Y)) - Z
        msg = lambda: D * Wire({j: inv(j) for j in s.all}) + sum(s.wire("all", s.g, t) * Wire({j: pow(j, t, F) for j in s.all}) for t in range(s.f))
        if s.want is not None:
            hon = [j for j in s.all if j not in s.C][:s.f]; m = msg()
            for t, c in enumerate(solve([[pow(j, t, F) for t in range(s.f)] for j in hon], [(m[j] - s.want["all", s.g][j]) * inv(s.phi(s.C, j)) for j in hon])): s.fix(("all", s.g, t), -c)
        return s.show(("all", s.g), msg()), s.val(D, 2 * s.f)
    def folds(s, dG=0, dA=0, dW=0, dv=lambda v: 0, offset=lambda v: 0):
        """One level and the four last steps. Gives who passes and what the adversary reads."""
        X, Y, Z = s.claim(); zero = Z * 0; ends = "ends hidden" in s.drop
        X, Y = X + [s.wire("x0", s.g) if ends else zero], Y + [zero if ends or "y0" in s.drop else s.wire("y0", s.g)]; b = len(X)
        l = lambda m, z, n: prod((z - i) * inv(m - i) for i in range(n) if i != m); ext = lambda v, z: sum(v[m] * l(m, z, b) for m in range(b))
        G = [s.kept(s.g, ("G", m), ext(X, m) * ext(Y, m), dG * (m == 1)) for m in range(1, 2 * b - 1)]; lam = s.wire("factor", s.g)
        A = [s.kept(s.g, ("A", m), lam * X[m], dA * (m == 0)) for m in range(b)]
        g = H(s.g, [e for e, _ in G + A]); z = H(g, "coin"); G = [w for _, w in G]; G = [Z - sum(G[:b - 1])] + G
        Z, X, Y, A = sum(G[m] * l(m, z, 2 * b - 1) for m in range(2 * b - 1)), ext(X, z), ext(Y, z), ext([w for _, w in A], z)
        if ends: return [l(m, z, b) for m in range(b)], s.val(X)
        e, W = s.kept(g, "W", A * Y - lam * Z, dW); g = H(g, e)
        if "W hidden" in s.drop: return {v: s.val(W) == 0 for v in s.all}, s.val(W)
        lab = lambda v: ("target", g, 0 if "a blind for each target" in s.drop else v); seen = {}
        for v in s.C: seen[v] = s.match(lab(v), ("BW", g, v), lambda: s.val(s.wire(*lab(v))) * s.val(W) % F, s.val(W))
        Wv = {v: s.kept(g, ("Wv", v), s.wire(*lab(v)) * W, dv(v))[1] for v in s.all}
        for v in s.C: s.show(("toward", g, v, dv(v)), Wv[v])
        ok = {v: s.val(Wv[v]) == 0 for v in s.all if v not in s.C}; s.show(("pass", g, tuple(dv(v) for v in s.all)), ok)
        return ok, seen, l(0, z, b), [l(m, z, b) for m in range(b)]
    def alone(s, get, lab, x, y, z, read, forge=lambda part, e: e):
        """One product by one prover: a level and the value of X. 'read' gives the prover's value of a wire."""
        X, r = [x, get("x0", lab)], [get("level", lab, m) for m in (1, 2)]; Gm = lambda t: read(X[0] * (1 - t) + X[1] * t) * read(y) * (1 - t) % F
        e = forge("level", [(Gm(m) - read(r[m - 1])) % F for m in (1, 2)]); c = H(lab, tuple(e)); G = [z - r[0] - e[0], r[0] + e[0], r[1] + e[1]]
        Z = sum(G[m] * prod((c - i) * inv(m - i) for i in range(3) if i != m) for m in range(3)); Xc = X[0] * (1 - c) + X[1] * c; o = forge("x", read(Xc))
        return y * ((1 - c) * o) - Z, Xc - o, (tuple(e), o), c
    def dealer(s, d, forge):
        """d enters a, b and ab under masks. The coordinator may change the list. The row joins a check by all, which shows its value."""
        a, b = s.wire("a", own=d), s.wire("b", own=d); mu = s.wire("in", own=d); get = lambda *lab: s.wire(*lab, own=d)
        if s.want is not None:      # explain the true list, part by part
            s.fix(("in",), s.val(a) * s.val(b) - s.val(mu) - s.want["list"][0]); mu = s.wire("in", own=d)
            for lab, part in ((("level", "L", 1), 1), (("level", "L", 2), 2)):
                x0 = get("x0", "L"); e = (s.want["list"][1], s.want["list"][2]); c = H("L", e); s.fix(("x0", "L"), (s.want["list"][3] - s.val(a * (1 - c) + x0 * c)) * inv(c))
                s.fix(lab, s.alone(get, "L", a, b, mu, s.val)[2][0][part - 1] - e[part - 1])
        c0 = (s.val(a) * s.val(b) - s.val(mu)) % F; _, _, (e, o), _ = s.alone(get, "L", a, b, mu + c0, s.val)
        if s.want is not None: s.fix(("veil", c0, tuple(e), o), s.want["list"][4] - s.val(get("veil", c0, tuple(e), o)))
        true, out = s.show("list", dict(enumerate([c0, *e, o, s.val(get("veil", c0, tuple(e), o))]))), []
        for e1, g0 in forge:
            e_ = [(e[0] + e1) % F, e[1]]; one, two, _, c = s.alone(get, "L", a, b, mu + c0, s.val, lambda part, v: e_ if part == "level" else o)
            g0 = (true[4] + g0) % F; t1, t2 = H(c0, e_, o, g0, 1), H(c0, e_, o, g0, 2); R = s.val(one + two * t1 + (get("veil", c0, tuple(e_), o) - g0) * t2); g = H(c0, e_, o, g0)
            shown = R if "row blind" in s.drop else s.match(("blind", g), ("BR", g), lambda: s.val(s.wire("blind", g)) * R % F, R)
            out.append((c, t1, t2, g0, shown))
        return out, o
    def account(s, h, o_shift=0, coef=1, tagged=True, said=None):
        """An account at the point of h for one place x (coef y) - mu + zero, on its message or on the value 'said'. Gives the points that holders send, or None."""
        form = s.wire("x", 0) * s.wire("y", 0) * coef; view = ("view", coef); s.kept(view, "p", form); m = s.sent[view, "p"][h] if said is None else said
        lin = s.wire("mask", (view, "p")) - sum(s.wire("zero", (view, "p"), t) * pow(h, t + 1, F) for t in range(s.f)) + m
        st = (h, m, view if "view in the summary" not in s.drop else 0)
        fixed = (lambda part, v: [1, 2] if part == "level" else o_shift) if o_shift else (lambda part, v: v)
        one, two, proof, c = s.alone(s.wire, st, s.wire("x", 0), s.wire("y", 0) * coef, lin, lambda w: w[h], fixed); th = H(st, proof, "t")
        if not tagged and "tag" not in s.drop: return None
        D = one + two * th; van = lambda: D * 0 if "vanishing mask" in s.drop else s.wire("van", st, proof, has=h)
        if s.want is not None and h in s.C: j = s.N; s.fix(("van", st, proof), (s.want["acct", view, o_shift][j] - (D + van())[j]) * inv(s.phi(s.C, j)))
        return s.show(("acct", view, o_shift), D + van()), c, th
