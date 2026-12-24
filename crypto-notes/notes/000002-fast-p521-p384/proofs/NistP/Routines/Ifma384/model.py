#!/usr/bin/env python3
"""model.py: TimesProg.lean, TimesSched.lean and the scripts for [k]P on P-384 (gen/columns384.go, times384.go).  Not trusted."""
import json, os, random, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE + "/../../OverScript", HERE + "/../../../tools-schedule"]
from overscript import *
from schedule import Builder, Schedule, shape
P = 2**384 - 2**128 - 2**96 + 2**32 - 1
N = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
B = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
K0 = N - (6 + 6 * 2**96 + 30 * 2**192 + 30 * 2**288)
random.seed(1)


def point():
    while True:
        x = random.randrange(P); y = pow(x**3 - 3 * x + B, (P + 1) // 4, P)
        if (y * y - x**3 + 3 * x - B) % P == 0: return x, y


class Slp:
    def __init__(s, name, doc, n): s.name, s.doc, s.ins, s.lines, s.outs, s.sums = name, doc, list(range(n)), [], [], {}
    def __call__(s, e): s.lines.append(e); return var(len(s.ins) + len(s.lines) - 1)
    def lean(s):
        parts = [s.lines[i:i + 64] for i in range(0, len(s.lines), 64)]
        t = "".join(f"def {s.name}.lines{i} : List Expr := [\n  " + ",\n  ".join(e.lean() for e in p) + "]\n\n" for i, p in enumerate(parts))
        return t + f"/-- {s.doc} -/\ndef {s.name} : Slp :=\n  ⟨{len(s.ins)}, " + " ++ ".join(f"{s.name}.lines{i}" for i in range(len(parts))) + f",\n   {s.outs}⟩\n"


def kept(name, **local):
    """a program of Cores/P384Ifma256/Model/Prog.lean"""
    d = json.load(open(HERE + "/../../Cores/P384Ifma256/Model/prog.json"))[name]
    ex = lambda t: E(*[ex(x) if isinstance(x, list) else x for x in t])
    s = Slp(name, "", len(d["ins"])); s.lines, s.outs, s.local = list(map(ex, d["lines"])), d["out_vars"], {k: var(v) for k, v in local.items()}
    return s
planeDbl, dbl, add = kept("planeDbl", e=4, F=6), kept("dbl", L=6), kept("add", H=7, r=8)


class Four(list):
    """four elements, one in each lane"""
    def __add__(a, b): return Four(x + y for x, y in zip(a, b))
    def __sub__(a, b): return Four(x - y for x, y in zip(a, b))
    def __rmul__(a, n): return Four(x if n == 1 else -x if n == -1 else x * n for x in a)
    def lanes(a, *l): return Four(a[i] for i in l)


class Lanes(Slp):
    def one(m, e):      # a sum gets a line, once
        if e.t[0] == "var" or e.t[0] == "smul" and e.t[2].t[0] == "var": return e
        if e not in m.sums: m.sums[e] = m(e)
        return m.sums[e]
    def mul(m, a, b): return Four(m(mul(m.one(x), m.one(y))) for x, y in zip(a, b))
    def sqr(m, a): return Four(m(x**2) for x in a)
    def sqr_less(m, a, w): return Four(m(x**2 - y) for x, y in zip(a, w))
    def mul_less(m, a, b, w): return Four(m(mul(m.one(x), y) - z) for x, y, z in zip(a, b, w))
    def mul2(m, a, b, c, d): return Four(m(mul(x, m.one(y)) + mul(m.one(z), u)) for x, y, z, u in zip(a, b, c, d))
    def held(m, a): return Four(map(m, a))
    def across(m, own):
        other = own.lanes(1, 0, 3, 2); pair = m.mul(own, other)
        return pair, m.mul(other, pair.lanes(2, 3, 0, 1))


CHORDS = [(A, b, sign, (4 + 8 * A + sign * (1 + 2 * b)) // 2) for A in (0, 1) for b in (0, 1) for sign in (1, -1) if A or sign > 0]


def odd():
    m = Lanes("odd", "P, 3P, .., 15P for four points, from the states (w, t, s, eta) of 2P, 4P and 8P; then half of the scale.", 48)
    w, t, s, eta = ([Four(var(16 * g + 4 * q + j) for j in range(4)) for g in range(3)] for q in range(4))
    r = m.mul(m.mul(w[0] - t[0], w[1] - t[1]), eta[2])
    X, X3, Y, Y3, l = [], [], [], [], []
    for g, by in (0, r), (2, eta[0]):
        w_, t_, s_ = m.mul(w[g], by), m.mul(t[g], by), m.mul(s[g], by)
        b, c = m.mul(4 * t_, w_ + s_), m.mul(4 * t_, w_)
        l.append(w_ + s_ + t_); X3.append(m.sqr_less(l[-1], 2 * b + c))
        X.append(m.held(X3[-1] + 3 * b)); Y.append(m.mul(3 * b, s_)); Y3.append(m.mul(3 * b, w_ - t_))
    ee = m.mul(eta[2], eta[0])
    v = m.mul(4 * s[2], m.mul(6 * ee, m.sqr(ee)))
    K = m.sqr_less(X[1], 2 * m.mul(l[1], Y[1]))
    d = [X[0] - X[1], X[1] - X3[0], X[0] - X3[1], X3[0] - X3[1]]
    p0, p1 = m.mul(d[0], d[1]), m.mul(d[2], d[3])
    D = m.mul(p0, p1)
    half, others = m.across(m.mul(D, K))
    vo = m.mul(v, others)
    F, q0, q1 = m.mul(vo, D), m.mul(3 * vo, p1), m.mul(3 * vo, p0)
    e = [m.mul(q0, d[1]), m.mul(q0, d[0]), m.mul(q1, d[3]), m.mul(q1, d[2])]
    f2 = m.mul(3 * F, F); f3 = m.mul(3 * F, f2)
    x, y = {0: m.mul(X[0], f2), 1: m.mul(X3[0], f2)}, {0: m.mul(Y[0], f3), 1: m.mul(Y3[0], f3)}
    far = m.mul(X[1], f2), m.mul(X3[1], f2)
    for A, b, sign, i in CHORDS:
        slope = m.mul((-1 if i == 3 else 1) * ((Y[1], Y3[1])[A] - sign * (Y[0], Y3[0])[b]), e[2 * A + b])
        x[i] = m.sqr_less(slope, far[A] + x[b]); y[i] = m.mul_less(x[i] - x[b], slope, sign * y[b])
    m.outs = [c[i][j].t[1] for j in range(4) for c in (x, y) for i in range(8)] + [h.t[1] for h in half]
    return m


def columns():
    m = Lanes("columns", "From the 96 picked points and half of their scale to the 24 columns as (x, 2y), the top one first, and their scale.", 196)
    at = lambda v, j, c: Four(var(8 * (4 * v + l) + 2 * j + c) for l in range(4))
    two = lambda a, b: (b[0] - a[0], a[0] + b[0], b[1] - a[1], a[1] + b[1])
    def tree(h):
        up = [h]
        while len(h) > 1:
            h = [m.mul(h[i], h[i + 1]) for i in range(0, len(h) - 1, 2)] + h[len(h) & ~1:]; up.append(h)
        return up
    def opposites(p, up, o, twice):
        q, l = up[-1][0] if o is None else m.mul(up[-1][0], o), [o]
        for row in up[-2::-1]:
            l = [l[j // 2] if j ^ 1 == len(row) else row[j ^ 1] if l[j // 2] is None else m.mul(l[j // 2], row[j ^ 1]) for j in range(len(row))]
        q2 = m.sqr(twice * q); q3 = m.mul(q2, q); out = []
        for (h, x, rise, n), k in zip(p, l):
            w, s = m.mul(x, q2), m.mul(rise, k); X = m.sqr_less(s, w)
            out.append((X, m.mul2(s, 2 * X - w, n, q3)))
        return out
    first = [two(*[(at(i // 2, 2 * (i % 2) + j, 0), at(i // 2, 2 * (i % 2) + j, 1)) for j in (0, 1)]) for i in range(12)]
    up = tree([p[0] for p in first]); sums = opposites(first, up, None, 1)
    second = [two(sums[2 * v], sums[2 * v + 1]) for v in range(6)]
    upper = tree([p[0] for p in second])
    both, others = m.across(m.mul(upper[-1][0], up[-1][0]))
    half = m.mul(Four(map(var, range(192, 196))), both)
    out, Z = opposites(second, upper, others, 2), m(mul(2 * half[0], half[2]))
    m.outs = [out[c // 4][i][c % 4].t[1] for c in range(23, -1, -1) for i in (0, 1)] + [Z.t[1]]
    return m


def begin():
    m = Slp("begin", "The state of the top column, from the scale, x and 2y.", 3)
    u = m(var(0)**2); m.outs = [1, 2] + [m(e).t[1] for e in (ONE, var(1) - u, 3 * (var(1) + u), lift(0))]
    return m


# ---- scripts
def level(s, pairs, among, **k):
    for i, j in pairs: s.apart(i, j)
    return [s.add(i, j, among=among, **k) for i, j in pairs]


def on_plane(s, point, state, K, A=None, **k):
    w, t, u, eta = state; l = u + w + t
    X, n = 3 * (l**2 + 4 * (u * t)), 216 * (u * t * (u + w))
    slope, scale = s.numer(K, X) - n * (6 * l), 216 * (eta**3 * u) - K**3
    if A is None: return [s.given(f) for f in (("over", point, K, X, n), ("nz", K), ("zero", slope), ("zero", scale))]
    return s.lift(A, k.pop("t"), f=K, x=X, n=n, **k), s.nz(K), s.zero(slope, **k), s.zero(scale, **k)


def twice(s, state, K, facts):
    (w, t, u, eta), (A, _, slope, _) = state, facts
    l, k = u + w + t, dict(keep=state + [K])
    two = s.double(A, ONE, 6 * l, 3 * (l**2 - 8 * (u * t)), 216 * (u * t**2), rules=[(slope, 4 * [K.t[1]])], **k)
    return two, lambda: s.add(A, two, ONE, 6 * (u + w - t), 3 * (l**2 + 4 * (u * t)) - 36 * (t * (w + u)), 216 * (t * (w + u) * (w - t)), **k)


def plane_step(s, state, K, facts, two, e, F, new):
    (w, t, u, eta), k = state, dict(keep=state + [K])
    four = s.double(two, ONE, 6 * (u - w - t), s.facts[two][3] - 36 * (u * e), 216 * (u * F), rules=[(two + 1, 4 * [K.t[1]])], **k)
    s.nz(e, (1, [s.apart(two, four)]), 36 * u, **k)
    s.nz(F, (1, [s.ordinate(four)]), 216 * u, **k)
    K2 = s.new(K * e * F)
    return K2, on_plane(s, None, new, K2, two, t=e * F, rules=[(two + 1, 4 * [K.t[1]]), (facts[3], 3 * [K.t[1]])], **k)


def sample():
    """a state and its scale"""
    x, y = point(); M, q = 3 * x * x - 3, 4 * y * y; D = 3 * x * q - M * M; n = 2 * M * D - q * q
    return [v % P for v in (2 * M * D * n - n * n - D**3, n * n, D**3, 2 * y * n, 12 * y * n * D)]


def lanes(table):
    c = Chain("lanesChain", "Two doublings of each of four states, and the table; every fifth input is not read.", 20)
    states, local = [[[var(5 * j + q) for q in range(4)]] for j in range(4)], [[] for _ in range(4)]
    for j in range(4):
        for _ in range(2):
            states[j].append(c(planeDbl, *states[j][-1])); local[j].append([c.at(planeDbl.local[n]) for n in "eF"])
    since = c.n + len(c.lines)
    r = c(table, *[states[j][g][q] for g in range(3) for q in range(4) for j in range(4)])
    among = range(since, c.n + len(c.lines)); c.out(*r)
    s = Script(c, P, N, -3, B, [v for _ in range(4) for v in sample()], None)
    given = [on_plane(s, {j: 1}, states[j][0], var(5 * j + 4)) for j in range(4)]
    for j in range(4): s.given(("pnz", {j: 1}))
    found = []
    for j in range(4):
        first, second, third = ([c.f(v) for v in st] for st in states[j]); K = var(5 * j + 4)
        two, three = twice(s, first, K, given[j])
        P1, P3 = given[j][0], three()
        K1, facts = plane_step(s, first, K, given[j], two, *local[j][0], second)
        K2, facts = plane_step(s, second, K1, facts, twice(s, second, K1, facts)[0], *local[j][1], third)
        (P4, _, slope, scale), P12 = facts, twice(s, third, K2, facts)[1]()
        s.nz(first[3], (1, 3 * [s.nz(K)]), 216 * (first[3]**2 * first[2]), cof_=[(ONE, given[j][3])])
        Z = s.new(K2 * first[3]); s.nz(Z)
        t = s.find(s.val(Z) * pow(s.val(K), -1, P) % P)
        P1, P3, P4, P12 = s.lift(P1, t, f=Z), s.lift(P3, t, f=Z), s.lift(P4, first[3], f=Z), s.lift(P12, first[3], f=Z)
        k = dict(rules=[(scale, 3 * [third[3].t[1]] + [third[2].t[1]]), (slope, 4 * [K2.t[1]])], keep=third + [K2, first[3]])
        Kv, vv = s.find(s.val(Z)**4 * pow(9, -1, P) % P), s.find(s.val(Z)**3 * pow(9, -1, P) % P)
        s.nz(Kv, (1, 4 * [s.nz(Z)]), lift(9), **k)
        ratio = s.zero(Z * vv - Kv, **k)
        for a, b in (P1, P4), (P4, P3), (P1, P12), (P3, P12): s.apart(a, b)
        found.append((Z, vv, ratio, P1, P3, P4, P12))
    o = [var(i) for i in c.results]
    Zc = s.new(o[64] * o[66]); s.nz(Zc)
    for j, (Z, vv, ratio, *points) in enumerate(found):
        F = s.find(s.val(Zc) * pow(s.val(Z), -1, P) % P)
        frame = s.zero(Zc - Z * F, rules=[(ratio, [Z.t[1], vv.t[1]])], keep=[Z, vv])
        P1, P3, P4, P12 = (s.lift(q, F, f=Zc, rules=[(frame, [Zc.t[1]])]) for q in points)
        entries = {0: P1, 1: P3}
        for A, b, sign, i in CHORDS:
            q = (P1, P3)[b]; entries[i] = s.add((P4, P12)[A], q if sign > 0 else s.lift(q, neg=True), f=Zc, among=among)
        for q in range(8): s.lift(entries[q], f=o[64] * o[66], x=o[16 * j + q], n=2 * o[16 * j + 8 + q])
    s.nz(o[64] * o[66]); s.zero(o[64] - o[65]); s.zero(o[66] - o[67])
    return c, s.text()


def schedule():
    S = Builder("times384", "p384", {"kind": "odd", "digits": 384}, "Four parts of 96 bits, 24 columns of four bits; each addition of the chain changes the sign.", exceptions=[K0])
    T = [S.table([1 << 96 * j + t for t in range(4)]) for j in range(4)]
    E_ = [[S.look(T[j], [f"~{b}" if c % 2 == 0 or c == 23 else b for b in range(96 * j + 4 * c, 96 * j + 4 * c + 4)]) for j in range(4)] for c in range(24)]
    C = [S.tree(e) for e in E_]
    A = C[23]
    for c in range(22, -1, -1): A = S.neg(S.add(S.dbl(S.dbl(S.dbl(S.dbl(A)))), C[c]))
    return S.done()


def chain(cols, start):
    d = schedule()
    c = Chain("lineChain", "From the 96 picked points (number 4 c + j: column c, part j) and half of their scale to both ends and the scale.", 196)
    r = c(cols, *map(var, range(196)))
    among, Zc, steps = range(196, c.n + len(c.lines)), r[48], []
    state = first_state = c(start, Zc, r[0], r[1])
    def step(f, state, col=None):
        new = c(f, *(state if col is None else state[:3] + r[2 * col:2 * col + 2]))
        steps.append((f, col, [c.f(v) for v in state], [c.f(v) for v in new], {k: c.at(w) for k, w in f.local.items()}))
        return new
    for col in range(1, 24):
        for _ in range(4): state = step(dbl, state)
        if col < 23: state = step(add, state, col)
    twin, last = step(dbl, state), step(add, state, 23)
    c.out(*last[:3], *twin[:3], Zc)
    o, texts = [var(i) for i in c.results], []
    for special in (0, 1):
        d1 = dict(d, steps=d["steps"][:-2] + [["dbl", d["steps"][-2][1]], d["steps"][-1]]) if special else d
        b0, b2 = random.randrange(P), random.randrange(P)
        looks, f0 = [i for i, st in enumerate(d1["steps"]) if st[0] == "look"], b0 * b2
        s = Script(c, P, N, -3, B, [v for _ in looks for x, y in [point()] for v in (x * f0**2 % P, y * f0**3 % P)] + [b0, b0, b2, b2], None)
        E_ = [s.given(("over", {i: 1}, var(192) * var(194), var(2 * q), 2 * var(2 * q + 1))) for q, i in enumerate(looks)]
        f = s.given(("nz", var(192) * var(194)))
        k = dict(rules=[(s.given(("zero", var(192) - var(193))), [193]), (s.given(("zero", var(194) - var(195))), [195])])
        for l in schedule_lins([(st[0], *shape(st)) for st in d1["steps"]])[1]: s.given(("pnz", l))
        for a, b in (192, 194), (194, 192): s.nz(var(a), (1, [f]), var(b), **k)
        one = [s.lift(q, neg=True) for q in level(s, [(E_[q], E_[q + 1]) for q in range(0, 96, 2)], among)]
        Z = c.f(Zc)
        two = level(s, [(one[q], one[q + 1]) for q in range(0, 48, 2)], among, f=Z, **k)
        two = [s.lift(q, neg=True, f=Z, x=c.f(r[46 - 2 * i]), n=c.f(r[47 - 2 * i])) for i, q in enumerate(two)][::-1]
        X, n, Z1, f1, f2, f3 = map(c.f, first_state)
        g = s.new(Z * Z1)
        R = s.lift(two[0], Z1, f=g, x=X, n=n)
        slope = s.zero(s.numer(g, X) - 2 * (f1 * f2 + f3 * n))
        for f_, col, old, new, v in steps[:-2] + [steps[-1 - special]]:
            g2 = s.new(Z * new[2]); s.nz(g)
            if f_ is dbl:
                s.ordinate(R); s.nz(new[2])
                q = s.double(R, old[1], 2 * v["L"], new[0], -new[1], g2, rules=[(slope, 4 * [g.t[1]])])
            else:
                T = s.lift(two[col], old[2], f=g); s.apart(R, T); s.nz(new[2])
                q = s.add(R, T, 2 * v["H"], 2 * v["r"], new[0], -new[1], g2)
            R, g = s.lift(q, neg=True, n=new[1]), g2
            slope = s.zero(s.numer(g, new[0]) - 2 * (new[3] * new[4] + new[5] * new[1]), cof=[(ONE, q + 1)])
        X, n, Z1 = o[3 * special:3 * special + 3]
        s.lift(R, f=Z1 * o[6], x=X, n=n)
        s.nz(Z1 * o[6], (1, [s.nz(g)]))
        texts.append(s.text())
    return c, texts, re.sub(r"\ntheorem \S+\.side :.*?decide \+kernel\n", "", Schedule(d).lean().replace("tools-schedule/schedule.py", "model.py").replace("the base point", "P") + "\n", flags=re.S)      # TimesSound treats K0 itself


if __name__ == "__main__":
    put = lambda f, t: open(HERE + "/" + f, "w").write(t)
    table, cols, start = odd(), columns(), begin()
    a, text = lanes(table); put("odd.script", text)
    b, texts, sched = chain(cols, start); put("line.script", texts[0]); put("twin.script", texts[1]); put("TimesSched.lean", sched)
    put("TimesProg.lean", "import NistP.Cores.P384Ifma256.Model.Prog\nimport NistP.Arith.SlpEquiv\n/-! Generated by model.py. Do not edit. -/\nnamespace NistP.Routines.Ifma384\nopen P384Ifma256\n\n" +
        "\n".join(x.lean() for x in (table, cols, start, a, b)) + "\nend NistP.Routines.Ifma384\n")
