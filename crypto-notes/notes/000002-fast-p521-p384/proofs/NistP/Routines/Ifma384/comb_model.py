#!/usr/bin/env python3
"""Writes CombProg.lean and comb.script: the formulas of gen/comb384.go and tree.go, the layout, the tables, and the script that proves them.  Not trusted."""
import json, os, random, re, sys
sys.dont_write_bytecode = True
OUT = HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE + "/../../OverScript", HERE + "/../../../tools-schedule"]
from fractions import Fraction
from overscript import *
from schedule import Builder, Schedule, shape
P, ORDER = 2**384 - 2**128 - 2**96 + 2**32 - 1, 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
CURVE_B = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
G = (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7, 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)
random.seed(1)

def multiple(k):
    def add(p, q):
        if not p or not q: return p or q
        s = (3 * p[0]**2 - 3) * pow(2 * p[1], -1, P) if p == q else (q[1] - p[1]) * pow(q[0] - p[0], -1, P)
        x = (s * s - p[0] - q[0]) % P
        return x, (s * (p[0] - x) - p[1]) % P
    r = None
    for bit in bin(k % ORDER)[2:]: r = add(add(r, r), G if bit == "1" else None)
    return r

class Slp:
    def __init__(s, name, doc, ins):
        s.name, s.doc, s.ins, s.lines, s.outs, s.names = name, doc, list(ins), [], [], []
        s.inputs = [var(i) for i in range(len(s.ins))]
    def __call__(s, e):
        s.lines.append(e)
        return var(len(s.ins) + len(s.lines) - 1)
    def out(s, /, **named):
        for n, e in named.items():
            s.names.append(n)
            s.outs.append((e if e.t[0] == "var" else s(e)).t[1])
        return s
    def run(s, x):
        env = list(x)
        for e in s.lines:
            env.append(e.value(env, P))
        return [env[i] for i in s.outs]
    def lean(s):
        parts = [s.lines[i:i + 64] for i in range(0, len(s.lines), 64)]
        t = "".join(f"def {s.name}.lines{i} : List Expr := [\n  " + ",\n  ".join(e.lean() for e in p) + "]\n\n" for i, p in enumerate(parts))
        return t + f"/-- {s.doc} -/\ndef {s.name} : Slp :=\n  ⟨{len(s.ins)}, " + " ++ ".join(f"{s.name}.lines{i}" for i in range(len(parts))) + f",\n   {s.outs}⟩\n"

def kept(name, **local):
    """a program of Cores/P384Ifma256/Model/Prog.lean"""
    d = json.load(open(HERE + "/../../Cores/P384Ifma256/Model/prog.json"))[name]
    ex = lambda t: E(*[ex(x) if isinstance(x, list) else x for x in t])
    s = Slp(name, "", d["ins"]); s.lines, s.outs, s.local = list(map(ex, d["lines"])), d["out_vars"], {k: var(v) for k, v in local.items()}
    return s
S = dict(joinPre=kept("joinPre"), join7=kept("join7"), join16=kept("join16", X=0, N=1, L=12, H=24, r=25, I=22, X2=3, N2=4, U=16, M=17, h=19, S=23, Q=26, E_=30))

def start(c, d, rest, frame):
    """A script whose sample has unrelated points in the slots of the table lookups of the layout d; the facts about them."""
    looks = [r for r, st in enumerate(d["steps"]) if st[0] == "look"]
    f = frame.value([0] * 2 * len(looks) + rest, P)
    picked = [v for _ in looks for x, y in [multiple(random.randrange(1, ORDER))] for v in (x * f**2 % P, y * f**3 % P)]
    s = Script(c, P, ORDER, -3, CURVE_B, picked + rest, None)
    facts = [s.given(("over", {r: 1}, frame, var(2 * q), 2 * var(2 * q + 1))) for q, r in enumerate(looks)]
    return s, facts, schedule_lins([(st[0], *shape(st)) for st in d["steps"]])[1]

def certified(d):
    """The schedule with its certificate; the side conditions of the public statements are not needed here."""
    return re.sub(r"\ntheorem \S+\.side :.*?decide \+kernel\n", "", Schedule(d).lean() + "\n", flags=re.S)

turned = lambda r, j: (j != 1) != (r == 1)

B = Builder("comb384", "p384", {"kind": "half", "digits": 384}, "Eight tables of six teeth over G/2, two rows, four lanes; trees of affine sums, joined by 4R + T.")
T = [B.table([Fraction(1 << 8 * (6 * m + t), 2) for t in range(6)]) for m in range(8)]
L = [[[B.look(T[m], [f"~{b}" if turned(r, j) else b for b in (8 * (6 * m + t) + r + 2 * j for t in range(6))]) for j in range(4)] for m in range(8)] for r in (0, 1)]
lanes = [B.col(B.tree([L[1][m][j] for m in range(8)]), *[B.neg(B.tree([L[0][m][j] for m in range(h, h + 4)])) for h in (0, 4)]) for j in range(4)]
R = lanes[3]
for j in (2, 1, 0):
    t, e = lanes[j], -1 if j == 1 else 1
    R = B.lin([[4, R], [e, t]], [[[1, R]], [[2, R], [1, t]], [[2, R], [-1, t]], [[4, R], [e, t]]])
d = B.done()

tree, memo, chords = Slp("tree", "Inputs 2q, 2q + 1: x and y of entry q = 32 r + 4 m + j (row r, table m, lane j). Results: x and 2y of the lanes' sums, half their scale in the lanes 0 and 3.", range(128)), {}, []
line = lambda e: e if e.t[0] == "var" else memo[e] if e in memo else memo.setdefault(e, tree(e))
times = lambda a, b: line(line(a) * line(b))
apart = lambda p: p[1][0] - p[0][0]
def chord(a, b, l, q, k, q2, q3):      # a point is (x, n, name)
    w, s = times(a[0] + b[0], q2), times(b[1] - a[1], l)
    X = line(s * s - w); N = line(s * line(2 * X - w) + line(a[1] + b[1]) * q3)
    chords.append((a[2], b[2], k * q if k > 1 else q, s, X, N))
    return X, N, X
def level(p, k, *by):
    n, more = len(p) // 2, lambda x: times(x, by[0]) if by else line(x)
    h = [line(apart(p[2 * i:])) for i in range(n)]
    before = [more(h[0])]
    for x in h[1:]: before.append(times(x, before[-1]))
    q = before[-1]; q2 = times(k * q if k > 1 else q, k * q if k > 1 else q); q3, after, out = times(q2, q), h[-1], [0] * n
    for i in reversed(range(n)):
        if i == n - 1: l = before[n - 2]
        elif i: l, after = times(after, before[i - 1]), times(h[i], after)
        else: l = more(after)
        out[i] = chord(p[2 * i], p[2 * i + 1], l, q, k, q2, q3)
    return out, q
def alone(p, l):
    q = times(apart(p), l); q2 = times(2 * q, 2 * q)
    return chord(p[0], p[1], l, q, 2, q2, times(q2, q))
last, scale = [], []
for j in range(4):
    leaf = [(var(2 * q), var(2 * q + 1), var(2 * q)) for q in range(j, 64, 4)]
    a, f = level(leaf[8:], 1); a, g = level(a, 2); b, h = level(leaf[:8], 1)
    A = alone(a, times(h, times(apart(b), apart(b[2:]))))
    b, g = level(b, 2, times(apart(a), times(f, 2 * g)))
    b, f = level([A, b[0], A, b[1]], 2)
    last.append(b); scale.append(times(apart(b), times(times(h, 2 * g), 2 * f)))
pair = [times(scale[j], scale[j ^ 1]) for j in range(4)]
other = [times(scale[j ^ 1], pair[j ^ 2]) for j in range(4)]
ends = [alone(last[j], other[j]) for j in range(4)]
tree.out(**{f"{n}{j}": e[i] for i, n in enumerate("xn") for j, e in enumerate(ends)}, h0=times(scale[0], other[0]), h3=times(scale[3], other[3]))

c = Chain("chain", "From the 64 entries to X, N = 2y at the scale f, f^2 and f^3 / 2.", 128)
r = c(tree, *map(var, range(128))); at = c.at
x, u = r[:4], r[4:8]
(C, _), (cc, ch) = c(S["joinPre"], r[8]), c(S["joinPre"], r[9])
X, Nn, z, e, steps = x[3], u[3], ONE, ONE, []
for j in (2, 1, 0):
    Hm, UF, e2, z2, rE, F, f, v = c(S["join16"], X, Nn, z, e, C, x[j], u[j], z if j else C)
    steps.append({k: c.at(w) for k, w in S["join16"].local.items()})
    kl, vk, ne, ab = c(S["join7"], Hm, F, v, e2, z2 if j else e2, rE, f, u[j], cc if j else ch)
    X, Nn, z, e, C = UF + vk, kl + ne, z2, e2, ab
    steps[-1].update(X2=c.f(X), N2=c.f(Nn), z2=c.f(z), e2=c.f(e))
c.out(X, Nn, z, C)

s, E_, nz = start(c, d, [], ONE)
for l in nz: s.given(("pnz", l))
fact, todo = {var(2 * q): s.lift(i, x=at(var(2 * q)), n=2 * at(var(2 * q + 1))) for q, i in enumerate(E_)}, list(chords)
while todo:      # the differences first: a scale has those of its neighbours
    now = [k for k in todo if k[0] in fact and k[1] in fact]
    for k in now: s.apart(fact[k[0]], fact[k[1]])
    for a, b, t, sl, X, N in now:
        try: s.nz(at(t))
        except AssertionError: continue
        fact[X] = s.lift(s.add(fact[a], fact[b], at(t), 2 * at(sl), at(X), -at(N)), neg=True, n=at(N)); todo.remove((a, b, t, sl, X, N))
f = 2 * c.f(r[8])
Bj = [s.lift(fact[e[2]], f=f, x=c.f(x[j]), n=c.f(u[j])) for j, e in enumerate(ends)]
R, Z, known = Bj[3], ONE, []
for j, v in zip((2, 1, 0), steps):
    k = dict(rules=known)
    g = s.facts[R][2]
    R = s.lift(R, f=g, x=v["X"], n=v["N"])
    s.nz(g); s.ordinate(R)
    R2 = s.lift(s.double(R, v["N"], 2 * v["L"], v["M"], -v["H"], **k), neg=True, n=v["H"])
    T_ = s.lift(Bj[j], mul(Z, v["N"]), neg=True, f=s.facts[R2][2], x=v["U"], n=-v["S"], **k)
    Q1 = s.add(R2, T_, 2 * v["h"], 2 * v["r"], v["Q"] - mul(v["M"] + v["U"], 4 * v["I"]))
    R3 = s.lift(R2, 2 * v["h"])
    Q2 = s.add(Q1, R3, v["E_"], (s.facts[Q1][4] - s.facts[R3][4]))
    Z = s.new(mul(mul(Z, v["N"]), v["E_"])); g = s.new(mul(f, Z))
    R = s.lower(Q2, 2 * v["h"], g, v["X2"], v["N2"], keep=[v["H"], v["M"], v["U"]])
    if j:
        a, b = s.zero(v["z2"] - Z**2, **k), s.zero(v["e2"] - Z**3, **k)
        known = [(a, s.poly(v["z2"]).popitem()[0]), (b, s.poly(v["e2"]).popitem()[0])]
o = [var(i) for i in c.results]
s.more = [g.t[1]]
s.lift(R, f=g, x=o[0], n=o[1]); s.nz(g); s.zero(o[2] - g**2, **k); s.zero(2 * o[3] - g**3, **k)

rows = [[multiple(sum((1 if t == 5 or i >> t & 1 else -1) << 8 * (6 * m + t) for t in range(6)) * (ORDER + 1) // 2 % ORDER) for i in range(32)] for m in range(8)]
sched = certified(d).split("namespace NistP.Sched\n")[1]
open(OUT + "/comb.script", "w").write(s.text())
open(OUT + "/CombProg.lean", "w").write("-- Generated by comb_model.py. Do not edit.\nimport NistP.Spec.Params\nimport NistP.Scalar.CombWf\nimport NistP.Cores.P384Ifma256.Model.Prog\nimport NistP.Arith.SlpEquiv\n"
    "/-! # [k]G on P-384 in four lanes: layout, formulas and tables -/\nnamespace NistP.Sched\n" + sched + "\nnamespace NistP.Routines.Ifma384.Comb\nopen NistP.P384Ifma256\n\n" + tree.lean() + "\n" + c.lean() +
    "\ndef tables : List (List (Int × Int)) := [\n" + ",\n".join("  [" + ",\n   ".join("(%#x, %#x)" % e for e in t) + "]" for t in rows) + "]\n\nend NistP.Routines.Ifma384.Comb\n")
