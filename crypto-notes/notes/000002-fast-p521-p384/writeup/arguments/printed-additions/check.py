#!/usr/bin/env python3
"""Runs the programs printed in chapter 3, read from the chapter itself, and recounts the figures that the text derives from them.

1. each program on random points of P-384 and P-521, with its multiplications and reductions;
2. the inputs on which it fails, over all points of a small curve of prime order;
3. trees: the count for every size, three-point additions, and y left unformed;
4. field additions in the four-lane windows of the catalogue.

Usage: python3 check.py > out/check.txt (5 s)."""
import itertools, random, re
from functools import lru_cache
from pathlib import Path
NOTE = Path(__file__).resolve().parents[3]

# ---- the printed programs
class V:                                     # a field element that counts its products
    p = 0; M = S = shared = 0
    def __init__(s, v): s.v = v % V.p
    def __add__(s, o): return V(s.v + o.v)
    def __sub__(s, o): return V(s.v - o.v)
    def __neg__(s): return V(-s.v)
    def __rmul__(s, k): return V(k * s.v)
    def __mul__(s, o): V.M += 1; return V(s.v * o.v)
    def sq(s): V.S += 1; return V(s.v * s.v)
def share(x): V.shared += 1; return x        # [u.v + w.z]: two products, one reduction
def reset(): V.M = V.S = V.shared = 0
def cost(): return f"{V.M}M + {V.S}S = {V.M + V.S}, {V.M + V.S - V.shared} reductions"
def name(t): return t.translate(str.maketrans("₀₁₂₃₄ℓ'", "01234lp"))
def expr(t):
    t = name(t).replace("−", "-").replace("·", "*").replace("[", "share(").replace("]", ")").replace("²", ".sq()")
    t = re.sub(r"(?<![\w.])(\d+)(?=[A-Za-z(])", r"\1*", t)
    return t.replace("sum(", "sum_(")
def blocks():
    text = (NOTE / "writeup/03-addition.md").read_text()
    return {k: b.strip("\n").split("\n") for k, b in re.findall(r"<!-- prog: (\w+) -->\n```\n(.*?)```", text, re.S)}
B = blocks()
@lru_cache(None)
def code(prog):
    out = []
    for line in B[prog]:
        parts = re.split(r"\s{2,}", line.strip())
        for s in parts:
            if " = " in s: l, r = s.split(" = "); out.append(f"{name(l)} = {expr(r)}")
    return compile("\n".join(out), prog, "exec")
class One:                                   # the cofactor 1 costs nothing
    def __rmul__(s, o): return o
def run(prog, **env):
    env = {k: x if isinstance(x, (V, One)) else V(x) for k, x in env.items()}
    env.update(share=share, sum_=sum_); exec(code(prog), env); return env
def sum_(s, e, r, l, W, C):
    if l == 1:
        e_ = run("sum", s=s, e=e, r=r, l=V(1), W=W, C=C); V.M -= 1
    else: e_ = run("sum", s=s, e=e, r=r, l=l, W=W, C=C)
    return e_["X"], e_["N"]

# ---- curves
class Curve:
    def __init__(c, name, p, a, b): c.name, c.p, c.a, c.b = name, p, a % p, b % p
    def add(c, *Ps):
        R = None
        for P in Ps:
            if R is None or P is None: R = R or P; continue
            if R[0] == P[0] and (R[1] + P[1]) % c.p == 0: R = None; continue
            l = (3 * P[0] ** 2 + c.a) * pow(2 * P[1], -1, c.p) if R == P else (P[1] - R[1]) * pow(P[0] - R[0], -1, c.p)
            x = (l * l - R[0] - P[0]) % c.p; R = (x, (l * (R[0] - x) - R[1]) % c.p)
        return R
    def neg(c, P): return P and (P[0], -P[1] % c.p)
    def rand(c):
        while True:
            x = random.randrange(c.p); f = (x ** 3 + c.a * x + c.b) % c.p; y = pow(f, (c.p + 1) // 4, c.p)
            if y * y % c.p == f and y: return x, y
    def points(c): return [(x, y) for x in range(c.p) for y in range(c.p) if (y * y - x ** 3 - c.a * x - c.b) % c.p == 0]
    def at(c, P, F, k=1): return P[0] * F * F % c.p, k * P[1] * F ** 3 % c.p      # (X, k Y) at scale F
    def verdict(c, want, X, N, Z, k=2):      # is (X, N, Z), N = k Y, the point want?
        X, N, Z = X.v, N.v, Z.v % c.p
        if Z == 0: return "O" if want is None and X and (4 * N * N - k * k * 4 * X ** 3) % c.p == 0 else "zero" if X == N == 0 else "bad"
        return "ok" if want and (X, N) == c.at(want, Z, k) else "bad"
P384 = Curve("P-384", 2**384 - 2**128 - 2**96 + 2**32 - 1, -3, 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef)
P521 = Curve("P-521", 2**521 - 1, -3, 0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00)

# ---- each program as a map from points to a verdict
def t_sum(c, F, P, Q, l, two=False, prog="sum"):
    k = 2 if two else 1; (x1, y1), (x2, y2) = c.at(P, F, k), c.at(Q, F, k); q = (x2 - x1) * l
    w = {("sum", False): 1, ("sum", True): 4, ("hsum", True): 2}[prog, two]
    e = run(prog, s=x1 + x2, e=y2 - y1, r=y1 + y2, l=l, W=w * q * q, C=w * q ** 3); want = c.neg(c.add(P, Q))
    return c.verdict(want, e["X"], e["N"], V(k * F * q)) if prog == "sum" else c.verdict(want, e["x"], e["y"], V(2 * F * q), 1)
def t_tree4(c, *P):
    e = run("tree4", **{f"{u}{i + 1}": Q[j] for i, Q in enumerate(P) for j, u in enumerate("xy")})
    return c.verdict(c.add(*P), e["X"], e["N"], e["Z"])
def xyzz(c, want, X, H, ZZ, ZZZ, yl):
    if ZZ.v == 0: return "Z=0"
    return "ok" if want == (X.v * pow(ZZ.v, -1, c.p) % c.p, (H.v * pow(ZZZ.v, -1, c.p) - yl.v) % c.p) else "bad"
def t_start(c, P, Q):
    e = run("runstart", x0=P[0], y0=P[1], x1=Q[0], y1=Q[1]); return xyzz(c, c.add(P, Q), *(e[k] for k in "X H ZZ ZZZ yl".split()))
def t_run(c, Z, yl, R, T):
    X, Y = c.at(R, Z); e = run("run", X=X, H=Y + yl * Z ** 3, ZZ=Z * Z, ZZZ=Z ** 3, yl=yl, x=T[0], y=T[1])
    return xyzz(c, c.add(R, T), *(e[k] for k in "Xp Hp ZZp ZZZp ylp".split()))
def t_handover(c, Z, R, T, O=None):
    X, N = c.at(R, Z, 2) if R else O
    e = run("handover", X=X, N=N, Z=Z if R else 0, x=T[0], y=T[1]); X, N, Z, U, W, F = (e[k].v for k in "Xp Np Zp Up Vp Fp".split())
    assert Z == 0 or (U * W - F + N * N - 3 * X * X - c.a * Z ** 4) % c.p == 0
    return c.verdict(c.add(R, T), e["Xp"], e["Np"], e["Zp"])
def t_column(c, z, R, T, d):
    d0, d1 = T[1][0] - T[0][0], T[3][0] - T[2][0]; F = d0 * d1 * z; X, N = c.at(R, F, -2)
    e = run("column", X=X, N=N, F=F, l0=d1 * z, l1=d0 * z, d0p=d[0], d1p=d[1], **{f"{u}{i}": Q[j] for i, Q in enumerate(T) for j, u in enumerate("xy")})
    assert e["Fp"].v == d[0] * d[1] * e["zp"].v % c.p
    return "Z=0" if e["Fp"].v == 0 else c.verdict(c.add(R, R, *T), e["Xp"], -e["Np"], e["Fp"])
def t_three(c, F, *P):
    e = run("parabola3", **{u + n: c.at(Q, F)[j] for n, Q in zip("ABC", P) for j, u in enumerate("XY")})
    return c.verdict(c.add(*P), e["X"], e["N"], F * e["z"])
def t_dadd(c, F, R, T):
    (X, N), (X1, N1) = c.at(R, F, 2), c.at(T, F, 2); e = run("parabola2", X=X, N=N, X1=X1, N1=N1)
    return c.verdict(c.add(R, R, T), e["Xp"], e["Np"], F * e["E"])

random.seed(1)
print("1. the printed programs on P-384 and P-521")
for c in (P384, P521):
    V.p = c.p; r = lambda: random.randrange(1, c.p); R = c.rand
    tests = [("sum", lambda: t_sum(c, r(), R(), R(), r())), ("sum, inputs 2y", lambda: t_sum(c, r(), R(), R(), r(), True)),
             ("sum, 2y to y", lambda: t_sum(c, r(), R(), R(), r(), True, "hsum")), ("four points", lambda: t_tree4(c, R(), R(), R(), R())),
             ("sequential start", lambda: t_start(c, R(), R())), ("sequential step", lambda: t_run(c, r(), r(), R(), R())),
             ("tangent update", lambda: t_handover(c, r(), R(), R())), ("column", lambda: t_column(c, r(), R(), [R() for _ in range(4)], (r(), r()))),
             ("three points", lambda: t_three(c, r(), R(), R(), R())), ("2R + T", lambda: t_dadd(c, r(), R(), R()))]
    for n, t in tests:
        for _ in range(20): reset(); assert t() == "ok", n
        if c is P521: print(f"   {n:18}{cost()}")
    P = R(); x, y = P; mu = (3 * x * x + c.a) * pow(2, -1, c.p)      # a doubling as a chord, and x - x(2P)
    e = run("sum", s=2 * x, e=2 * mu, r=2 * y, l=1, W=4 * y * y, C=8 * y ** 3); assert c.verdict(c.neg(c.add(P, P)), e["X"], e["N"], V(2 * y)) == "ok"
    assert ((x - c.add(P, P)[0]) * 4 * y * y - (3 * x ** 4 + 6 * c.a * x * x + 12 * c.b * x - c.a ** 2)) % c.p == 0

print("2. every input on y^2 = x^3 - 3x + b of prime order over F_31: result when it is not the finite sum")
c = next(c for c in (Curve("small", 31, -3, b) for b in range(31)) if len(c.points()) + 1 in (23, 29, 31, 37, 41) and (4 * -27 + 27 * c.b ** 2) % 31)
V.p = c.p; pts = c.points(); add, neg = c.add, c.neg
def table(title, k, t, cases):
    seen = {}
    for P in itertools.product(pts, repeat=k):
        key = next((n for n, f in cases if f(*P)), "otherwise"); seen.setdefault(key, set()).add(t(*P))
    assert seen["otherwise"] == {"ok"}, (title, seen)
    print(f"   {title:18}" + "; ".join(f"{n}: {'/'.join(sorted(seen[n]))}" for n, _ in cases))
eq, op = (lambda A, B_: A == B_), (lambda A, B_: A == neg(B_))
table("sum", 2, lambda P, Q: t_sum(c, 5, P, Q, 1), [("P = Q", eq), ("P = -Q", op)])
table("sequential step", 2, lambda P, Q: t_run(c, 5, 7, P, Q), [("R = T", eq), ("R = -T", op)])
table("tangent update", 2, lambda P, Q: t_handover(c, 5, P, Q), [("R = T", eq), ("R = -T", op)])
print("   " + " " * 18 + "R = O stored with N^2 = 4X^3: " + "/".join({t_handover(c, 0, None, T, (s * s, 2 * s ** 3)) for T in pts for s in range(31)})
      + "; stored as (0, 1, 0): " + "/".join({t_handover(c, 0, None, T, (0, 1)) for T in pts}))
table("2R + T", 2, lambda P, Q: t_dadd(c, 5, P, Q), [("T = R", eq), ("T = -2R", lambda R, T: add(R, R, T) is None)])
table("three points", 3, lambda *P: t_three(c, 5, *P), [("two equal", lambda *P: len(set(P)) < 3), ("sum O", lambda *P: add(*P) is None)])
def halves(A): T = next(T for T in pts if T[0] != A[0] and add(A, neg(T))[0] != T[0]); return [T, add(A, neg(T))]
table("column", 3, lambda R, A, B_: t_column(c, 5, R, halves(A) + halves(B_), (2, 3)),
      [("R = +-A", lambda R, A, B_: R[0] == A[0]), ("R = +-B", lambda R, A, B_: R[0] == B_[0]), ("A = B", lambda R, A, B_: A == B_), ("sum O", lambda R, A, B_: add(R, R, A, B_) is None)])

print("3. trees")
def level(m, t, u, first, last):             # m pairs, t blocks of three, u points carried along
    k = m + t; z = 0 if first else 1
    if k == 1: return (6 if m else 12 if last else 13) + 2 * u + z
    return 5 * m + 12 * t + 3 * k - 5 + 2 + 2 * u + z
def plain(n, first=True): return 0 if n == 1 else level(n // 2, 0, n % 2, first, n == 2) + plain(n - n // 2, False)
@lru_cache(None)
def best(n, three, first=True):
    if n == 1: return 0
    return min(level(m, t, n - 2 * m - 3 * t, first, n == 2 * m + 3 * t and m + t == 1) + best(n - m - 2 * t, three, False)
               for t in range(n // 3 + 1 if three else 1) for m in range((n - 3 * t) // 2 + 1) if m + t)
assert [plain(n) for n in (3, 4, 5, 6, 8, 9, 12, 13, 16, 32)] == [15, 20, 31, 37, 50, 63, 83, 92, 112, 238]
assert all(plain(2 ** k) == 8 * (2 ** k - 1) - 2 * k for k in range(1, 11)) and all(plain(n) < 8 * (n - 1) for n in range(2, 1025))
print("   pairs of neighbours: 8(n - 1) - 2k for n = 2^k points, below 8(n - 1) for every n up to 1024")
print("   n, best levels of pairs, with blocks of three: " + ", ".join(f"{n} {best(n, False)} {best(n, True)}" for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 32, 64)))
print("   sizes up to 64 at which blocks of three gain nothing:", [n for n in range(2, 65) if best(n, True) >= best(n, False)])
def prod(xs): return xs[0] if len(xs) == 1 else prod(xs[:-1]) * xs[-1]
def others(h):                               # cofactors and their product, 3m - 5 multiplications
    if len(h) == 1: return [One()], h[0]
    pre = [h[0]]
    for a in h[1:]: pre.append(pre[-1] * a)
    out, suf = [pre[-2]], h[-1]
    for i in range(len(h) - 2, 0, -1): out.append(pre[i - 1] * suf); suf = suf * h[i]
    return [suf] + out[::-1], pre[-1]
V.__mul__, mul = (lambda s, o: s if isinstance(o, One) else mul(s, o)), V.__mul__
def tree(c, P, open_levels):                 # state (X, H, u) with 2Y = H + K u; u is a sum of table values while y is left unformed
    st = [(V(x), V(0), V(2 * y)) for x, y in P]; K = Z = One(); depth = 0
    while len(st) > 1:
        pairs = list(zip(st[::2], st[1::2])); l, Q = others([b[0] - a[0] for a, b in pairs]); W = 4 * Q.sq(); C = W * Q; nxt = []
        depth += 1; keep = depth <= open_levels
        for (a, b), li in zip(pairs, l):
            e = (b[1] - a[1]) + (b[2] - a[2]) * K; m = e * li; w = W * (a[0] + b[0]); X = m.sq() - w; H = m * (w - 2 * X)
            if keep: nxt.append((X, H - C * (a[1] + b[1]) if depth > 1 else H, a[2] + b[2]))
            else: nxt.append((X, V(0), H - C * ((a[1] + b[1]) + (a[2] + b[2]) * K)))
        K = -(C * K) if keep else One(); Z = 2 * (Q * Z); st = nxt
    X, H, u = st[0]; assert c.verdict(c.add(*P), X, H + u * K, Z) == "ok"; return V.M + V.S
V.p = P384.p
for n, k in ((4, 2), (8, 3), (16, 4)):
    P = [P384.rand() for _ in range(n)]; row = []
    for o in range(k + 1): reset(); row.append(tree(P384, P, o))
    print(f"   {n} points with y unformed through 0, 1, .. levels: {row}")

print("4. windows 16R + T in four lanes: rounds, rounds of squarings, price with those at 0.6, multiplications, field additions, small factors")
for f in "win16-add-15r4 win16-add-14r4 win16-add-13r4 win16-add-12r4 win16-sub-12r4 win16-add-13r4-sq6 win16-add-squares-13r4 win16-sub-13r4-sq7".split():
    t = (NOTE / f"formulas/catalogue/lanes/{f}.formula").read_text(); body = t.split("\nprogram")[1].split("\nend")[0].split("\n")[1:]
    rhs = [l.split("#")[0].split("=", 1)[1].strip() for l in body if "=" in l and not l.strip().startswith("ghost")]
    rounds = {}
    for l in body:
        if "#" in l: rounds.setdefault(l.split("#")[1].strip(), []).append(bool(re.fullmatch(r"(\w+'?|\([^()]*\))\^2", l.split("#")[0].split("=")[1].strip())))
    M, S = map(int, re.search(r"cost\s+(\d+)M \+ (\d+)S", t).groups())
    q = sum(all(r) for r in rounds.values())
    print(f"   {f:24}{len(rounds):3}{q:3}{len(rounds) - 0.4 * q:6.1f}{M + S:4}{sum(len(re.findall(r' [-+] ', r)) for r in rhs):4}{sum(len(re.findall(r'(?<![\w^])\d+', r)) for r in rhs):4}")
