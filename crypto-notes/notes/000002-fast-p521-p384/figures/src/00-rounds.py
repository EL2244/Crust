# Four doublings laid out in four lanes. Each program is run against the group law, and its rounds are checked for independence.
from kit import *
import random
p = 2**127 - 1
def run(rounds, env):
    for prods, sums in rounds:
        new = {n: eval(u, {}, env)*eval(v, {}, env) % p for n, u, v in prods}      # a round reads only earlier values
        env.update(new)
        for n, e in sums: env[n] = eval(e, {}, env) % p
    return env
EDW = [([("a","X","X"),("b","Y","Y"),("c","Z","Z"),("d","X+Y","X+Y")], [("E","d-a-b"),("G","b-a"),("F","G-2*c"),("H","-a-b")]),
       ([("X1","E","F"),("Y1","G","H"),("Z1","F","G"),("T1","E","H")], [])]
JAC = [([("g","Y","Y"),("mm","m","m"),("s","Y+Z","Y+Z")], [("Z1","s-g-d")]),
       ([("gg","g","g"),("be","X","g"),("d1","Z1","Z1")], [("X1","mm-8*be"),("D","4*be-X1")]),
       ([("u","m","D"),("m1","3*(X1-d1)","X1+d1")], [("Y1","u-8*gg")])]
TAN = [([("g","N","N"),("k","K","N"),("z","N","Z")], [("L","E+k")]),
       ([("A","L","L"),("v","g","X")], [("D","A-3*v"),("X1","A-2*v")]),
       ([("E1","D","D"),("c","L-D-g","L-D+g")], [("N1","A+E1-c"),("Z1","-z")])]
PLA = [([("e2","e","e"),("G","s","e"),("u","w","w"),("t2","t","t")], [("F","G-u")]),
       ([("s1","e2","G"),("h1","h","F"),("t1","F","F"),("H","t2","F")], [("w1","H-s1"),("e1","w1-t1")])]
inv = lambda v: pow(v, -1, p)
def dbl(x, y, a): l = (3*x*x + a)*inv(2*y) % p; x1 = (l*l - 2*x) % p; return x1, (l*(x - x1) - y) % p, l
for _ in range(20):
    x, y, a, z, k = (random.randrange(1, p) for _ in range(5))
    r = run(EDW, dict(X=x*z % p, Y=y*z % p, Z=z))                                   # -x^2 + y^2 = 1 + d x^2 y^2
    assert r["X1"]*inv(r["Z1"]) % p == 2*x*y*inv(y*y - x*x) % p and r["Y1"]*inv(r["Z1"]) % p == (x*x + y*y)*inv(2 + x*x - y*y) % p
    x1, y1, _l = dbl(x, y, -3); X, Y = x*z*z % p, y*z**3 % p
    r = run(JAC, dict(X=X, Y=Y, Z=z, d=z*z, m=3*(X - z*z)*(X + z*z)))
    assert (r["X1"] - x1*r["Z1"]**2) % p == 0 and (r["Y1"] - y1*r["Z1"]**3) % p == 0
    x1, y1, l0 = dbl(x, y, a); L = (3*X*X + a*z**4) % p
    r = run(TAN, dict(X=X, N=2*Y, Z=z, K=k, E=L - k*2*Y))
    assert (r["X1"] - x1*r["Z1"]**2) % p == 0 and (r["N1"] - 2*y1*r["Z1"]**3) % p == 0
    assert (r["E1"] + r["L"]*r["N1"] - (3*x1*x1 + a)*r["Z1"]**4) % p == 0
    x2, y2, l1 = dbl(x1, y1, a); x3, _y, l2 = dbl(x2, y2, a)
    st = lambda u, v, w, s: (s % p, (u - v)*inv(s) % p, (v - w)*inv(s) % p)
    s0, t0, e0 = st(x, x1, x2, l0 + l1); s1, t1, e1 = st(x1, x2, x3, l1 + l2)
    r = run(PLA, dict(s=s0, t=t0, e=e0, w=t0 + e0, h=1)); c = e0*r["F"]
    assert all((r[n] - c*v) % p == 0 for n, v in (("s1", s1), ("t1", t1), ("e1", e1)))
K, SUB, V, B = P['ink'], P['sub'], P['vermil'], P['blue']
s = SVG(540, 400, "Four grids of four lanes, with one row per round and one cell per multiplication. An Edwards doubling fills two rows. The standard Jacobian doubling has eight multiplications in three rows, with four cells empty. The doubling in tangent coordinates has seven multiplications in three rows. The doubling in the slope plane fills two rows.")
s.title("Doubling formulas scheduled in four lanes", "Each row is a round; M is a multiplication, S a squaring.")
cw, ch, gap, top = 27, 30, 20, 160
for i, (prog, name, ours) in enumerate(((EDW, "Edwards", 0), (JAC, "standard\nJacobian", 0), (TAN, "tangent\ncoordinates", 1), (PLA, "slope\nplane", 1))):
    x0 = 24 + i*(4*cw + gap); col = B if ours else K
    s.text(x0, top - (30 if "\n" in name else 11), name, size=15.5, bold=True, color=col, lh=1.2)
    for r, (prods, _) in enumerate(prog):
        for l in range(4):
            xx, yy = x0 + l*cw, top + r*ch
            if l < len(prods):
                s.rect(xx, yy, cw - 2, ch - 2, fill=P['blueWash'] if ours else P['g5'])
                s.text(xx + cw/2 - 1, yy + 19, "S" if prods[l][1] == prods[l][2] else "M", size=14, anchor="middle", color=col)
            else: s.rect(xx + 1, yy + 1, cw - 4, ch - 4, stroke=V, sw=1.2, dash="3 2")
    n = sum(len(q) for q, _ in prog); y = top + 3*ch + 24
    s.text(x0, y, f"{n} mult.", size=15.5, bold=n == 7, color=col if n == 7 else SUB)
    s.text(x0, y + 21, f"{len(prog)} rounds", size=15.5, bold=len(prog) == 2, color=col if len(prog) == 2 else SUB)
yb = top - 56
s.line(24 + (4*cw + gap), yb, 24 + 3*(4*cw + gap) + 4*cw - 2, yb, color=P['outline'], w=1)
s.text(24 + 3*(4*cw + gap) + 4*cw - 2, yb - 7, "curves of prime order; blue: this note", size=14, color=SUB, anchor="end")
s.line(24, yb, 24 + 4*cw - 2, yb, color=P['outline'], w=1); s.text(24, yb - 7, "Curve25519", size=14, color=SUB)
s.h = top + 3*ch + 66
s.save("00-rounds")
