# Eight points added in three levels; each level lies over one denominator. The program is run and its multiplications are counted.
from kit import *
import random
p = 2**127 - 1; n = [0]
def mul(u, v): n[0] += 1; return u*v % p
def others(h):
    "Q and the products of the others, in 3m - 5 multiplications"
    if len(h) == 1: return h[0], [1]
    if len(h) == 2: return mul(*h), [h[1], h[0]]
    Q, l = others([mul(h[i], h[i + 1]) for i in range(0, len(h), 2)])
    return Q, [mul(l[i//2], h[i ^ 1]) for i in range(len(h))]
def level(pts):
    "points at scale F -> their sums in pairs, at scale FQ (halving is not counted: the code keeps 2y)"
    h = [(pts[i + 1][0] - pts[i][0]) % p for i in range(0, len(pts), 2)]
    Q, l = others(h); W = mul(Q, Q); C = mul(W, Q); out = []
    for (x1, y1), (x2, y2), li in zip(pts[::2], pts[1::2], l):
        m = mul(y2 - y1, li) if len(h) > 1 else (y2 - y1) % p
        w = mul(W, x1 + x2); X = (mul(m, m) - w) % p; N = (mul(m, 2*X - w) + mul(C, y1 + y2)) % p
        out.append((X, -N*pow(2, -1, p) % p))
    return out, Q
def add(u, v): l = (v[1] - u[1])*pow(v[0] - u[0], -1, p) % p; x = (l*l - u[0] - v[0]) % p; return x, (l*(u[0] - x) - u[1]) % p
a, pts = random.randrange(p), []
while len(pts) < 8:
    x = random.randrange(p); f = (x**3 + a*x + 7) % p; y = pow(f, (p + 1)//4, p)
    if y*y % p == f: pts.append((x, y))
want = pts[0]
for q in pts[1:]: want = add(want, q)
cost, Z, cur = [], None, pts
while len(cur) > 1:
    k = n[0]; cur, Q = level(cur); cost.append(n[0] - k); Z = Q if Z is None else mul(Z, Q)
assert cost == [29, 13, 6] and n[0] == 50 and 6 + 6*11 == 72
assert (cur[0][0] - want[0]*Z**2) % p == 0 and (cur[0][1] - want[1]*Z**3) % p == 0
K, SUB, O, B = P['ink'], P['sub'], P['orange'], P['blue']
s = SVG(540, 520, "A tree of seven sums drawn in four bands. The top band holds eight points at scale 1. They are joined in pairs, whose differences of x are h1 to h4, and the four sums lie in the second band, at scale Q1 = h1 h2 h3 h4. The next two sums lie at scale Q1 Q2 with Q2 = h5 h6, and the last at scale Q1 Q2 h7. Below, bars of multiplications for eight points: tree 50, Jacobian additions 72.")
s.title("Tree of additions over common denominators", "Eight points, seven additions; $h$ is the difference of $x$ in a pair.")
top, dy, bh, xl, w = 92, 78, 34, 24, 322
xs = [xl + 20 + i*(w - 40)/7 for i in range(8)]; hn = 1; dots = []
labels = ("1", "{%s|Q_1}" % O, "Q_1 · {%s|Q_2}" % O, "Q_1 Q_2 · {%s|h_7}" % O)
defs = ("{%s|Q_1 = h_1h_2h_3h_4}" % O, "{%s|Q_2 = h_5h_6}" % O, None)
for r in range(4): s.rect(xl, top + r*dy, 492, bh, fill=P['blueWash'] if r else P['g6'], r=4)
for r in range(4):
    y = top + r*dy
    s.math(xl + w + 14, y + 23, '"scale "' + labels[r], size=18)
    if r < 3:
        nx = [(xs[i] + xs[i + 1])/2 for i in range(0, len(xs), 2)]
        for i, x in enumerate(nx):
            for xx in (xs[2*i], xs[2*i + 1]): s.line(xx, y + bh/2, x, y + dy + bh/2, color=P['g2'], w=1.4)
            s.math(x, y + bh + (17 if r == 0 else 20), "h_%d" % hn, size=17, color=O, anchor="middle", bold=True, halo=True); hn += 1
        if defs[r]: s.math(xl + w + 14, y + bh + 27, defs[r], size=17)
    dots.append((xs, y + bh/2, B if r else K))
    if r < 3: xs = nx
for q, y, col in dots:
    for x in q: s.dot(x, y, color=col, r=5, ring=1.5)
y = top + 3*dy + bh + 20; s.rule(y)
s.text(24, y + 25, "multiplications for eight points", size=15.5, color=SUB)
for i, (nm, v, col) in enumerate((("tree", 50, B), ("Jacobian", 72, P['g3']))):
    yy = y + 38 + 25*i; s.text(24, yy + 14, nm, size=15.5, bold=i == 0)
    for j in range(v): s.rect(104 + 5.2*j, yy, 3.8, 17, fill=col if i or not (29 <= j < 42 or j >= 48) else P['sky'])
    s.text(104 + 5.2*v + 5, yy + 14, str(v), size=15.5, bold=True)
    if not i: s.text(104 + 5.2*v + 30, yy + 14, "= 29 + 13 + 6 + 2", size=14, color=SUB)
s.h = int(y + 38 + 50 + 14)
s.save("00-tree")
