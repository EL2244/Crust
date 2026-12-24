# The chord from its midpoint: the geometry on a real curve, and the multiplications of one sum from an end and from the midpoint.
from kit import *
from curve import branch
from addprog import *
a, b = -3.0, 1.0; f = lambda x: x**3+a*x+b; pt = lambda x, s=1: (x, s*f(x)**.5); neg = lambda p: (p[0], -p[1])
P1, P2 = pt(-1.8, -1), pt(0.2, 1); lam = (P2[1]-P1[1])/(P2[0]-P1[0]); sx, ry = P1[0]+P2[0], P1[1]+P2[1]
x3 = lam*lam-sx; P3 = (x3, (ry+lam*(2*x3-sx))/2); M = (sx/2, ry/2)
assert abs(P3[1]**2-f(x3)) < 1e-9 and abs(P3[1]-P1[1]-lam*(x3-P1[0])) < 1e-9 and abs(M[1]-P1[1]-lam*(M[0]-P1[0])) < 1e-9
END = Prog('m = e·l   w = W·s   v = W·x1   X = m² − w   Y = [m·(X − v) + C·y1]')
MID = Prog('m = e·l   w = W·s   X = m² − w   N = [m·(2X − w) + C·r]')
for p in (P384, P521):
    c = Curve(p); A, B = c.point(), c.point(); l = c.rnd(); Q = (B[0]-A[0])*l % p; want = c.neg(c.add(A, B))
    env = dict(x1=A[0], y1=A[1], s=A[0]+B[0], r=A[1]+B[1], e=B[1]-A[1], l=l, W=Q*Q, C=Q**3)
    e = END.run(env, p); assert c.back(e['X'], e['Y'], Q, 1) == want
    e = MID.run(env, p); assert c.back(e['X'], e['N'], Q) == want
assert (len(END.ops), len(MID.ops)) == (6, 5)

s = SVG(540, 600, aria="A curve with a chord through P1 and P2 and its third point. The midpoint of P1 and P2 lies on the chord at (s/2, r/2); an orange slope triangle runs from it to the third point, and a grey one from the endpoint P1. Below, the multiplications of one addition as cells: six from the endpoint, among them both W times s and W times x1; five from the midpoint, where W times s is used for both coordinates.")
s.title("Third point of a chord, computed from\nan endpoint or from the midpoint", "$s = x_1 + x_2$, $r = y_1 + y_2$, $x_3 = λ^2 − s$; the midpoint form reuses $W·s$.")
pos = lambda q: (262+q[0]*112, 312-q[1]*74); O = P['orange']; Oc = '#b87e00'
sg = branch(a, b, -9, 2.14, 240)
s.poly([pos(q) for q in sg[0]]+[pos(neg(q)) for q in sg[0]][::-1], color=P['g3'], w=1.4, closed=True)
s.poly([p for p in [pos(q) for q in sg[1]][::-1]+[pos(neg(q)) for q in sg[1]] if p[1] < 450], color=P['g3'], w=1.4)
tri = lambda q, col, w, **k: s.poly([pos(q), pos((P3[0], q[1])), pos(P3)], color=col, w=w, **k)
tri(P1, P['g2'], 1.3, dash="4 3"); tri(M, O, 2.6)
s.line(*pos(P1), *pos(P3), color=P['ink'], w=1.8)
for q in (P1, P2): s.dot(*pos(q), r=4.4, ring=1.5)
s.dot(*pos(M), r=5.2, ring=1.5, color=O); s.circle(*pos(P3), 4.8, fill='white', stroke=P['blue'], sw=2)
lab = lambda q, t, dx, dy, col, an='start', sz=20: s.math(pos(q)[0]+dx, pos(q)[1]+dy, t, size=sz, color=col, anchor=an, bold=True, halo=True)
lab(P1, 'P_1', -8, 22, P['ink'], 'end'); lab(P2, 'P_2', -16, -2, P['ink'], 'end'); lab(P3, '−(P_1 + P_2)', -12, -10, P['blue'], 'end')
lab(M, '(s/2, r/2)', -4, -14, Oc, 'end')
lab(((M[0]+P3[0])/2+.42, M[1]), 'x_3 − s/2', 0, -11, Oc, 'middle', 19); lab(((M[0]+P3[0])/2+.42, P1[1]), 'x_3 − x_1', 0, 21, P['g2'], 'middle', 19)
s.rule(462); cw, gap, x0 = 76, 6, 24
ROWS = [("from an endpoint", END, ['e·l', 'W·s', 'W·x_1', 'm^2', 'm·(…)', 'C·y_1'], 488), ("from the midpoint", MID, ['e·l', 'W·s', None, 'm^2', 'm·(…)', 'C·r'], 548)]
for name, q, cells, y in ROWS:
    mine = q is MID; assert sum(t is not None for t in cells) == len(q.ops)
    s.text(x0, y, name, size=16, bold=True, color=Oc if mine else P['sub']); s.text(516, y, f"{len(q.ops)} multiplications", size=16, bold=True, anchor='end', color=P['ink'] if mine else P['sub'])
    for i, t in enumerate(cells):
        x = x0+i*(cw+gap+1)
        if t is None: s.rect(x+.5, y+8.5, cw-1, 27, stroke=P['line'], dash="3 3"); continue
        s.rect(x, y+8, cw, 28, fill=P['orangeWash'] if t == 'W·s' else P['g6']); s.math(x+cw/2, y+28, t, size=18, anchor='middle')
s.save("03-midpoint")
