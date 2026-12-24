# 2R + A + B = (R + A) + (R + B): the three chords on a real curve, and the multiplications of a column of four entries both ways.
from kit import *
from curve import branch
from addprog import *
a, b = -3.0, 1.0; f = lambda x: x**3+a*x+b; pt = lambda x, s=1: (x, s*f(x)**.5); neg = lambda p: (p[0], -p[1])
def third(p, q): l = (q[1]-p[1])/(q[0]-p[0]) if p != q else (3*p[0]**2+a)/(2*p[1]); x = l*l-p[0]-q[0]; return (x, p[1]+l*(x-p[0]))
def curve(s, pos, xm):
    sg = branch(a, b, -9, xm, 240)
    s.poly([pos(q) for q in sg[0]]+[pos(neg(q)) for q in sg[0]][::-1], color=P['g2'], w=1.4, closed=True)
    s.poly([pos(q) for q in sg[1]][::-1]+[pos(neg(q)) for q in sg[1]], color=P['g2'], w=1.4)
def chord(s, pos, p, q, **k): e = sorted([p, q, third(p, q)]); s.line(*pos(e[0]), *pos(e[2]), **k)
ring = lambda s, xy, col=P['blue']: s.circle(*xy, 4.6, fill='white', stroke=col, sw=2)
R, A, B = pt(-.55), pt(2.14, -1), pt(-1.56); U, V = third(R, A), third(R, B); W = third(U, V); D = third(R, R)
t = neg(third(neg(third(neg(D), A)), B)); assert abs(t[0]-W[0])+abs(t[1]-W[1]) < 1e-9      # W = (2R + A) + B
SUM = {'sum': ('s e r l W C'.split(), ['x', 'n'], Prog('m = e·l   w = W·s   x = m² − w   n = [m·(2x − w) + C·r]'))}
COL = [('W = F²   C = W·F', 'XA, NA = sum(x0 + x1, y1 − y0, y0 + y1, l0, W, C)', 'XB, NB = sum(x2 + x3, y3 − y2, y2 + y3, l1, W, C)'),
       ('h0 = XA − X   h1 = XB − X   Q = h0·h1   W = 4Q²   C = W·Q', 'XU, NU = sum(X + XA, NA − N, N + NA, h1, W, C)', 'XV, NV = sum(X + XB, NB − N, N + NB, h0, W, C)'),
       ("h = XV − XU   g = d0'·d1'   k = h·g   W = 4k²   C = W·k", "X', N' = sum(XU + XV, NV − NU, NU + NV, g, W, C)"),
       ("z = 4F·Q·h   l0' = d1'·z   l1' = d0'·z   F' = d0'·l0'",)]
step = lambda i, y: f"U = x{i}·ZZ   r = {y}·ZZZ − H   h = U − X   I = h²   J = h·I   V = U·I   X = r² − 2V + J   H = r·(V − X)   ZZ = ZZ·I   ZZZ = ZZZ·J"
CH = ['Y = H − yl·ZZZ   N = 2Y   g = N²   k = N·g   S = X·g   M = 3(X − ZZ)·(X + ZZ)   X = M² − 2S   H = [M·(S − X) − k·Y]   ZZ = g·ZZ   ZZZ = k·ZZZ',
      step(0, 'y0')]+[step(i, f'(y{i} + y{i-1})') for i in (1, 2, 3)]
c = Curve(P384, -3); p = c.p; T = [c.point() for _ in range(5)]; want = c.add(T[4], T[4], *T[:4]); ent = {k+str(i): T[i][j] for i in range(4) for j, k in enumerate('xy')}
z = c.rnd(); d0, d1 = ent['x1']-ent['x0'], ent['x3']-ent['x2']; F = d0*d1*z % p; X, N = c.over(T[4], F)
env = dict(ent, X=X, N=-N, F=F, l0=d1*z, l1=d0*z); env["d0'"], env["d1'"] = c.rnd(), c.rnd(); col = []
for lv in COL:
    row = []
    for t in lv: q = Prog(t, SUM); env = q.run(env, p); row.append(len(q.ops))
    col.append(row)
assert c.back(env["X'"], -env["N'"], env["F'"]) == want and col == [[2, 5, 5], [3, 5, 5], [4, 5], [5]]
X, Y = c.over(T[4], z, 1); yl = c.rnd(); env = dict(ent, X=X, ZZ=z*z, ZZZ=z**3, yl=yl, H=Y+yl*z**3); ch = []
for t in CH: q = Prog(t); env = q.run(env, p); ch.append(len(q.ops))
assert (env['X']*pow(env['ZZ'], -1, p) % p, (env['H']*pow(env['ZZZ'], -1, p)-ent['y3']) % p) == want and ch == [10, 9, 9, 9, 9]

s = SVG(540, 720, aria="Top: a curve with a point R. One chord runs from R through A, another through B; their third points are minus R plus A and minus R plus B. The chord through these two meets the curve in 2R + A + B. The tangent at R, dashed, is not used. Bottom: multiplications for a column of four table entries. A doubling and four sequential additions take 10, 9, 9, 9 and 9, 46 in total. Three levels of additions take 12, 13 and 9, and 5 for the next denominator, 39 in total.")
s.title("Doubling as two sums\nin a column of four table entries", "$2R + A + B = (R + A) + (R + B)$. Below: multiplications, one per cell.")
pos = lambda q: (262+q[0]*100, 300-q[1]*78); Vm = P['vermil']
curve(s, pos, 2.2)
s.line(*pos(R), *pos(D), color=P['faint'], w=1.2, dash="4 3"); s.dot(*pos(D), r=3.2, ring=1.5, color=P['faint'])
chord(s, pos, U, V, color=P['blue'], w=1.8); chord(s, pos, R, A, color=Vm, w=1.8); chord(s, pos, R, B, color=Vm, w=1.8)
for q in (A, B): s.dot(*pos(q), r=4.2, ring=1.5)
s.dot(*pos(R), r=5, ring=1.5, color=Vm)
for q in (U, V, W): ring(s, pos(q))
lab = lambda q, t, dx, dy, col, an='start': s.math(pos(q)[0]+dx, pos(q)[1]+dy, t, size=20, color=col, anchor=an, bold=True, halo=True)
lab(R, 'R', 2, -14, Vm, 'middle'); lab(A, 'A', -12, 16, P['ink'], 'end'); lab(B, 'B', -12, -6, P['ink'], 'end')
lab(U, '−(R + A)', -14, 4, P['blue'], 'end'); lab(V, '−(R + B)', -14, -10, P['blue'], 'end'); lab(W, '2R + A + B', -74, 50, P['blue']); s.line(pos(W)[0]-3, pos(W)[1]+7, pos(W)[0]-12, pos(W)[1]+31, color=P['blue'], w=1); lab(D, '−2R', 12, 6, P['faint'])
s.rule(500); q = 10.5; y0 = 560; dy = 27; Oc = '#b87e00'
s.text(24, 532, "double, then add", size=16, bold=True, color=P['sub']); s.text(238, 532, "three levels of additions", size=16, bold=True)
cells = lambda x, y, n, col: [s.rect(x+i*q, y, q-2, 16, fill=col) for i in range(n)]
for r, (n, t) in enumerate(zip(ch, ('2R', '+ T_0', '+ T_1', '+ T_2', '+ T_3'))):
    s.math(24, y0+r*dy+14, t, size=18, color=P['sub']); cells(74, y0+r*dy, n, P['g3'])
for r, (row, t) in enumerate(zip(col, ('A, B', 'R + A, R + B', '2R + A + B', '"next denominator"'))):
    s.math(238, y0+r*dy+14, t, size=18)
    cells(516-row[0]*q+2, y0+r*dy, row[0], P['orange'])
    for k, n in enumerate(row[1:]): cells(350+k*(5*q+6), y0+r*dy, n, P['g2'])
s.text(200, 532, str(sum(ch)), size=20, bold=True, color=P['sub'], anchor="end"); s.text(516, 532, str(sum(map(sum, col))), size=20, bold=True, anchor="end")
s.text(516, y0+4*dy+14, "common denominators", size=15.5, color=Oc, bold=True, anchor="end")
s.line(219, 516, 219, y0+5*dy-8, color=P['rule'])
s.save("03-column")
