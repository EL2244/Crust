# A tree of eight points. Every chord is computed on a real curve; each level is drawn on the isomorphic curve of its denominator.
from kit import *
from curve import branch
from addprog import *
import math
a, b = -3.0, 1.0; f = lambda x: x**3+a*x+b
def third(p, q): l = (q[1]-p[1])/(q[0]-p[0]); x = l*l-p[0]-q[0]; return (x, p[1]+l*(x-p[0]))
P0 = [(x, s*f(x)**.5) for x, s in [(-1.59,-1),(1.72,1),(-.95,-1),(.22,-1),(.31,1),(1.86,1),(-1.5,1),(2.1,-1)]]
u2 = (1.15/math.prod(P0[i+1][0]-P0[i][0] for i in (0,2,4,6)))**.25; u = u2**.5      # unit of length, chosen so that Q1 = 1.15
a, b = a*u**4, b*u**6; lev = [(x*u2, y*u**3) for x, y in P0]
levels = []; F = 1
while len(lev) > 1:      # the formulas of the text, on real numbers: only multiplications, no division
    h = [lev[i+1][0]-lev[i][0] for i in range(0, len(lev), 2)]; Q = math.prod(h); nx = []
    for k in range(len(h)):
        (x1, y1), (x2, y2) = lev[2*k], lev[2*k+1]; l = math.prod(h[:k]+h[k+1:]); m = l*(y2-y1); w = Q*Q*(x1+x2); X = m*m-w; Y = (m*(2*X-w)+Q**3*(y1+y2))/2
        t = third(lev[2*k], lev[2*k+1]); assert abs(X-t[0]*Q*Q)+abs(Y-t[1]*Q**3) < 1e-9 and abs(Y*Y-(X**3+a*(F*Q)**4*X+b*(F*Q)**6)) < 1e-9
        nx.append((X, Y))
    levels.append((F, lev)); F *= Q; lev = nx
assert [round(F, 2) for F, _ in levels] == [1, 1.15, 1.25]
# counts, from programs checked over the field of P-384
SUM = {'sum': ('s e r l W C'.split(), ['x', 'n'], Prog('m = e·l   w = W·s   x = m² − w   n = [m·(2x − w) + C·r]')),
       'one': ('s e r W C'.split(), ['x', 'n'], Prog('w = W·s   x = e² − w   n = [e·(2x − w) + C·r]'))}
pair = lambda i, j, k, l, v, w: f'{v}{k}, {w}{k} = sum(%s{i} + %s{j}, %s{j} − %s{i}, %s{i} + %s{j}, {l}, W, C)\n'
TREE = 'h1 = x2 − x1   h2 = x4 − x3   h3 = x6 − x5   h4 = x8 − x7   g = h1·h2   k = h3·h4   Q1 = g·k   l1 = h2·k   l2 = h1·k   l3 = h4·g   l4 = h3·g   W = Q1²   C = W·Q1\n'
TREE += ''.join(pair(2*k-1, 2*k, k, f'l{k}', 'u', 'v') % tuple('xxyyyy') for k in (1, 2, 3, 4))
TREE += 'h5 = u2 − u1   h6 = u4 − u3   Q2 = h5·h6   W = 4Q2²   C = W·Q2\n'+pair(1, 2, 1, 'h6', 'c', 'd') % tuple('uuvvvv')+pair(3, 4, 2, 'h5', 'c', 'd') % tuple('uuvvvv')
TREE += 'h7 = c2 − c1   W = 4h7²   C = W·h7\nX, N = one(c1 + c2, d2 − d1, d1 + d2, W, C)\nZ = 4Q1·Q2·h7'
RUN0 = 'P = x2 − x1   R = y2 − y1   ZZ = P²   ZZZ = P·ZZ   V = x1·ZZ + ZZZ   X = R² + ZZZ − 2V   D = X − V\n'
RUN = RUN0+''.join(f'P = x{i}·ZZ − X   R = [(y{i} + y{i-1})·ZZZ + R·D]   PP = P²   PPP = P·PP   V = X·PP + PPP   X = R² + PPP − 2V   D = X − V   ZZ = ZZ·PP   ZZZ = ZZZ·PPP\n' for i in range(3, 9))+'Y = −[R·D + y8·ZZZ]'
MIX = 'h = x2 − x1   r = 2y2 − 2y1   J = h²   W = 4x1·J   J = 4h·J   X = r² − J − 2W   N = 2[r·(X − W) + 2y1·J]   Z = −2h\n'
MIX += ''.join(f'zz = Z²   h = x{i}·zz − X   r = 2y{i}·Z·zz − N   hh = h²   J = 4h·hh   W = 4X·hh   X = r² − J − 2W   N = 2[r·(X − W) + J·N]   Z = hh + zz − (h + Z)²\n' for i in range(3, 9))
XZ = RUN0.replace('D = X − V', 'Y = −[R·(X − V) + y2·ZZZ]')
XZ += ''.join(f'P = x{i}·ZZ − X   R = y{i}·ZZZ − Y   PP = P²   PPP = P·PP   V = X·PP   X = R² − PPP − 2V   Y = [R·(V − X) − Y·PPP]   ZZ = ZZ·PP   ZZZ = ZZZ·PPP\n' for i in range(3, 9))
c = Curve(P384); pts = [c.point() for _ in range(8)]; env = {k+str(i+1): q[j] for i, q in enumerate(pts) for j, k in enumerate('xy')}; tot = c.add(*pts)
pt, pr, px, pm = Prog(TREE, SUM), Prog(RUN), Prog(XZ), Prog(MIX)
e = pt.run(env, c.p); assert c.back(e['X'], e['N'], e['Z']) == c.neg(tot)
for q in (pr, px): e = q.run(env, c.p); assert (e['X']*pow(e['ZZ'], -1, c.p) % c.p, e['Y']*pow(e['ZZZ'], -1, c.p) % c.p) == tot
e = pm.run(env, c.p); assert c.back(e['X'], e['N'], e['Z']) == tot
own = sum(o in 'mwxn' for o, *_ in pt.ops); cnt = [len(q.ops) for q in (pt, pr, px, pm)]; assert cnt == [50, 60, 66, 72] and own == 34

s = SVG(540, 926, aria="A tree of seven additions. Top: four copies of one curve, each with two points, their chord, its third point, and the difference of x-coordinates marked h1 to h4. The four third points move to two copies of an isomorphic curve at scale Q1 = h1 h2 h3 h4; the next two move to one copy of the curve at scale Q1 Q2, with Q2 = h5 h6. The last third point is minus the sum of all eight. Below, bars of multiplications for eight points: tree 50, of which 16 compute the common denominators; sequential additions 60; XYZZ 66; Jacobian 72.")
s.title("Tree of additions, each level drawn\non the isomorphic curve of its scale", "The scale is multiplied by the product of the level’s\ndifferences $h$ of $x$-coordinates. No inversion is performed.")
KX, KY = 27.5/u2, 25/u**3; OX = [[76, 200, 324, 448], [128, 392], [256]]; OY = [208, 378, 608]; O = P['orange']; n = 0
pos = lambda k, j, q: (OX[k][j]+q[0]*KX, OY[k]-q[1]*KY)
def curve(k, j, F, col, w):
    xm = 2.12*u2*F*F; sg = branch(a*F**4, b*F**6, -9, xm, 200)
    s.poly([pos(k, j, q) for q in sg[0]]+[pos(k, j, (x, -y)) for x, y in sg[0]][::-1], color=col, w=w, closed=True)
    s.poly([pos(k, j, q) for q in sg[1]][::-1]+[pos(k, j, (x, -y)) for x, y in sg[1]], color=col, w=w)
for k, (F, L) in enumerate(levels):
    for j in range(len(L)//2):
        if k: curve(k, j, 1, P['g5'], 1.1)
        curve(k, j, F, P['g2'], 1.3)
for k, (F, L) in enumerate(levels):
    top = OY[k]-2.12*u**3*F**3*KY-7
    for j in range(len(L)//2):
        p, q = L[2*j], L[2*j+1]; t = third(p, q); e = sorted([p, q, t]); n += 1
        (x1, y1), (x2, y2) = pos(k, j, p), pos(k, j, q)
        for x, y in ((x1, y1), (x2, y2)): s.line(x, top, x, y, color=O, w=.8, opacity=.55)
        s.line(x1, top, x2, top, color=O, w=4); s.math((x1+x2)/2, top-11, f'h_{n}', size=20, color='#b87e00', anchor='middle', bold=True)
        if k < 2: tx, ty = pos(k+1, j//2, levels[k+1][1][j]); sx, sy = pos(k, j, t); s.line(sx, sy, tx, ty, color=P['blue'], w=1.2, dash='5 3')
        s.line(*pos(k, j, e[0]), *pos(k, j, e[2]), color=P['ink'], w=1.7)
for k, (F, L) in enumerate(levels):
    for j in range(len(L)//2):
        p, q = L[2*j], L[2*j+1]
        for z in (p, q): s.dot(*pos(k, j, z), r=3.8, ring=1.5, color=P['ink'] if k == 0 else P['blue'])
        s.circle(*pos(k, j, third(p, q)), 4.2, fill='white', stroke=P['blue'], sw=1.9)
Oc = '#b87e00'
s.text(262, 412, "scale", size=15.5, color=P['sub'], anchor="middle"); s.math(262, 435, 'Q_1 = {%s|h_1h_2h_3h_4}' % Oc, size=18, anchor='middle', bold=True)
s.math(24, 640, '"scale" Q_1Q_2', size=18, color=P['sub']); s.math(24, 664, 'Q_2 = {%s|h_5h_6}' % Oc, size=18, bold=True)
fx, fy = pos(2, 0, third(*levels[2][1])); s.line(fx, fy+5, fx, 722, color=P['blue'], w=1.1)
s.math(fx, 741, '−(P_1 + … + P_8)', size=19, color=P['blue'], anchor='middle', bold=True)
s.rule(764); s.text(24, 790, "Multiplications for eight points", size=15.5, color=P['faint'], bold=True, caps=True)
for r, (name, k) in enumerate(zip(("tree", "sequential", "XYZZ", "Jacobian"), cnt)):
    y = 806+r*28; s.text(24, y+14, name, size=16, bold=r == 0, color=P['ink'] if r == 0 else P['sub'])
    for i in range(k): s.rect(108+i*5.3, y, 4, 17, fill=(O if r == 0 and i >= own else P['g2'] if r == 0 else P['g3']))
    s.text(108+k*5.3+6, y+14, str(k), size=16, bold=True, color=P['ink'] if r == 0 else P['sub'])
s.text(108+50*5.3+36, 820, "16 shared", size=15.5, color=Oc, bold=True)
s.save("03-tree")
