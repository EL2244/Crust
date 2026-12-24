# A parabola meets the curve in four points. Three points, or a point taken twice and another, give the fourth in one step.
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
def parab(A, B, C):      # y = q(x) through A, B, C; tangent to the curve at A if B = A
    d1 = (B[1]-A[1])/(B[0]-A[0]) if A != B else (3*A[0]**2+a)/(2*A[1]); d2 = ((C[1]-A[1])/(C[0]-A[0])-d1)/(C[0]-B[0])
    return lambda x: A[1]+d1*(x-A[0])+d2*(x-A[0])*(x-B[0])
PAR3 = Prog('''h₁ = XB − XA     h₂ = XC − XA     h₃ = XC − XB     c₁ = YB − YA     c₂ = YC − YB
p = c₁·h₃        q = c₂·h₁        d = h₃·h₂        z = q − p        v = h₁·d
z₂ = z²          v₂ = v²          w = c₁·z         t = (c₁ + c₂)·(2p + q)
X = v₂ + [(XA + XB − XC)·z₂ − 2d·w]       N = −[z₂·(w + t) + v·(3X − v₂)]''')      # from true heights Y, as printed in chapter 3
TWO3 = Prog('''h = XC − XA   W = 4h²   C = W·h   e = NC − NA   w = W·(XA + XC)   X1 = e² − w   N1 = −[e·(2X1 − w) + C·(NA + NC)]   X2 = W·XB   N2 = 2C·NB
k = X2 − X1   W = 4k²   C = W·k   e = N2 − N1   w = W·(X1 + X2)   X = e² − w   N = −[e·(2X − w) + C·(N1 + N2)]   z = 4h·k''')
PAR2 = Prog('''h = XT − X   r = NT − N   I = h²   E = r² − 4I·(XT + 2X)   e = h·N   t = 4e·I   m = r·E   k = m + t   n = k + t
EE = E²   EEE = EE·E   l = 2N·n + EE   X' = [XT·EE + 4e·k]   N' = [2k·l − NT·EEE]''')
TWO2 = Prog('''h = XT − X   r = NT − N   I = h²   J = h·I   W = X·I   B = N·J   D = r² − 4J − 12W   E = r·D + 8B   DD = D²   DDD = DD·D   V = 4W·DD
X' = 4E² − 4DDD − 8V   N' = [4E·(X' − 4V) − 64B·DDD]   z = h·D   zz = I·DD   zzz = J·DDD''')
for p in (P384, P521):
    c = Curve(p); T = [c.point() for _ in range(3)]; f0 = c.rnd()
    def three(A, B, C, q):
        e = q.run({k+n: c.over(z, f0)[j] for z, n in zip((A, B, C), 'ABC') for j, k in enumerate('XN')} | {'Y'+n: c.over(z, f0, 1)[1] for z, n in zip((A, B, C), 'ABC')}, p); z = e['z']*f0 % p
        return c.back(e['X'], e['N'], z) if z else None
    def two(R, S, q):
        (X, N), (XT, NT) = c.over(R, f0), c.over(S, f0); e = q.run(dict(X=X, N=N, XT=XT, NT=NT), p); z = (e['E'] if q is PAR2 else 4*e['z'])*f0 % p
        return c.back(e["X'"], e["N'"], z) if z else None
    A, B, C = T
    assert three(A, B, C, PAR3) == three(A, B, C, TWO3) == c.add(A, B, C) and two(A, B, PAR2) == two(A, B, TWO2) == c.add(A, A, B)
    # the cases that the parabola gets right and the chords do not
    assert three(A, B, c.neg(A), PAR3) == B and three(A, B, c.neg(A), TWO3) is None
    assert three(A, c.add(A, C), C, PAR3) == c.add(A, A, C, C) and three(A, c.add(A, C), C, TWO3) is None
    assert two(A, c.neg(A), PAR2) == A and two(A, c.neg(A), TWO2) is None and two(A, A, PAR2) is None and three(A, A, C, PAR3) is None
n3, m3, n2 = PAR3.cost(), TWO3.cost(), PAR2.cost(); m2 = TWO2.cost()
# three points: the new denominator's factor is z (free) or h·k (one multiplication); 2R + T: with the square and cube of the factor
cnt = [(n3['products'], m3['products']), (n2['products'], m2['products']-1)]; assert cnt == [(12, 15), (13, 14)], cnt
assert (n3['reductions'], m3['reductions']) == (10, 13)

s = SVG(540, 600, aria="Two copies of a curve. Left: a parabola through A, B and C meets the curve at one more point, minus the sum; dashed, the two chords and the reflection that it replaces. Right: A and B coincide in R; the parabola is tangent at R, passes through T and meets the curve at minus (2R + T). Below: 12 multiplications against 15 for three points, 13 against 14 for 2R + T, and the exceptional cases of each.")
s.title("Three-point addition through a parabola", "The four intersections sum to $O$. Dashed: the two chords replaced.")
C0 = pt(-.42); G = P['green']
for k, (A, B, names) in enumerate(((pt(1.72), pt(2.2), 'ABC'), (pt(1.97), pt(1.97), 'RRT'))):
    ox = 134+k*256; pos = lambda q: (ox+q[0]*53.5, 262-q[1]*58); curve(s, pos, 2.3)
    S = third(A, C0); W = third(neg(S), B); q = parab(A, B, C0); assert abs(q(W[0])-W[1]) < 1e-9
    for u, v in ((A, C0), (neg(S), B)): chord(s, pos, u, v, color=P['faint'], w=1.1, dash="4 3")
    s.line(*pos(S), *pos(neg(S)), color=P['faint'], w=1.1, dash="1.5 3")
    for z in (S, neg(S)): s.dot(*pos(z), r=3, ring=1.2, color=P['faint'])
    xs = [-.8+i*(B[0]+.12+.8)/120 for i in range(121)]; s.poly([pos((x, q(x))) for x in xs], color=G, w=2.4)
    for z in (A, B, C0): s.dot(*pos(z), r=4.2, ring=1.5)
    ring(s, pos(W))
    lab = lambda z, t, dx, dy, col=P['ink'], an='start': s.math(pos(z)[0]+dx, pos(z)[1]+dy, t, size=20, color=col, anchor=an, bold=True, halo=True)
    if k == 0: lab(A, 'A', 9, 14); lab(B, 'B', -11, -4, an='end')
    else: lab(A, 'R', 9, 16)
    lab(C0, names[2], 8, -10)
    x, y = pos(W); s.line(x+2, y+7, x+10, 374, color=P['blue'], w=1); s.math(x+4, 394, ('−(A + B + C)', '−(2R + T)')[k], size=20, color=P['blue'], anchor='middle', bold=True)
    x0 = 24+k*256
    for r, (n, col, fail) in enumerate(zip(cnt[k], (G, P['g3']), (('A = B, A = C, B = C', 'A = ±C, A + C = B'), ('T = R', 'T = ±R'))[k])):
        y = 452+r*68
        for i in range(n): s.rect(x0+i*12.5, y, 10.5, 16, fill=col)
        s.text(x0+n*12.5+5, y+14, str(n), size=17, bold=True, color=G if r == 0 else P['sub'])
        s.math(x0, y+40, '"fails at" '+fail, size=17, color=P['ink'] if r == 0 else P['sub'])
s.rule(418); s.text(24, 441, "multiplications: parabola (green), two chords (grey)", size=15.5, color=P['faint'])
s.save("03-parabola")
