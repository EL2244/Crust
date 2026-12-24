# Sequential mixed additions in nine multiplications: two chords on a real curve, and the one bar of heights that a single multiplication scales.
from kit import *
from curve import branch
from addprog import *
a, b = -3.0, 1.2; f = lambda x: x**3+a*x+b; pt = lambda x, s=1: (x, s*f(x)**.5); neg = lambda p: (p[0], -p[1])
def third(p, q): l = (q[1]-p[1])/(q[0]-p[0]); x = l*l-p[0]-q[0]; return (x, p[1]+l*(x-p[0]))
Tl, T, J = pt(2.42), pt(2.25), pt(-1.7)          # the entry added last, the next entry, and J = -R
R = neg(J); R0 = third(Tl, J); Rn = third(J, neg(T))   # R = R0 + Tl and Rn = R + T
STEP = Prog("U = x·ZZ   r = (y + yl)·ZZZ − H   h = U − X   I = h²   J = h·I   V = U·I   X' = r² − 2V + J   H' = r·(V − X')   ZZ' = ZZ·I   ZZZ' = ZZZ·J")
e = STEP.run(dict(x=T[0], y=T[1], yl=Tl[1], X=R[0], H=R[1]+Tl[1], ZZ=1, ZZZ=1)); assert len(STEP.ops) == 9
assert abs(e["X'"]/e["ZZ'"]-Rn[0])+abs(e["H'"]/e["ZZZ'"]-T[1]-Rn[1]) < 1e-9                       # the step gives R + T
assert abs(e['H']-(Tl[1]-J[1]))+abs(e['r']-(J[1]+T[1])) < 1e-9                                    # H and r are the two parts of the bar
for p in (P384, P521):
    c = Curve(p); A, B, D = c.point(), c.point(), c.point(); S = c.add(A, B); z = c.rnd(); X, Y = c.over(S, z, 1)
    e = STEP.run(dict(x=D[0], y=D[1], yl=B[1], X=X, H=Y+B[1]*z**3, ZZ=z*z, ZZZ=z**3), p)
    assert (e["X'"]*pow(e["ZZ'"], -1, p) % p, (e["H'"]*pow(e["ZZZ'"], -1, p)-D[1]) % p) == c.add(S, D)

s = SVG(540, 550, aria="A curve. The previous chord runs from the table entry T-ell at the upper right to minus R on the oval, the next chord from minus R to minus T at the lower right, passing through the new sum R prime. At the right, one vertical bar runs from the y-coordinate of T-ell to that of minus T, a length y-ell plus y known from the table. The y-coordinate of minus R divides it into H, stored by the previous addition, and the rise r of the next chord.")
s.title("Sequential additions storing $H$\nin place of the accumulator’s $Y$", "$y$ in units of $ZZZ$. Solid: table entries. Open: accumulator values.")
pos = lambda q: (158+q[0]*68, 330-q[1]*62); O, Oc, Bl = P['orange'], '#b87e00', P['blue']
sg = branch(a, b, -9, 2.5, 300)
s.poly([pos(q) for q in sg[0]]+[pos(neg(q)) for q in sg[0]][::-1], color=P['g3'], w=1.4, closed=True)
s.poly([pos(q) for q in sg[1]][::-1]+[pos(neg(q)) for q in sg[1]], color=P['g3'], w=1.4)
bx = 410; yt, yj, yb, y0 = pos(Tl)[1], pos(J)[1], pos(neg(T))[1], pos((0, 0))[1]
s.line(24, y0, 372, y0, color=P['line'], w=1, dash="1.5 3.5")
for q in (Tl, J, neg(T)): s.line(pos(q)[0], pos(q)[1], bx-8, pos(q)[1], color=P['g3'], w=.9)
s.line(*pos(J), *pos(Tl), color=O, w=2.4); s.line(*pos(J), *pos(neg(T)), color=Bl, w=2.4)
for q in (Tl, neg(T)): s.dot(*pos(q), r=4.6, ring=1.5)
for q in (R0, Rn, J): s.circle(*pos(q), 4.8, fill='white', stroke=P['ink'], sw=1.8)
s.rect(bx-8, yt, 16, yj-yt-1, fill=O); s.rect(bx-8, yj+1, 16, yb-yj-1, fill=Bl)
s.path(f"M{bx-26},{yt:.2f} h-6 V{yb:.2f} h6 M{bx-32},{y0:.2f} h6", color=P['ink'], w=1.3)
lab = lambda x, y, t, col=P['ink'], an='start': s.math(x, y, t, size=20, color=col, anchor=an, bold=True, halo=True)
lab(bx-40, (yt+y0)/2+2, 'y_ℓ', an='end'); lab(bx-40, (y0+yb)/2+6, 'y', an='end'); lab(pos(R0)[0]+4, pos(R0)[1]-18, 'R − T_ℓ', an='end')
lab(pos(Tl)[0]-10, yt-8, 'T_ℓ', an='end'); lab(pos(T)[0]-10, yb+22, '−T', an='end'); lab(pos(J)[0]+4, yj-14, '−R', an='end'); lab(pos(Rn)[0]+12, pos(Rn)[1]-4, 'R′')
s.text(pos((.9, 0))[0], pos(((0, 2.5)))[1]+4, "previous chord", size=16, bold=True, color=Oc, anchor='end'); s.text(pos((1.22, 0))[0], pos((0, -2.2))[1]-8, "next chord", size=16, bold=True, color=Bl, anchor='end')
lab(bx+18, (yt+yj)/2, 'H', Oc); s.text(bx+18, (yt+yj)/2+21, "stored", size=16, color=Oc)
lab(bx+18, (yj+yb)/2-8, 'r', Bl); s.rich(bx+18, (yj+yb)/2+13, "whole bar\nminus $H$", size=16, color=Bl)
s.save("03-run")
