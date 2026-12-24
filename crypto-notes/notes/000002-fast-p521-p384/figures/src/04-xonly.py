# ECDH from x alone, drawn over the reals, where "f is a square" reads "f > 0".
from kit import *
from curve import branch
import numpy as np
a, b = -3., 1.
f = lambda x: x**3+a*x+b
def dbl(x, y, A): l = (3*x*x+A)/(2*y); X = l*l-2*x; return X, l*(x-X)-y, l
CU, TW, HOT = P['blue'], P['purple'], P['vermil']
s = SVG(540, 900, "x-only ECDH drawn over the reals: the curve and its quadratic twist, and for one x on each the scaled curve with Q and 2Q and the final test.")
s.title("$x$-only ECDH on a scaled curve,\nwithout a square root", "$x$ lifts to $Q = (fx, f^2)$, $f = x^3 − 3x + b$; squareness is tested last.\nDrawn over the reals, where square means positive.")
roots = sorted(np.roots([1, 0, a, b]).real)
# ---- top: the curve y^2 = f and the twist y^2 = -f share the x axis between them
kx, ky, ox, oy = 88, 38, 264, 226; fx = lambda x: ox+kx*x; fy = lambda y: oy-ky*y
XL, XR = -2.3, 2.35
s.line(fx(XL)-10, oy, fx(XR)+26, oy, color=P['line'], w=.9)
def draw(A, B, lo, hi, X, Y, col, mirror=1, lim=9e9, w=2):
    for seg in branch(A, B, lo, hi, n=500):
        for sg in (1, -1): s.poly([(X(mirror*x), Y(sg*y)) for x, y in seg if y <= lim], color=col, w=w, dash="6 4" if col == TW else None, cap="butt" if col == TW else "round")
draw(a, b, XL, XR, fx, fy, CU, lim=2.25); draw(a, -b, -XR, -XL, fx, fy, TW, mirror=-1, lim=2.25)      # y^2 = -f(x) is the mirror image of y^2 = x^3 - 3x - b
ed = [XL]+roots+[XR]
for lo, hi in zip(ed, ed[1:]): s.line(fx(lo), oy, fx(hi), oy, color=CU if f((lo+hi)/2) > 0 else TW, w=4, cap="butt")
s.math(fx(2.1)+16, fy(1.55), 'y^2 = f', size=19, color=CU, bold=True); s.text(fx(2.1)+16, fy(1.55)+20, "curve", size=15.5, color=CU)
s.math(24, fy(-2.25)+26, 'y^2 = −f', size=19, color=TW, bold=True); s.text(24, fy(-2.25)+46, "twist", size=15.5, color=TW)
x1, x2 = -.83, 1.03; f1, f2 = f(x1), f(x2); assert f1 > 0 > f2
# ---- middle: the scaled curves v^2 = u^3 - 3f^2 u + b f^3, each drawn with u/|f| across and v/|f|^1.5 up
py = 500; k2 = 47; l2 = 36
res = []
for x, ff, cx, col, nm in ((x1, f1, 130, CU, '1'), (x2, f2, 392, TW, '2')):
    A, B = a*ff*ff, b*ff**3; u0, v0 = ff*x, ff*ff; assert abs(v0*v0-(u0**3+A*u0+B)) < 1e-9
    m = abs(ff); U = lambda u: cx+k2*u/m; V = lambda v: py-l2*v/m**1.5
    s.line(cx-100, py, cx+118, py, color=P['line'], w=.9)
    draw(A, B, -2.3*m, 2.3*m, U, V, col, lim=2.3*m**1.5)
    u1, v1, l = dbl(u0, v0, A); r = u1/ff; res.append(r)
    if ff > 0: assert abs(r-dbl(x, ff**.5, a)[0]) < 1e-9        # u/f is x(2P)
    assert f(r)*ff > 0                                          # and stays on the same side
    s.line(U(u0), V(v0), U(u1), V(-v1), color=P['ink'], w=1.6); s.line(U(u1), V(-v1), U(u1), V(v1), color=P['sub'], w=1, dash="3 3")
    s.circle(U(u1), V(-v1), 3.2, fill=P['g2']); s.dot(U(u1), V(v1), r=4.2, ring=1.6); s.dot(U(u0), V(v0), color=HOT, r=4.6, ring=1.6)
    h = m**.5; yk = fy(-h)+16                                   # the two points over x are never computed
    s.line(fx(x), fy(h), fx(x), yk, color=HOT, w=1.3); s.wire(fx(x), yk, U(u0), V(v0)-8, color=HOT, w=1.3)
    for sg in (1, -1): s.circle(fx(x), fy(sg*h), 4, fill="white", stroke=col, sw=1.6)
    s.dot(fx(x), oy, color=HOT, r=4.6, ring=1.8); s.math(fx(x)-8, oy-10, 'x_'+nm, size=20, color=HOT, anchor="end", bold=True)
    s.math(U(u0)+(0 if ff > 0 else 2), V(v0)+26, 'Q', size=19, color=HOT, bold=True, anchor='middle')
    s.math(U(u1)-11, V(v1)+6, '2Q', size=19, anchor='end')
    yb = py+l2*2.3+10
    s.math(cx, yb+24, 'x = X / (fZ^2)', size=19, anchor="middle", color=P['ink'] if ff > 0 else P['faint'])
    s.math(cx, yb+52, 'fZ^2 "nonzero square: accept"' if ff > 0 else 'fZ^2 "non-square or 0: reject"', size=19, anchor="middle", color=col, bold=True)
s.math(250, 392, 'v^2 = u^3 − 3f^2u + bf^3', size=18, anchor="middle")
s.h = int(yb+74); s.save("04-xonly")
