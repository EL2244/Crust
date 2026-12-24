from kit import *; from curve import branch
# y^2 = x^3 - 3x + 3 over the reals, one scale on both axes
a, b = -3, 3; f = lambda x: x**3 + a*x + b; df = lambda x: 3*x*x + a
x0 = 1.7; y0 = f(x0)**.5; lam = df(x0)/(2*y0); ell = lambda x: y0 + lam*(x-x0)      # tangent at P
x1 = lam*lam - 2*x0; y1 = -ell(x1); d = x0 - x1; lam1 = df(x1)/(2*y1); sig = lam + lam1
c = lambda x: f(x) - ell(x)**2; near = lambda u, v: abs(u-v) < 1e-9
assert near(y1*y1, f(x1)) and y1 > 0
assert all(near(c(x), (x-x0)**2*(x-x1)) for x in (-2, 0, .7, 3))                    # the cubic cut out by the line
assert abs((c(x1+1e-6)-c(x1-1e-6))/2e-6 - d*d) < 1e-6                               # its slope at the simple root
assert near(df(x1), d*d - 2*lam*y1) and near(sig*2*y1, d*d)                         # the identity, in both forms
K, SUB, O, B, G2 = P['ink'], P['sub'], C['sigma'], C['t'], P['g2']
s = SVG(540, 900, "A curve with the tangent at P, which meets it again at minus 2P, a distance d = x minus x' to the left. There the slopes of the line and of the curve's own tangent differ by sigma. The chord from minus 2P to 2P has length 2y'. Below, the cubic f minus the line squared has a double root at x and a simple root at x' with slope d squared. At the bottom a rectangle sigma by 2y' and a square d by d have the same area.")
s.title("The tangent identity for a doubling", "$σ · 2y′ = d^2$ with $d = x − x′$ and $2P = (x′, y′)$.\nNo curve coefficient enters. Areas are to scale.")
u = 62; X = lambda x: 330 + u*(x-x1); oy = 296; Y = lambda y: oy - u*y
m = lambda x: -y1 - lam1*(x-x1)                                                     # tangent at -2P
xu = x1 - 1; assert near(m(xu) - ell(xu), sig)
cy = 640; v = 20; CY = lambda y: cy - v*y                                           # the cubic, heights at 20/62
top = 700                                                                           # the areas
for x, y in ((x1, -y1), (x0, y0)): s.line(X(x), Y(y), X(x), top, color=P['line'], w=.8)
s.poly([(X(x1), Y(-y1)), (X(xu), Y(m(xu))), (X(xu), Y(ell(xu)))], color='none', w=0, fill=P['orangeWash'], closed=True)
for seg in branch(a, b, -3, 2.0, n=1500):
    s.poly([(X(p), Y(q)) for p, q in seg], color=G2, w=1.4); s.poly([(X(p), Y(-q)) for p, q in seg if p < 1.62], color=G2, w=1.4)
s.line(X(x1), Y(y1), X(x1), Y(-y1), color=K, w=4.5)
s.line(X(xu), Y(m(xu)), X(xu), Y(ell(xu)), color=O, w=5)
s.line(X(x0+.3), Y(ell(x0+.3)), X(x1), Y(-y1), color=K, w=2); s.line(X(x1), Y(-y1), X(xu), Y(ell(xu)), color=K, w=1.1, dash='4 3')
s.line(X(x1+.9), Y(m(x1+.9)), X(xu), Y(m(xu)), color=K, w=1.3)
s.line(X(x1+1.2), Y(-m(x1+1.2)), X(xu), Y(-m(xu)), color=K, w=2)                      # its mirror, the tangent at 2P
s.dot(X(x0), Y(y0), r=4.2); s.dot(X(x1), Y(-y1), r=4.2); s.dot(X(x1), Y(y1), r=4.2)
s.math(X(x0)+13, Y(y0)+12, "P", size=20); s.math(X(x1)+8, Y(y1)-12, "2P", size=20); s.math(X(x1)+10, Y(-y1)+25, "−2P", size=20)
s.math(X(.55)+6, Y(ell(.55))+18, '"slope "λ', size=19); s.math(X(xu)-8, Y(-m(xu))+2, '"slope "λ′', size=19, anchor="end")
s.math(X(x1)-10, oy+8, "2y′", size=20, anchor="end", bold=True)
s.math(X(xu)-12, Y((m(xu)+ell(xu))/2)+12, "σ = λ + λ′", size=20, color=O, anchor="end", bold=True)
yb = Y(ell(xu))+8; s.bracket(X(xu), X(x1)-2, yb); s.math((X(xu)+X(x1))/2, yb+23, "1", size=17, color=SUB, anchor="middle")
s.math(X(-2.104)-12, oy+6, "y^2 = f(x)", size=19, color=SUB, anchor="end")
yd = Y(-y1)+92; s.line(X(x1), yd, X(x0), yd, color=B, w=5.5); s.math((X(x1)+X(x0))/2, yd-11, "d", size=21, color=B, anchor="middle", bold=True)
# the cubic
s.line(X(x1-1.6), cy, X(x0+.75), cy, color=P['outline'], w=1)
xs = [x1-.3 + i*(x0+.62-(x1-.3))/300 for i in range(301)]
s.poly([(X(x), CY(c(x))) for x in xs], color=G2, w=1.6)
s.line(X(x1-.3), CY(-.3*d*d), X(x1+.62), CY(.62*d*d), color=B, w=2)
s.dot(X(x1), cy, r=4.2); s.dot(X(x0), cy, r=4.2)
s.math(X(x1+.62)+8, CY(.62*d*d)+9, '"slope "d^2', size=19, color=B, bold=True)
s.math(X(x1-1.6)-10, cy+6, 'f − "line"^2', size=19, color=SUB, anchor="end")
# the areas
g = 42
s.rect(X(x1), top, u*d, u*d, fill=P['blueWash'], stroke=B, sw=2); s.math(X(x1)+u*d/2, top+u*d/2+7, "d^2", size=22, color=B, anchor="middle", bold=True)
xr = X(x1)-g-u*2*y1; yr = top+u*(d-sig)/2
s.rect(xr, yr, u*2*y1, u*sig, fill=P['orangeWash']); s.line(xr, yr+u*sig, xr+u*2*y1, yr+u*sig, color=K, w=4.5); s.line(xr, yr, xr, yr+u*sig, color=O, w=5)
s.math(xr+u*y1, yr+u*sig/2+7, "{%s|σ} · 2y′" % O, size=22, anchor="middle", bold=True); s.math(X(x1)-g/2, top+u*d/2+7, "=", size=24, anchor="middle")
assert xr >= 22 and near(u*2*y1*u*sig, (u*d)**2)
s.h = int(top+u*d+22)
s.save("02-line")
