from kit import *
import math
b = 3.0; f = lambda x: x**3 - 3*x + b                       # a real curve y^2 = x^3 - 3x + 3
def add(p, q):
    l = (3*p[0]**2 - 3) / (2*p[1]) if p == q else (q[1] - p[1]) / (q[0] - p[0])
    x = l*l - p[0] - q[0]; return x, l*(p[0] - x) - p[1]
r = -1.25; R = (r, math.sqrt(f(r))); T = add(add(R, R), R); Rn = (r, -R[1]); Tn = add(add(Rn, Rn), Rn)
assert abs(T[1]**2 - f(T[0])) < 1e-9 and abs(T[0] - Tn[0]) < 1e-9 and abs(T[1] + Tn[1]) < 1e-9
O, B, K, SUB = P['orange'], P['blue'], P['ink'], P['sub']
s = SVG(540, 420, "A real elliptic curve with the two points R and −R of x-coordinate r and their multiples [v]R and −[v]R, which also share an x-coordinate.")
s.title("The two candidates for $R$ in ECDSA", "$±R$ share $x = r$; $±[v]R$ share the $x$-coordinate compared with $x(W)$.")
cx, cy, kx, ky = 250, 236, 96, 29
at = lambda p: (cx + kx*p[0], cy - ky*p[1])
e = -2.1038034027; xs = [e + (2.72 - e) * (j/260)**2 for j in range(261)]
up = [(x, math.sqrt(max(f(x), 0))) for x in xs]
s.line(24, cy, 516, cy, color=P['line'], w=.8)
s.poly([at((x, -y)) for x, y in reversed(up)] + [at(p) for p in up], color=P['g2'], w=1.4)
for x, col in ((r, O), (T[0], B)): s.line(cx + kx*x, cy - 124, cx + kx*x, cy + 124, color=col, w=1.4, dash="5 4")
for p, col, lab in ((R, O, "R"), (Rn, O, "−R"), (T, B, "[v]R"), (Tn, B, "−[v]R")):
    s.dot(*at(p), color=col, r=5, ring=2)
    dy = (-12, 24) if col == O else (-24, 36)
    s.math(at(p)[0] + 9, at(p)[1] + dy[p[1] < 0], lab, size=19, color=col, bold=True, halo=True)
s.math(cx + kx*r, cy + 146, "x = r", size=18, color=O, bold=True, anchor="middle")
s.math(cx + kx*T[0], cy + 146, "x = x(W) ?", size=18, color=B, bold=True, anchor="middle")
s.h = cy + 166
s.save("08-ecdsa")
