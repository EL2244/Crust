from kit import *
import math
n, c = 53, 33
steps = [(0, n), (1, c)]                                    # Euclid on (n, c): pairs (v, u) with u = v c mod n
while steps[-1][1] > 1:
    (v0, u0), (v1, u1) = steps[-2:]; q = u0 // u1; steps.append((v0 - q*v1, u0 - q*u1))
assert all((v*c - u) % n == 0 for v, u in steps)
rt = math.sqrt(n)
half = next(p for p in steps if max(map(abs, p)) < rt); third = next(p for p in steps if p[1] < n**(2/3))
assert half == (-3, 7) and third == (2, 13) and abs(third[0]) < n**(1/3)
O, B, G_, K, SUB = P['orange'], P['blue'], P['green'], P['ink'], P['sub']
s = SVG(540, 860, "The lattice of pairs (v, u) with u = v c modulo n, the steps of Euclid's algorithm in it, and the resulting scalar lengths.")
s.title("Lattice reduction by Euclid’s algorithm\nand the resulting scalar lengths",
        "Top: all pairs $(v, u)$ with $u ≡ vc$, for $n = 53$, $c = 33$.\nBottom: bit length of each scalar on P-521.")
k = 10; cx, cy = 270, 512; top, vm, um = 37, 24, 8
at = lambda p: (cx + k*p[0], cy - k*p[1])
s.rect(cx - k*rt, cy - k*rt, 2*k*rt, 2*k*rt, fill=P['blueWash'])
s.line(cx - k*vm, cy, cx + k*vm, cy, color=P['line'], w=.8); s.line(cx, cy - k*top, cx, cy + k*um, color=P['line'], w=.8)
for sg in (1, -1):                                          # |u v| = n
    pts = [at((sg*n/uu, uu)) for uu in [n/vm + j*(top - n/vm)/300 for j in range(301)]]
    s.poly(pts, color=P['g3'], w=1.1, dash="4 3")
L = [(v, u) for v in range(-vm, vm+1) for u in range(-um, top+1) if (v*c - u) % n == 0]
path = steps[1:steps.index(half)+1]
s.poly([at(p) for p in path], color=K, w=1.8)
for p in L:
    if p not in path: s.dot(*at(p), color=P['g3'], r=2.8, ring=1)
for p in path:
    col = {path[0]: O, third: G_, half: B}.get(p, K); s.dot(*at(p), color=col, r=5.2 if col != K else 3.4, ring=1.6)
s.math(at(path[0])[0] + 16, at(path[0])[1] + 5, "(1, c)", size=19, color=O, bold=True, halo=True)
s.math(cx + k*vm, cy + 21, "v", size=20, color=SUB, anchor="end"); s.math(cx, cy - k*top - 6, "u", size=20, color=SUB, anchor="middle")
s.bracket(cx, cx + k*rt, cy + 7, color=B); s.math(cx + k*rt/2, cy + 33, "√n", size=19, color=B, bold=True, anchor="middle")
s.math(cx - k*vm + 36, cy - 46, "|uv| = n", size=18, color=SUB, halo=True)
y = cy + k*um + 16; s.rule(y); y += 16
bx = 52; bw = (516 - bx) / 521; bh, pitch = 11, 17
rows = [(O, [("G", 521), ("A", 521), ("R", 1)], 521, "521 doublings"),
        (B, [("G", 521), ("A", 261), ("R", 261)], 261, "261 doublings"),
        (G_, [("G", 521), ("A", 348), ("R", 174)], 174, "174 doublings,\nwith $2^{174}A$ precomputed")]
for col, sc, ln, label in rows:
    y0 = y
    for name, bits in sc:
        marks = iter(("", "′", "″"))
        while bits > 0:
            s.math(24, y + bh, name + next(marks), size=17, color=K)
            s.rect(bx, y, max(min(bits, ln)*bw, 2), bh, fill=P['g4'] if name == "G" else col); bits -= ln; y += pitch
    if ln == 521: s.rich(516, y - pitch + bh + 3, label, size=16, bold=True, anchor="end")
    else: s.rich(bx + ln*bw + 14, (y0 + y)/2 + (2 if ln == 261 else -8), label, size=16, bold=True)
    y += 14
s.h = int(y)
s.save("08-lattice")
