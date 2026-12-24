from kit import *
# P-521, eleven limbs, one element a lane, IFMA. Above: limb products. Below: the operations poured into the ports; height = cycles, by operation count.
B, G, K, SUB, O = P['blue'], P['g3'], P['ink'], P['sub'], P['orange']
def cut(r, c):                       # a Toeplitz block of r rows and c columns -> shared block, two others
    k = (max(r, c) + 1)//2; return [(k, k), (k, c-k), (r-k, k)]
# Operations on three ports and on two. On three the first two forms merge by a shift and an addition, and all their shifts are drawn on port 5 (vpmultishiftqb);
# on two they merge by multiply-adds.
# Counts: test kernels, and for one level on two ports a checked program (vector-operands).
import csv, os, re
TOP = os.path.dirname(os.path.abspath(__file__)) + "/../.."
one = int(re.search(r"transposed Karatsuba, one level: (\d+)", open(TOP + "/writeup/arguments/vector-operands/out/eleven.txt").read())[1])
ops = {r["design"].split("limbs; ")[1]: int(r["operations"]) for r in csv.DictReader(open(TOP + "/bench/results/tuning/designs.csv"))
       if r["design"].startswith("IFMA-512; eleven") and r["kernel"] == "field-product"}
forms = [("schoolbook", [[(11, 11)]], {3: ops["schoolbook; merge by shift and addition"], 2: ops["schoolbook; merge by multiply-add"]}),
         ("one level", [[b] for b in cut(11, 11)], {3: ops["one level; merge by shift and addition"], 2: one}),
         ("two levels", [cut(*b) for b in cut(11, 11)], {3: ops["two levels"], 2: ops["two levels"]})]
s = SVG(540, 800, "Limb products and port loads of a P-521 multiplication with IFMA: schoolbook, one level of Karatsuba and two levels.")
s.title("P-521 multiplication with IFMA: port bound\nby number of Karatsuba levels", "Height: cycles, by operation count. Blue: multiply-adds of\nlimb products. Grey: all other operations. On three ports\nthe first two forms are drawn with their shifts on port 5.")
xs = [112, 252, 392]; c = 7.4; top = 184
s.text(24, top+14, "limb", size=15.5, color=SUB); s.text(24, top+34, "products", size=15.5, color=SUB)
res = []
for x0, (name, groups, ops) in zip(xs, forms):
    s.text(x0, top-16, name, size=16, bold=True); n = 0
    org = [(0, 0)] if len(groups) == 1 else [(0, 0), (7.4, 0), (0, 7.4)]
    for (gx, gy), g in zip(org, groups):
        sub = [(0, 0)] if len(g) == 1 else [(0, 0), (3.45, 0), (0, 3.45)]
        for j, ((bx, by), (r, q)) in enumerate(zip(sub, g)):
            for a in range(r):
                for b in range(q): s.rect(x0 + (gx+bx+b)*c, top + (gy+by+a)*c, c-1.3, c-1.3, fill=B); n += 1
    s.text(x0 + 112, top + 98, str(n), size=17, bold=True, color=B, anchor="end"); res.append((2*n, ops))
assert [m for m, _ in res] == [242, 192, 150]
k = 1.28
def band(y0, lab, ports, hmax):
    base = y0 + 34 + hmax*k; s.rule(y0); s.text(24, y0+46, lab, size=15.5, color=SUB, lh=1.3)
    for x0, (m, ops) in zip(xs, res):
        ops = ops[ports]; o = ops - m
        if ports == 3:
            t = max(m/2, ops/3); loads = [(m/2, t-m/2), (m/2, t-m/2), (0, o - 2*(t-m/2))]; names = "015"
        else: t = ops/2; loads = [(m/2, o/2)]*2; names = "05"
        assert abs(sum(a+b for a, b in loads) - ops) < 1e-9 and max(a+b for a, b in loads) <= t + 1e-9
        for j, (a, b) in enumerate(loads):
            x = x0 + j*38; s.rect(x, base-a*k, 34, a*k, fill=B); s.rect(x, base-(a+b)*k, 34, b*k, fill=G)
            s.text(x+17, base+19, names[j], size=15.5, color=P['faint'], anchor="middle")
        s.line(x0-3, base-t*k, x0+38*ports-1, base-t*k, color=K, w=1.6)
        s.text(x0+19*ports-2, base-t*k-8, f"{t:.0f}" if abs(t-round(t)) < .4 else f"{t:.1f}", size=17, bold=True, anchor="middle")
    s.text(24, base+19, "port", size=15.5, color=P['faint']); return base + 32
y = band(top + 116, "128 and\n256 bits", 3, 121)
y = band(y, "512 bits", 2, 148)
s.h = int(y)
s.save("10-ports"); print([f[2] for f in forms])
