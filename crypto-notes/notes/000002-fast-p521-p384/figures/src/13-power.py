"""Figure 13-power: the least shift that the timing test would flag, by operation and backend (bench/ct/results/small.csv, C by gcc on Ice Lake)."""
import csv, math, os
from kit import *
read = lambda f: [r for r in csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/ct/results", f)))
                  if (r["processor"], r["switch"]) == ("Ice Lake", "none") and r["limit_shift"]]
C = {}      # the smallest limit of each backend
for r in [r for r in read("small.csv") if r["compiler"] == "gcc" and r["setting"] != "plain" and (r["field"], r["operation"]) != ("portable", "sign8")]:
    k = r["curve"], r["field"], r["operation"]
    C[k] = min(C.get(k, 1e9), float(r["limit_shift"]))
cells = lambda c, op: sorted((v, f in ("portable", "mulx")) for (cv, f, o), v in C.items() if (cv, o) == (c, op))
D = [(n, cells("P-384", op), cells("P-521", op)) for n, op in (("inversion", "fe_inv"), ("key generation", "mul_base"), ("signing", "ecdsa_sign"), ("ECDH, stored\ntables", "ecdh_with"),
                                                               ("ECDH", "ecdh_key"), ("eight signatures", "sign8"))]
print(D)
B, G, O = P['blue'], P['green'], P['orange']
s = SVG(540, 600, aria="Detection limits of the timing test")
y = s.title("Detection limit of the timing test,\nby operation and backend",
            "Smallest delay that the test detects; one mark per backend.\nHollow: scalar code. Filled: vector code. Ice Lake.")
x0, x1, lo, hi = 150, 498, .1, 1000
X = lambda v: x0 + (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (x1 - x0)
top = y + 40; pitch = 62; bot = top + pitch * len(D) - 14
for v in (.1, 1, 10, 100, 1000):
    s.line(X(v), top - 6, X(v), bot, color=P['rule']); s.line(X(v), bot, X(v), bot + 4, color=P['line'])
    s.text(X(v), bot + 21, "%g" % v, size=15.5, color=P['sub'], anchor="middle")
s.line(x0, bot, x1, bot, color=P['line'])
for i, (name, a, b) in enumerate(D):
    yy = top + i * pitch
    for j, part in enumerate(name.split("\n")):
        s.text(24, yy + 24 + 19 * j - 9 * name.count("\n"), part, size=16)
    for vals, col, dy in ((a, B, 5), (b, G, 33)):
        s.line(X(min(vals)[0]), yy + dy, X(max(vals)[0]), yy + dy, color=col, w=1.2)
        seen = []      # marks that would hide each other stand above and below the line
        for v, scalar in vals:
            off = next(o for o in (0, -8, 8, -16) if all(o != q or abs(X(v) - x) > 7 for x, q in seen)); seen.append((X(v), off))
            s.circle(X(v), yy + dy + off, 3.6, fill="white" if scalar else col, stroke=col, sw=1.4)
s.text(X(.5) + 62, top + 10.5, "P-384", size=15.5, color=B, bold=True)
s.text(X(.5) + 62, top + 38.5, "P-521", size=15.5, color=G, bold=True)
s.text(x1, bot + 43, "core cycles per call", size=15.5, color=P['sub'], anchor="end")
s.h = int(bot + 58)
s.save("13-power")
