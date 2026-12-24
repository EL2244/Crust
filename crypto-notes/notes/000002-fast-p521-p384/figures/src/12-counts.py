# Changes of formula or of field layout in kernels built and searched alike: the change of the port bound against the change in cycles.
from kit import *
from ablations import rows
B, O, K, SUB, GR = P['blue'], P['vermil'], P['ink'], P['sub'], P['green']
CORE = "Ice Lake"
def pairs(comparison, keep=lambda r: True):
    R = [r for r in rows("vector", comparison=comparison) if r["core"] == CORE and r["bound"]]
    base = {(r["curve"], r["backend"], r["op"]): r for r in R if r["form"] == r["base"]}
    return [(100 * (float(r["bound"]) / float(b["bound"]) - 1), 100 * (float(r["ratio_cycles"]) - 1)) for r in R if r["form"] != r["base"] and keep(r) for b in [base[r["curve"], r["backend"], r["op"]]]]
D = {"independent point/field operations": (B, pairs("points") + pairs("additions") + pairs("fields")),
     "chain, 4 multiplications per round": (P['sky'], pairs("family", lambda r: r["at_once"] == "4")),
     "chain, 1 or 2 per round": (GR, pairs("family", lambda r: r["at_once"] in "12"))}
lo, hi = -40, 30
D = {k: (c, [p for p in v if lo <= min(p) and max(p) <= hi]) for k, (c, v) in D.items()}
n = [p for _, q in D.values() for p in q]; gain = [p for p in n if p[0] < -3]
s = SVG(540, 620, f"Measured change in cycles against change in the port bound, for {len(n)} changes of formula or field representation on {CORE}.")
SHAPE = {B: [(-1, -1), (1, -1), (1, 1), (-1, 1)], P['sky']: [(0, -1.2), (1.2, 0), (0, 1.2), (-1.2, 0)], GR: [(0, -1.25), (1.15, .8), (-1.15, .8)]}      # shapes tell the groups apart without red or green cones
def mark(x, y, c, halo=False, r=4.2):
    k, w = ("white", 2.2) if halo else (c, 0)
    s.poly([(x + r*u, y + r*v) for u, v in SHAPE[c]], color=k, w=w, fill=k, closed=True)
s.title("Measured and predicted change in cycles", "Each mark: a change of formula or representation, " + CORE + ".\nDiagonal: measured change equals change in port bound.")
x0, x1, y0, y1 = 84, 500, 534, 118
X = lambda v: x0 + (x1-x0)*(v - lo)/(hi - lo); Y = lambda v: y0 + (y1-y0)*(v - lo)/(hi - lo)
s.rect(X(lo), Y(hi), X(0) - X(lo), Y(0) - Y(hi), fill=P['wash'])
lab = lambda v: ("−" if v < 0 else "+" if v > 0 else "") + str(abs(v))
for v in range(lo, hi + 1, 10):
    s.text(X(v), y0 + 24, lab(v), size=15.5, color=P['faint'], anchor="middle"); s.text(x0 - 10, Y(v) + 5, lab(v), size=15.5, color=P['faint'], anchor="end")
    s.line(X(v), y0, X(v), y0 + 4, color=P['outline']); s.line(x0 - 4, Y(v), x0, Y(v), color=P['outline'])
s.line(X(lo), Y(0), X(hi), Y(0), color=P['line']); s.line(X(0), Y(-18), X(0), Y(hi), color=P['line']); s.line(X(lo), Y(lo), X(hi), Y(hi), color=P['outline'], w=1.2)
for c, pts in D.values():
    for a, b in pts: mark(X(a), Y(b), c, True); mark(X(a), Y(b), c)
s.text(X(lo) + 12, Y(hi) + 26, "predicted gain, measured loss", size=15.5, color=SUB)
for i, (name, (c, pts)) in enumerate(D.items()):
    mark(X(-12), Y(-27) + 25*i - 5, c); s.text(X(-12) + 14, Y(-27) + 25*i, name, size=15.5, color=SUB)
s.text((x0 + x1)/2, y0 + 52, "change in port bound, %", size=15.5, color=SUB, anchor="middle")
s.text(36, (y0 + y1)/2, "measured change in cycles, %", size=15.5, color=SUB, anchor="middle", rotate=-90)
s.h = y0 + 74
for k, (_, q) in D.items(): print(k, len(q), "median distance from the line", sorted(abs(a - b) for a, b in q)[len(q) // 2])
print(len(n), "changes;", len(gain), "counted over 3% faster, of which", sum(b < 0 for a, b in gain), "read faster;", sum(abs(a - b) <= 5 for a, b in n), "within five points of the line")
s.save("12-counts")
for k, (_, q) in D.items(): print(k, len(q), "counted over 3% faster", sum(a < -3 for a, b in q), "of these faster", sum(a < -3 and b < 0 for a, b in q), "within five points", sum(abs(a - b) <= 5 for a, b in q))
