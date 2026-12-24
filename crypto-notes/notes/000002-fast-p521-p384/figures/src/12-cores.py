# Schedules searched on one core and timed on another.
from kit import *
from ablations import rows
B, O, GR, SUB = P['blue'], P['vermil'], P['green'], P['sub']
R = rows("carried")
CORE = {"ice-lake": ("Ice Lake", B), "granite-rapids": ("Granite Rapids", GR), "zen-4": ("Zen 4", O)}
NAME = {"plane-dbl-one-sum-4m4s": "slope plane", "dbl-line3-5m3s": "5M + 3S", "dbl-tangent-uvf-4m3s": "seven mult.", "dbl-six-2m6s": "2M + 6S"}
def mark(x, y, core, r=4.8):      # shapes tell the cores apart without red or green cones
    c = CORE[core][1]
    if core == "ice-lake": s.dot(x, y, color=c, r=r, ring=1.2)
    elif core == "granite-rapids": s.rect(x - r - 1.2, y - r - 1.2, 2*r + 2.4, 2*r + 2.4, fill="white"); s.rect(x - r, y - r, 2*r, 2*r, fill=c)
    else: s.poly([(x, y - r*1.45), (x + r*1.35, y + r*.95), (x - r*1.35, y + r*.95)], color="white", w=1.2, fill=c, closed=True)
s = SVG(540, 700)
y = s.title("Schedules searched on one core\nand timed on another", "Time of one doubling, in percent above the schedules\nsearched on the core that runs it. Medians of three searches.")
y += 34; x = 24; s.text(x, y, "searched on", size=15.5, color=SUB); x += 104
for k, (n, c) in CORE.items(): mark(x + 5, y - 5, k); s.text(x + 17, y, n, size=15.5, color=c, bold=True); x += 42 + 8.6*len(n)
low, top, a, b = -5, 16, 250, 510; X = lambda v: a + (b - a)*(v - low)/(top - low); alt = []
for on, (name, _) in CORE.items():
    y += 38; s.text(24, y, "timed on " + name, size=16, bold=True)
    s.rect(X(-5), y + 10, X(5) - X(-5), 28*len(NAME) + 2, fill=P['g6'])
    for v in range(low, top, 5): s.line(X(v), y + 10, X(v), y + 28*len(NAME) + 12, color=P['outline'] if v == 0 else P['rule'])
    said = []
    for op, label in NAME.items():
        q = [r for r in R if (r["base"], r["op"]) == (on, op) and r["form"] != on]
        y += 28; s.text(24, y, f"{q[0]['curve']}, {q[0]['backend'][5:]} bits, {label}", size=15.5, color=SUB)
        near = abs(float(q[0]["ratio"]) - float(q[1]["ratio"])) < 0.008
        for i, r in enumerate(q): mark(X(100*float(r["ratio"]) - 100), y - 5 + near*(12*i - 6), r["form"])
        said.append(" and ".join(f"{100*float(r['ratio']) - 100:.0f}" for r in q))
    alt.append(f"On {name}, for schedules from {' and '.join(CORE[r['form']][0] for r in q)}: " + "; ".join(said))
y += 34
for v in range(low, top, 5): s.text(X(v), y, f"{v}%" if v == 15 else str(v).replace("-", "−"), size=15.5, color=P['faint'], anchor="middle")
y += 26; s.text(24, y, "Shaded: within 5%, the resolution of such comparisons.", size=15.5, color=SUB)
s.h = int(y + 24); s.aria = "Time of four doubling kernels under schedules searched on another core, in percent above those searched on the core that runs them. " + ". ".join(alt) + "."
print(s.aria); s.save("12-cores")
