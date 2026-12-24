# The same operations in four instruction schedules: one doubling, per cent above the bound by ports.
from kit import *
from ablations import rows
B, O, K, SUB = P['blue'], P['vermil'], P['ink'], P['sub']
R = rows("vector", comparison="orders"); CORE = "Ice Lake"
STAGE = [("plain", "as written (formula order)"), ("list", "list scheduling, best of many"), ("model", "annealing on a model"), ("timed", "timed search, 150 s")]
G = [("P-384", "IFMA-256", "slope plane"), ("P-384", "IFMA-512", "5M + 3S, stored line"), ("P-521", "IFMA-256", "seven multiplications"), ("P-521", "IFMA-512", "2M + 6S")]
s = SVG(540, 700)
s.title("Doubling kernels under four schedules", f"One doubling on {CORE}. Bar: percent above the port bound.\nNumber: cycles.")
top = 100; x0, x1 = 246, 462; X = lambda v: x0 + (x1-x0)*min(v, top)/top
y = 120; ticks = range(0, top + 1, 25); alt = []
for v in ticks: s.text(X(v), y, f"{v}%" if v == top else str(v), size=15.5, color=P['faint'], anchor="middle")
for c, b, name in G:
    z = {r["form"]: r for r in R if (r["curve"], r["backend"], r["core"]) == (c, b, CORE)}; bound = float(z["timed"]["bound"])
    y += 36; s.text(24, y, f"{c}, {b}, {name}", size=16, bold=True); s.text(516, y, f"bound {bound:.0f}", size=15.5, color=SUB, anchor="end")
    for v in ticks: s.line(X(v), y + 10, X(v), y + 26*len(STAGE) + 8, color=P['outline'] if v == 0 else P['rule'], w=1)
    for k, t in STAGE:
        y += 26; u = float(z[k]["cycles"]); p = 100*(u/bound - 1); on = k == "timed"
        s.text(24, y, t, size=15.5, color=B if on else SUB, bold=on); s.rect(X(0), y - 13, X(p) - X(0), 15, fill=B if on else P['g3'])
        s.text(X(p) + 7, y, f"{u:.0f}", size=15.5, color=SUB, halo=True)
    alt.append(f"{c} {b}, bound {bound:.0f}: " + ", ".join(f"{t} {float(z[k]['cycles']):.0f}" for k, t in STAGE))
s.h = int(y + 30); s.aria = "Cycles of one doubling under four instruction schedules of the same operations. " + ". ".join(alt) + "."
print(s.aria); s.save("12-orders")
