from kit import *
from clock_data import weighted, weights
B, O, V, K, SUB = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub']
# Data: bench/clock, the mixtures that start at the full clock, and the weights and line that fit.py fits to them; x, y = 128, 256 bits, s = 64-bit scalar
WT = {"Ice Lake": weights("ice-lake"), "Cascade Lake": weights("cascade-lake")}
LINE = {cpu: w.pop("line") for cpu, w in WT.items()}
R = []
for cpu, groups in (("Ice Lake", ("rule5", "fine5")), ("Cascade Lake", ("rule4",))):
    for (m,), (share, n) in {k: v for g in groups for k, v in weighted(cpu.lower().replace(" ", "-"), g, ("mixture",), "share_stepped").items()}.items():
        if m == "nothing" or "smulx" in m or "ydirty" in m: continue      # as in the fit
        parts = [(float(a), k) for a, k in (t.split() for t in m.split('+'))]
        if 'xmadd' in m and not any(k[0] == 'y' for a, k in parts): continue      # 128 bits alone never step
        R.append((cpu, parts, sum(a * WT[cpu].get(k, 0) for a, k in parts), share, m))
ice = [q for q in R if q[0] == "Ice Lake"]
assert all((q[3] > .5) == (q[2] > LINE["Ice Lake"]) for q in ice if not .2 < q[3] < .8)      # the line separates them
s = SVG(540, 800, "Weighted sum of multiplications, loads and stores per cycle, and whether the clock frequency drops.")
s.title("Frequency drop after short bursts against\nweighted 256-bit operations per cycle", "Counts are multiplied by fitted weights. Filled: frequency drops.")
x0, k = 146, 140; fx = lambda v: x0 + k * v
hue = lambda n: P['g1'] if n[1:] in ("madd", "mul", "fma") else B if n.endswith("store") else P['sky']
y = 126; s.text(516, y + 5, "weights on Ice Lake", size=15.5, color=SUB, anchor="end")
for n, t in (("ymul", "multiply"), ("ystore", "store"), ("yload", "load")):
    w = WT["Ice Lake"][n]; s.text(24, y + 5, t, size=15.5, color=hue(n) if n != "yload" else "#2f8fc6", bold=True); s.rect(fx(0), y - 7, k * w, 14, fill=hue(n)); s.text(fx(w) + 7, y + 5, f"{round(w, 2):g}", size=15.5, color=SUB); y += 22
s.text(24, y + 5, "add, shuffle", size=15.5, color=SUB); s.text(fx(0) + 16, y + 5, "0", size=15.5, color=SUB)
y += 34; ytop = y - 12
s.text(516, y - 16, "drop", size=15.5, color=V, bold=True, anchor="end"); s.text(fx(LINE["Ice Lake"]), y - 20, f"{LINE['Ice Lake']:.2f}", size=16, color=V, bold=True, anchor="middle")
show = ["2 ymadd", "2 ymadd+0.5 yload", "2 ymadd+0.75 yload", "2 ymadd+0.125 ystore", "2 ymadd+0.375 ystore", "1.75 ymadd+1 yload", "1.75 ymadd+1.5 yload", "1.5 ymadd+1 yload+0.375 ystore", "1.5 ymadd+1 yload+0.75 ystore"]
for i, m in enumerate(show):
    q = next(q for q in ice if q[4] == m); z = 0
    for a, n in q[1]:
        w = a * WT["Ice Lake"][n]; s.rect(fx(z), y - 7, k * w - 1, 14, fill=hue(n)); z += w
    s.text(x0 - 10, y + 5, " + ".join(f"{a:g}" for a, n in q[1]), size=15.5, color=SUB, anchor="end")
    hot = q[3] > .5; s.circle(506, y, 5, fill=V if hot else "white", stroke=V if hot else P['g1'], sw=1.3)
    y += 20 if i in (1, 3, 5, 7) else 28
# all mixtures, on the same axis: share of bursts after which the clock fell
gx = fx; H = 96; y += 8
for cpu in ("Ice Lake", "Cascade Lake"):
    d = [q for q in R if q[0] == cpu]; fy = lambda p: y + H - H * p; ice_ = cpu == "Ice Lake"
    s.text(24, fy(.5) - 4, cpu, size=16, bold=True); s.text(24, fy(.5) + 16, f"{len(d)} mixtures", size=15.5, color=SUB)
    for p, l in ((0, "0"), (1, "1")): s.line(gx(0), fy(p), gx(2.5), fy(p), color=P['rule']); s.text(x0 - 12, fy(p) + 5, l, size=15.5, color=P['faint'], anchor="end")
    s.line(gx(LINE[cpu]), ytop if ice_ else fy(1) - 8, gx(LINE[cpu]), fy(0) + 8, color=V, w=1.4)
    if not ice_: s.text(gx(LINE[cpu]) + 14, fy(.5) + 5, f"{LINE[cpu]:.2f}", size=16, color=V, bold=True); s.text(gx(LINE[cpu]) + 60, fy(.5) + 5, "weights fitted to this core", size=15.5, color=SUB)
    for q in d: s.circle(gx(q[2]), fy(q[3]), 3, fill=V if q[3] > .5 else "white", stroke=V if q[3] > .5 else P['g1'], sw=1)
    if ice_: s.text(gx(0) + 4, fy(.5) - 4, "fraction of bursts followed\nby a frequency drop", size=15.5, color=SUB)
    y += H + 34
y -= 12
y -= 8
for v in (0, .5, 1, 1.5, 2, 2.5):
    s.line(gx(v), y, gx(v), y + 4, color=P['outline']); s.text(gx(v), y + 21, f"{v:g}", size=15.5, color=SUB, anchor="middle" if v < 2.5 else "end")
s.line(gx(0), y, gx(2.5), y, color=P['outline']); s.text(gx(1.25), y + 42, "weighted operations per cycle", size=15.5, color=SUB, anchor="middle")
s.h = int(y + 58)
s.save("11-rule")
