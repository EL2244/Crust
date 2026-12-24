import csv, os, collections
from kit import *
V, K, SUB = P['vermil'], P['ink'], P['sub']
D = collections.defaultdict(list)
for cpu in ("Cascade Lake", "Ice Lake", "Granite Rapids"):      # each curve against its own top, less what it reads beyond the reach
    for state, name in (("idle", "alone"), ("busy", "busy")):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"../../bench/clock/results/{cpu.lower().replace(' ', '-')}/reach-{name}.csv")
        if not os.path.exists(path): continue
        v = [(int(r['nops']), float(r['excess'])) for r in csv.DictReader(l for l in open(path) if l[0] != "#")]
        lo, hi = sum(p for n, p in v[-8:]) / 8, sum(p for n, p in v[:8]) / 8
        D[cpu, state] = [(n, min(max((p - lo) / (hi - lo), 0), 1.05)) for n, p in v]
s = SVG(540, 700, "Slowdown of scalar work against the number of no-ops between a mispredicted return and a 512-bit instruction, on three processors.")
s.title("Slowdown from a 512-bit instruction\non a mispredicted path", "Slowdown of scalar work, normalized to 1, against the number\nof no-ops between a mispredicted return and the instruction.")
x0, k = 62, .752; fx = lambda n: x0 + k * n
# the experiment: the wrong path, on the axis of the plots below
y = 152
s.dot(fx(0), y, color=K); s.text(fx(0) - 12, y + 5, "ret", size=15.5, anchor="end", bold=True)
for n in range(14, 300, 10): s.line(fx(n), y - 6, fx(n), y + 6, color=P['g3'], w=1.6)
s.rect(fx(304), y - 9, 18, 18, fill=V); s.text(fx(304) + 26, y + 5, "512-bit FMA", size=15.5, color=V, bold=True)
s.text(fx(156), y + 26, "no-ops on the mispredicted path", size=15.5, color=SUB, anchor="middle")
y = 200; H = 92
reach = lambda d: max(n for n, p in d if p > .5)      # the last distance at which the instruction still counts
for cpu in ("Cascade Lake", "Ice Lake", "Granite Rapids"):
    far = reach(D[cpu, "idle"])
    y += 16; s.text(24, y, cpu, size=16, bold=True); y += 14; fy = lambda p: y + H - H * p
    for p, l in ((0, "0"), (1, "1")): s.line(fx(0), fy(p), fx(600), fy(p), color=P['rule']); s.text(x0 - 12, fy(p) + 5, l, size=15.5, color=P['faint'], anchor="end")
    s.text(fx(far) + 14, fy(.8) + 5, str(far), size=15.5, color=V, bold=True)
    b = sorted(D[cpu, "busy"])
    for (n, p), (m, q) in zip(b, b[1:]): s.line(fx(n), fy(p), fx(m), fy(q), color=P['g2'], w=1.5, cap="round", dash="1 5" if m - n > 100 and abs(p - q) > .3 else None)      # dotted: no readings across the step
    a = sorted(D[cpu, "idle"]); cut = [i for i in range(1, len(a)) if a[i][0] - a[i - 1][0] > 100 and abs(a[i][1] - a[i - 1][1]) > .1]      # likewise
    for i, j in zip([0] + cut, cut + [len(a)]): s.poly([(fx(n), fy(p)) for n, p in a[i:j]], color=V, w=2.4)
    for i in cut: s.line(fx(a[i - 1][0]), fy(a[i - 1][1]), fx(a[i][0]), fy(a[i][1]), color=V, w=2.4, cap="round", dash="1 6")
    if cpu == "Cascade Lake":
        s.text(fx(far) + 52, fy(.8) + 5, "last distance with a slowdown", size=15.5, color=SUB)
    if cpu == "Ice Lake" and b:
        s.text(fx(262), fy(.72) + 5, "sibling idle", size=15.5, color=V, bold=True, anchor="middle"); s.text(fx(152), fy(.45) + 5, "sibling busy", size=15.5, color=P['g2'], bold=True, anchor="end")
    y += H + 18
y -= 4
s.line(fx(0), y, fx(600), y, color=P['outline'])
for n in (0, 100, 200, 300, 400, 500, 600): s.line(fx(n), y, fx(n), y + 4, color=P['outline']); s.text(fx(n), y + 21, str(n), size=15.5, color=SUB, anchor="middle" if n < 600 else "end")
s.text(fx(300), y + 42, "number of no-ops", size=15.5, color=SUB, anchor="middle")
s.h = int(y + 58)
s.save("11-reach"); print({k: reach(d) for k, d in D.items() if d})
