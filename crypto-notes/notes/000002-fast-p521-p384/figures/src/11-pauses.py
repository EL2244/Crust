# Data: bench/clock/results/*/pauses.csv, written by pauses.sh and pauses.py.
import math
from kit import *
from server_cost import load, HOSTS
B, O, V, K, SUB = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub']
D = load()
COLS = (("P-384", 62, 105, 1100, (125, 250, 500, 1000)), ("P-521", 322, 165, 1500, (200, 400, 800)))
LINES = (("aws-lc", "AWS-LC", P['g3'], 2.2, None), ("small-mulx", "mulx", P['green'], 2, None), ("small-avx2", "avx2", P['purple'], 2, None),
         ("small-ifma128", "ifma128", B, 2.2, None), ("small-ifma256", "ifma, 256 bits", O, 4.2, None), ("small-ifma512", "ifma, 512 bits", V, 1.8, None),
         ("small-unfenced", "selected, no fences", K, 1.5, "5 4"), ("small", "selected", K, 1.8, None))
ON = {"Cascade Lake": {"small-mulx": "small-no-routines", "small-avx2": "small-avx2-routines"}}
s = SVG(540, 1000, "Server cost of ECDH in the C implementation against the time between calls, on five processors.")
s.title("Server cost of ECDH against\nthe time between calls", "Thousands of cycles per call, including the slowdown of later\nwork, against milliseconds of other work between calls.")
W, H = 190, 128
y = 140
for i, (_, name, col, w, dash) in enumerate(tuple(LINES[j] for j in (7, 3, 2, 6, 4, 1)) + (("", "selected, kept warm", K, 2, "1 5"), LINES[5], LINES[0])):
    x, yy = (24, 226, 396)[i % 3], y + 23 * (i // 3)
    s.poly([(x, yy - 5), (x + 26, yy - 5)], color=col, w=w, dash=dash, cap="round"); s.text(x + 33, yy, name, size=15.5, color=SUB)
y += 82
for c in COLS: s.text(c[1] + W, y, c[0], size=16, bold=True, anchor="end")
y -= 18
for cpu in HOSTS:
    s.text(24, y + 18, cpu, size=16, bold=True); top = y + 30
    for curve, x0, lo, hi, ticks in COLS:
        fx = lambda t: x0 + W * math.log10(t / .03) / 2
        fy = lambda v: top + H - H * math.log10(v / lo) / math.log10(hi / lo)
        line = lambda scenario, key: [(fx(t), fy(v)) for t, v in sorted(D[cpu, scenario, curve, "ecdh", key].items()) if t]
        for v in ticks:
            s.line(x0, fy(v), x0 + W, fy(v), color=P['rule']); s.text(x0 - 6, fy(v) + 5, str(v), size=15.5, color=P['faint'], anchor="end")
        assert all(abs(v / 60 - 1) < .06 for v in D[cpu, "scalar", curve, "ecdh", "control"].values())
        for key, _, col, w, dash in LINES:
            d = line("scalar", ON.get(cpu, {}).get(key, key))
            assert all(top <= v <= top + H for _, v in d)
            if d and (key, cpu) != ("small-unfenced", "Ice Lake"): s.poly(d, color=col, w=w, dash=dash, cap="round")      # no fences there
        if cpu == "Ice Lake": s.poly(line("copy", "small"), color=K, w=2, dash="1 5", cap="round")
    y = top + H + 8
for c in COLS:
    fx = lambda t: c[1] + W * math.log10(t / .03) / 2
    s.line(c[1], y, c[1] + W, y, color=P['outline'])
    for t, l in ((.03, "0.03"), (.1, ""), (.3, "0.3"), (1, "1"), (3, "3")):
        s.line(fx(t), y, fx(t), y + 4, color=P['outline'])
        if l: s.text(fx(t), y + 21, l, size=15.5, color=SUB, anchor="start" if t == .03 else "end" if t == 3 else "middle")
s.h = int(y + 38)
s.save("11-pauses")
