import csv, os, math, collections
from kit import *
B, V, K, SUB = P['blue'], P['vermil'], P['ink'], P['sub']
D = collections.defaultdict(list)
for r in csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data/11-decode.csv"))):
    D[r['processor'], r['bits']].append((int(r['loop_bytes']) / 1024, float(r['cycles_alone_median']), float(r['cycles_shared_q02'])))
s = SVG(540, 620, "Time divided by the port bound against loop size, for the same instructions at 128 and at 512 bits.")
s.title("Loop time relative to the port bound\nagainst loop size", "The loop repeats three independent instructions in 20 bytes.\nDashed blue: SMT sibling thread active.")
x0, W, H = 64, 340, 190; fx = lambda kb: x0 + W * math.log2(kb) / 6
y = 132
for cpu, knee in (("Cascade Lake", 4), ("Ice Lake", 6)):
    y += 16; s.text(24, y, cpu, size=16, bold=True); y += 12; fy = lambda v: y + H - H * (v - 1) / .42
    for v in (1, 1.1, 1.2, 1.3, 1.4): s.line(fx(1), fy(v), fx(64), fy(v), color=P['rule']); s.text(x0 - 8, fy(v) + 5, f"{v:g}", size=15.5, color=P['faint'], anchor="end")
    s.line(fx(1), fy(1.25), fx(64), fy(1.25), color=K, w=1, dash="3 3")
    if cpu == "Cascade Lake": s.text(fx(1) + 2, fy(1.25) - 7, "16 bytes/cycle", size=15.5, bold=True)
    s.line(fx(knee), fy(1) + 4, fx(knee), fy(1.2), color=P['g3'], w=1); s.text(fx(knee) - 6, fy(1.2) + 17, f"{knee} KiB", size=15.5, color=SUB, anchor="end")
    d, z = sorted(D[cpu, "128"]), sorted(D[cpu, "512"])
    hi = [(fx(a), fy(c)) for a, b, c in d]
    s.poly(hi, color=B, w=1.4, dash="4 3"); s.poly([(fx(a), fy(b)) for a, b, c in d], color=B, w=2.4); s.poly([(fx(a), fy(b / 1.5)) for a, b, c in z], color=V, w=2.4)
    s.text(fx(1) + 2, fy(1.1) - 8, "sibling active", size=15.5, color=B)
    s.text(fx(64) + 8, fy(d[-1][1]) + 5, "128, 256 bits", size=15.5, color=B, bold=True); s.text(fx(64) + 8, fy(1) + 3, "512 bits", size=15.5, color=V, bold=True)
    y += H + 22
y -= 8
s.line(fx(1), y, fx(64), y, color=P['outline'])
for a in (1, 2, 4, 8, 16, 32, 64): s.line(fx(a), y, fx(a), y + 4, color=P['outline']); s.text(fx(a), y + 21, str(a), size=15.5, color=SUB, anchor="middle")
s.text(fx(64) + 20, y + 21, "KiB", size=15.5, color=SUB)
s.h = int(y + 38)
s.save("11-decode")
