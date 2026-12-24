"""Figure 13-reload: store a word, run D other instructions, read it back (bench/uarch/reload.c, Ice Lake, quiet core)."""
import csv, os
from kit import *
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/uarch/results/")
def read(name): return [r for r in csv.DictReader(open(R + name)) if r["processor"] == "Ice Lake" and r["core"] == "quiet" and int(r["processes"]) >= 3]
S, F = {}, {}
for r in read("reload-sweep.csv") + read("reload-ssbd.csv"):
    key = "%s|%s|%s|Ice Lake" % ("ssbd" if r["ssbd"] == "1" else r["form"], r["call_before"], r["class"])
    S.setdefault(key, []).append((int(r["distance"]), float(r["d_mean"]), float(r["err_mean"])))
for v in S.values(): v.sort()
for r in read("reload-forms.csv") if os.path.exists(R + "reload-forms.csv") else []:
    if r["ssbd"] == "0": F.setdefault(r["form"], []).append((int(r["distance"]), r["call_before"], r["class"], float(r["d_mean"]), float(r["err_mean"])))
O, B, V, G = P['orange'], P['blue'], P['vermil'], P['g3']
s = SVG(540, 900, aria="Time of a loop of stores and reloads as a function of the words stored, the distance from store to load, and the form of the load")
y = s.title("Data-dependent timing of a loop of\nstores and reloads",
            "Difference from random words in cycles per call;\n1,920 reloads per call, Ice Lake.")
x0, x1, d0, d1 = 66, 512, 50, 410
X = lambda d: x0 + (d - d0) / (d1 - d0) * (x1 - x0)
CL = (("constant", O, "constant"), ("mask", B, "0 or −1"), ("bit1", V, "zeros with a single 1"))
lo, hi, H = -165, 110, 165
def panel(y, hist, head):
    s.text(24, y, head, size=15.5, bold=True); y += 12
    Y = lambda v: y + (hi - v) / (hi - lo) * H
    for v in (-150, -100, -50, 0, 50, 100):
        s.line(x0, Y(v), x1, Y(v), color=P['line'] if v == 0 else P['rule'])
        s.text(x0 - 8, Y(v) + 5.5, ("%+d" % v).replace("-", "−") if v else "0", size=15.5, color=P['sub'], anchor="end")
    for form in ("index", "ssbd"):
        for c, _, _ in CL:
            s.poly([(X(d), Y(m)) for d, m, e in S["%s|%s|%s|Ice Lake" % (form, hist, c)] if e < 3], color=G, w=3.4)
    for c, col, _ in CL:
        p = S["plain|%s|%s|Ice Lake" % (hist, c)]; assert all(lo < m < hi for d, m, e in p)
        s.poly([(X(d), Y(m)) for d, m, e in p], color=col, w=1.9)
    return Y, y + H
y += 38
Y, y = panel(y, "other", "plain mov, different words in the previous call")
for (c, col, name), (d, v, dy, a) in zip(CL, ((182, -135, 5, "start"), (232, 30, -4, "start"), (232, 70, -4, "start"))): s.text(X(d), Y(v) + dy, name, size=15.5, color=col, bold=True, anchor=a, halo=True)
s.text(x1, Y(-50), "grey: indexed load,\nor store bypass disabled", size=15.5, color=P['g2'], anchor="end", lh=1.2)
Y, y = panel(y + 24, "same", "plain mov, same words in the previous call")
s.line(x0, y, x1, y, color=P['line'])
for d in (100, 200, 300, 400): s.line(X(d), y, X(d), y + 4, color=P['line']); s.text(X(d), y + 21, d, size=15.5, color=P['sub'], anchor="middle")
s.text(x1, y + 42, "instructions between store and load", size=15.5, color=P['sub'], anchor="end")
y += 60; s.rule(y); y += 28
s.text(24, y, "range by load form, 16 distances from 90 to 270", size=15.5, bold=True); y += 22
assert sorted({d for v in F.values() for d, *_ in v}) == list(range(90, 271, 12))
N = [("plain", "mov r64, [rsp+d]"), ("plain_rsi", "mov r64, [rsi+d]"), ("plain32", "mov r32, [rsp+d]"), ("pop", "pop r64"), ("seg_cs", "segment prefix"), None,
     ("index", "mov r64, [rsp+zero+d]"), ("index_only", "mov r64, [rsi*1+d]"), ("add", "add r64, [rsp+d]"), ("adcx", "adcx"), ("mulx", "mulx"),
     ("cmov", "cmov"), ("vmovq_gpr", "vmovq"), ("broadcast", "vpbroadcastq")]
f0 = 226; flo, fhi = -50, 105; Z = lambda v: f0 + (v - flo) / (fhi - flo) * (x1 - f0); yt = y - 10
for it in N:
    if it is None: y += 6; continue
    k, name = it
    if k not in F: continue
    v = [m for d, h, c, m, e in F[k] if (e < 3 or abs(m) > 5 * e) and c != "random2"]; a, b = max(min(v), flo), min(max(v), fhi)
    big = max(-a, b) > 10
    s.text(f0 - 10, y + 5.5, name, size=15.5, color=P['ink'] if big else P['sub'], anchor="end")
    s.line(Z(a), y, Z(b), y, color=P['g1'] if big else G, w=7); y += 20
s.line(Z(0), yt, Z(0), y - 6, color=P['line']); s.line(f0, y - 6, x1, y - 6, color=P['line'])
for v in (-50, 0, 50, 100): s.line(Z(v), y - 6, Z(v), y - 2, color=P['line']); s.text(Z(v), y + 15, ("%+d" % v).replace("-", "−") if v else "0", size=15.5, color=P['sub'], anchor="middle")
s.h = int(y + 32)
s.save("13-reload")
