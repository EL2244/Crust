"""Figure 13-model: the constant-time rule describes the instruction stream; what happened above and below it."""
import csv, math, os, statistics
from kit import *
O, V, B, K = P['orange'], P['vermil'], P['blue'], P['g1']
s = SVG(540, 800, aria="Sources of data-dependent timing in the compiler and in the processor core that the constant-time rule on the instruction stream does not cover, with their mitigations")
y = s.title("Timing effects outside the constant-time\nrule, and their mitigations",
            "Orange: difference without mitigation. Grey bar: bound or detection\nlimit with mitigation. Test loops, Ice Lake.")
def band(y, name, gloss):
    s.text(24, y, name, size=15.5, color=P['faint'], bold=True, caps=True); s.text(516, y, gloss, size=15.5, color=P['sub'], anchor="end"); return y
y = band(y + 40, "compiler", "mitigation") + 26
s.text(24, y, "turns masks into branches", size=15.5); s.text(516, y, "value barriers or assembly", size=15.5, color=K, bold=True, anchor="end")
y += 22; s.rect(24, y, 492, 40, fill=P['blueWash'])
s.text(270, y + 26, "no secret-dependent branch, address or division", size=16, color=B, bold=True, anchor="middle")
# core: largest difference seen, and the bound after the remedy
y = band(y + 74, "processor core", "mitigation")
x0, x1, lo, hi = 40, 500, .1, 300
X = lambda v: x0 + (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (x1 - x0)
# the test loop is the sweep of figure 13-reload: a reading shows above one cycle and six errors; the bar is the median of that limit
W = [r for r in csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/uarch/results/reload-sweep.csv")))
     if r["processor"] == "Ice Lake" and r["core"] == "quiet" and r["class"] != "random2"]
sweep = lambda form: [(abs(float(r["d_mean"])), max(1, 6 * float(r["err_mean"]))) for r in W if r["form"] == form]
assert not any(m > t for m, t in sweep("index"))
loop, limit = round(max(m for m, t in sweep("plain") if m > t)), round(statistics.median(t for m, t in sweep("index")), 1)
# eight bursts of 16 multiplications (figure 13-mxcsr): the largest difference from random words without the flags, and with them
M = [r for r in csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/uarch/results/mxcsr.csv")))
     if r["processor"] == "Ice Lake" and r["core"] == "quiet" and r["kernel"] in ("vpmuludq256", "vpmadd52_256") and r["class"] != "random2"]
most = lambda word: max(abs(float(r["d_mean"])) for r in M if r["mxcsr"] == word)
# one fused multiply-add of 256 bits with a subnormal operand, less one with normal operands
Q = {r["test"]: float(r["cycles_each"]) for r in csv.DictReader(l for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/uarch/results/prices-ice-lake.csv")) if l[0] != "#") if r["mode"] == "subnormal"}
rows = [("vector multiplications", round(most("0x1f80")), max(most("0x1fbf"), .1), "set MXCSR flags"),
        ("reload of a stored word", loop, limit, "indexed load"),
        ("subnormal operand", round(Q["fma_operand_256"] - Q["fma_normal_256"]), None, "no floating point on secrets")]
y += 34; yt = y - 18; pitch = 56
for v in (.1, 1, 10, 100): s.line(X(v), yt + 24, X(v), yt + pitch * len(rows) + 4, color=P['grid'])
for name, a, b, fix in rows:
    s.text(24, y, name, size=15.5, halo=True); s.text(516, y, fix, size=15.5, color=K, bold=True, anchor="end", halo=True)
    yy = y + 19
    if b: s.line(x0 - 10, yy, X(b), yy, color=P['g4'], w=7); s.line(X(b) + 2, yy, X(a) - 6, yy, color=P['g3'], w=1.1, dash="2 3")
    s.circle(X(a), yy, 5.5, fill=O, stroke=O, sw=1.6)
    s.text(X(a) + 11, yy + 5.5, "%g" % a, size=15.5, halo=True)
    y += pitch
y -= 14; s.line(x0 - 10, y, 516, y, color=P['line'])
for v in (.1, 1, 10, 100): s.line(X(v), y, X(v), y + 4, color=P['line']); s.text(X(v), y + 21, "%g" % v, size=15.5, color=P['sub'], anchor="middle")
s.text(516, y + 43, "difference in cycles", size=15.5, color=P['sub'], anchor="end")
y += 60; s.rule(y)
y = band(y + 28, "not covered", "") + 14
for i, t in enumerate(("power, frequency", "speculation", "prefetchers")):
    s.rect(24 + i * 168, y, 156, 32, stroke=P['g3'], dash="4 3"); s.text(24 + i * 168 + 78, y + 21, t, size=15.5, color=P['sub'], anchor="middle")
s.h = int(y + 52)
s.save("13-model")
