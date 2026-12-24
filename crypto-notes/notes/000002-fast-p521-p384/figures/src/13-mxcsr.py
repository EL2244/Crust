"""Figure 13-mxcsr: extra cycles of a burst of 16 independent 256-bit multiplications, by operand and MXCSR (Ice Lake)."""
import csv, os, math
from kit import *
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../bench/uarch/results/")
K = {}      # kernel -> word -> class -> cycles for 8 bursts against random words
for r in csv.DictReader(open(R + "mxcsr.csv")):
    if r["processor"] == "Ice Lake" and r["core"] == "quiet":
        K.setdefault(r["kernel"], {}).setdefault(r["mxcsr"], {"base": float(r["base_cycles"]), "random": 0.0})[r["class"]] = float(r["d_mean"])
O, B = P['orange'], P['blue']
s = SVG(540, 640, aria="Extra cycles of vector multiplications by operand class and MXCSR word")
y = s.title("Operand-dependent timing of vector integer\nmultiplications, by MXCSR value",
            "Extra cycles per burst of 16 multiplications, 256 bits, Ice Lake.\nRow labels: class of the operand as a double-precision number.")
bx, bw = 24, 3.0                      # the 64 bits of a lane, bit 63 at the left
xb = lambda i: bx + (63 - i) * bw     # left edge of bit i
cx = [238 + 49 * j + (10 if j > 2 else 0) for j in range(6)]
words = ("0x1f80", "0x1fa0", "0x1fbf"); kern = ("vpmuludq256", "vpmadd52_256")
y += 40
for g, name in enumerate(("vpmuludq", "vpmadd52")): s.text(cx[3 * g + 1], y, name, size=16, bold=True, anchor="middle")
y += 24
for j in range(6):
    w = int(words[j % 3], 16); s.text(cx[j], y, words[j % 3][2:], size=15.5, color=P['sub'], anchor="middle")
    for f in range(6):               # the six exception flags, bit 5 (precision) at the left
        on = w >> (5 - f) & 1; s.rect(cx[j] - 21 + f * 7, y + 7, 6, 9, fill=B if on else "white", stroke=B, sw=.8)
s.text(208, y, "MXCSR", size=15.5, color=P['sub'], anchor="end")
s.text(208, y + 17, "flags set", size=15.5, color=B, bold=True, anchor="end")
y += 44
s.text(xb(62) - 3, y - 3, "exponent field", size=15.5, color=P['vermil'], bold=True)
rows = [("zero", "zero", 0, 0), ("limb28", "28-bit limb: subnormal", 28, 1), ("limb52", "52-bit limb: subnormal", 52, 1),
        ("random", "random word: normal", 64, 1), ("ones", "all ones: NaN", 64, 2)]
y += 10; pitch = 58
import random; rnd = random.Random(5)
for key, label, n, mode in rows:
    s.rect(bx, y, 64 * bw, 14, fill="white", stroke=P['g3'], sw=.9)
    for i in range(n):
        if mode == 2 or i == n - 1 or rnd.random() < .5: s.rect(xb(i), y, bw, 14, fill=P['g1'])
    for xx in (xb(62), xb(51)):
        if n == 64: s.line(xx, y, xx, y + 14, color="white", w=3.4)
        s.line(xx, y - 4, xx, y + 18, color=P['vermil'], w=1.4)
    s.text(bx, y + 35, label, size=15.5)
    s.line(cx[0] - 20, y + 43, 516, y + 43, color=P['rule'])
    for j in range(6):
        c = K[kern[j // 3]][words[j % 3]]; d = {k: v for k, v in c.items() if k != "base"}
        # the fastest class runs as fast as every class does at 0x1fbf
        assert abs(c["base"] + min(d.values()) - K[kern[j // 3]]["0x1fbf"]["base"]) < 6
        v = (d[key] - min(d.values())) / 8
        if v < .05: s.line(cx[j] - 4, y + 14, cx[j] + 4, y + 14, color=P['g3'], w=1.6)
        else:
            s.circle(cx[j], y + 14, 9.2 * math.sqrt(v), fill=P['orangeWash'], stroke=O, sw=1.4)
            s.text(cx[j], y + 19.5, "%.1f" % v, size=15.5, anchor="middle")
    y += pitch
s.h = int(y + 2)
s.save("13-mxcsr")
