from kit import *
from server_cost import load
import math as M
B, V, K, SUB = P['blue'], P['vermil'], P['ink'], P['sub']
# backend, limbs on the chain, (elements side by side, lanes each), doubling, layout, build timed in bench/clock/pauses.sh (code/small/MACHINE.md, the heads of the generator files)
T = {"P-384": ([("portable", "6×64", (1,1), "plane", "comb 6", "portable"), ("mulx", "6×64", (1,1), "plane", "comb 6", "mulx"), ("ifma128", "8×48", (2,1), "plane", "comb 6", "ifma128"),
                ("avx2", "16×24", (4,1), "plane", "comb 6", "avx2"), ("ifma", "8×48", (4,1), "plane", "comb 6", "selected")],
               [("mulx", "6×64", (1,1), "4M + 4S", "window", "mulx-routines"), ("ifma*", "8×48", (1,4), "5M + 3S", "comb 4", None)]),
     "P-521": ([("portable", "9×58", (1,1), "plane", "comb 6", "portable"), ("mulx", "9×58", (1,1), "plane", "comb 6", "mulx"), ("ifma128", "11×48", (2,1), "plane", "comb 6", "ifma128"),
                ("avx2", "18×29", (4,1), "plane", "comb 6", "avx2"), ("ifma", "11×48", (4,1), "plane", "comb 6", "selected")],
               [("mulx", "9×58", (1,1), "7 mult.", "window", "mulx-routines"), ("avx2*", "9×58", (1,4), "7 mult.", "paired", None), ("ifma*", "11×48", (1,4), "7 mult.", "paired", None)])}
L = load(); cost = lambda c, lib: tuple(L["Ice Lake", "scalar", c, "ecdh", lib][ms] for ms in (.03, 3))
D = {c: [[r[:5] + (cost(c, "small" if r[5] == "selected" else "small-" + r[5]) if r[5] else (None, None)) for r in z] for z in T[c]] for c in T}
timed = lambda c: [r for z in D[c] for r in z if r[5]]
assert all(min(timed(c), key=lambda r: r[5])[0] == "ifma" and min(timed(c), key=lambda r: r[6])[0] == "ifma128" for c in D)
s = SVG(540, 800, "Table of the designs for [k]P on x86-64 in the C and Rust implementations: limbs, lane assignment, doubling and layout, with the cost of ECDH on Ice Lake at 0.03 ms and 3 ms between calls.")
s.title("Design and cost of $[k]P$ on x86-64", None)
s.rich(24, 63, "Right: server cost of one ECDH on an Ice Lake core,", size=15.5, color=SUB)
s.text(24, 84, "in thousand cycles, with", size=15.5, color=SUB)
s.circle(210, 78.5, 4.6, fill=B); s.text(220, 84, "0.03 ms", size=15.5, color=B, bold=True); s.text(285, 84, "or", size=15.5, color=SUB)
s.rect(310.6, 70.5, 2.8, 16, fill=V); s.text(322, 84, "3 ms", size=15.5, color=V, bold=True); s.text(362, 84, "between calls.", size=15.5, color=SUB)
cx = dict(name=24, limbs=104, lanes=166, dbl=222, shape=302); ax0, ax1 = 384, 511
X = lambda v: ax0 + (ax1-ax0)*M.log(v/90)/M.log(1500/90)
y = 124
for k, t in (("limbs", "limbs"), ("lanes", "lanes"), ("dbl", "doubling"), ("shape", "layout")): s.text(cx[k], y, t, size=15.5, color=P['faint'], bold=True)
for v in (100, 300, 1000): s.text(X(v), y, f"{v:,}", size=15.5, color=P['faint'], anchor="middle")
rh = 30; u = 7; shades = [P['g1'], P['g3'], P['g1'], P['g3']]
for name, groups in D.items():
    y += 14; s.rule(y); y += 26; s.text(24, y, name, size=17, bold=True); s.text(cx['limbs'], y, "shared method", size=15.5, color=P['faint'], bold=True)
    ref = cost(name, "aws-lc")[0]; y0, y1 = y + 12, y + rh*(sum(map(len, groups)) + 1) + 10
    for v in (100, 300, 1000): s.line(X(v), y0, X(v), y1, color=P['rule'], w=1)
    s.line(X(ref), y+6, X(ref), y1, color=K, w=1.1, dash="3 3"); s.text(X(ref), y, "AWS-LC", size=15.5, color=K, anchor="middle")
    lo = min(r[5] for r in timed(name)); hi = min(r[6] for r in timed(name))
    for g, rows in enumerate(groups):
        if g: y += rh; s.text(cx['limbs'], y, "routines", size=15.5, color=P['faint'], bold=True)
        for n, limbs, (e, l), dbl, shape, a, b in rows:
            y += rh; s.text(cx['name'], y, n, size=15.5); s.text(cx['limbs'], y, limbs, size=15.5, color=SUB)
            for i in range(e):
                for j in range(l):
                    if e*l == 1: s.rect(cx['lanes']+.5, y-11.5, u-1.5, 12, stroke=P['g2'])
                    else: s.rect(cx['lanes'] + (i*l+j)*u, y-12, u - (1.6 if j == l-1 else .6), 13, fill=shades[i])
            s.text(cx['dbl'], y, dbl, size=15.5, color=K); s.text(cx['shape'], y, shape, size=15.5, color=SUB)
            if not a: continue
            s.line(X(a), y-5.5, X(b), y-5.5, color=P['g3'], w=2)
            s.dot(X(a), y-5.5, color=B, r=4.6, ring=1); s.rect(X(b)-1.4, y-13.5, 2.8, 16, fill=V)      # a stroke, so that it shows beside the disc
            for v, c, best in ((b, V, hi), (a, B, lo)):
                if v == best: s.circle(X(v), y-5.5, 10.5, stroke=c, sw=1.4)
    y += 8
y += 28; s.text(24, y, "* not timed on this core. plane: slope plane; comb 6:\nsix bases, one sign per base; comb 4: run-time comb, bases\nfrom the plane; window: single table; paired: paired windows", size=15.5, color=SUB)
s.h = int(y + 58)
s.save("00-design")
print(" ".join(c + ": " + "; ".join(", ".join(f"{r[0]} {r[5]:,.0f} and {r[6]:,.0f}" for r in z if r[5]) for z in D[c]) + ", AWS-LC {:,.0f} and {:,.0f}.".format(*cost(c, "aws-lc")) for c in D))
