from kit import *
# (label, lower bound, best known, standing of the bound)
ROWS = [("multiplications", [("$X′, N′$", 5, 5, "L"), ("$X′, N′, Z′$", 6, 6, "L"), ("$X′, N′, L′$", 6, 6, "L"), ("all four outputs", 7, 7, "L"),
                      ("$a$ = −3", 7, 7, "L"), ("two doublings", 10, 14, "L"), ("two rounds, no scale", 7, 7, "A")]),
        ("reductions", [("all four outputs", 6, 6, "L"), ("fixed $a$, free $b$", 6, 6, "L"), ("two doublings", 10, 12, "L")]),
        ("rounds", [("from $x$, $y$", 2, 2, "L")])]
COL = dict(L=P['green'], A=P['blue'])
s = SVG(540, 600, "Lower bounds and best known counts of multiplications, reductions and rounds for a doubling.")
s.title("Lower bounds and best known counts\nfor one and two doublings", "Programs without division, on the state $(X, N, Z, L)$ unless noted.\nSolid squares: lower bound.\nOpen squares: gap up to the best formula known to us.")
x0, u, rh = 190, 20, 28; y = 170
for x, t, st in ((x0, "in Lean", 'L'), (x0+110, "argued", 'A')): s.rect(x, y-13, 14, 14, fill=COL[st]); s.text(x+20, y, t, size=15.5, color=COL[st], bold=True)
y -= 16
for name, rows in ROWS:
    y += 18
    if name != "multiplications": s.rule(y); y += 24
    else: y -= 2
    s.text(24, y, name, size=15.5, color=P['faint'], bold=True, caps=True); y += 2
    for lab, lo, hi, st in rows:
        y += rh; s.rich(24, y, lab, size=16)
        for k in range(1, hi+1):
            x = x0 + u*(k-1)
            if k <= lo: s.rect(x, y-14, u-4, u-4, fill=COL[st])
            else: s.rect(x+.6, y-13.4, u-5.2, u-5.2, stroke=P['sub'], sw=1.2, dash="3 2")
        s.text(x0+u*hi+4, y, str(hi) if lo == hi else f"{lo}–{hi}", size=15.5, color=P['sub'])
s.h = y + 24
s.save("D-gaps")
