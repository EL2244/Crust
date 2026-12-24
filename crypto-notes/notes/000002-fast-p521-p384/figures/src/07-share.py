#!/usr/bin/env python3
# The share of the inversion in [k]G.
from kit import *
from ablations import rows
# thousand core cycles of key generation, and one inversion timed apart as a share of them (Ice Lake)
ORDER = ["portable", "mulx", "avx2", "ifma128", "ifma without routines", "ifma"]
cell = lambda kind, curve, b, column: float(rows("divsteps", comparison=kind, op="keygen", curve=curve, backend=b, core="Ice Lake")[0][column])
NAME = {"ifma without routines": "ifma", "ifma": "ifma, routine"}        # on Ice Lake only P-384 has a routine for [k]G
DATA = {c: [(NAME.get(b, b), (cell("call", c, b, "cycles") / 1e3, 100 * cell("share", c, b, "ratio"))) for b in ORDER if (c, b) != ("P-521", "ifma")] for c in ("P-384", "P-521")}
print(DATA)
O, G = P['orange'], P['g4']
s = SVG(540, 470, "Bar chart of the cycles of one key generation per backend, with the share taken by the inversion.")
s.title("Share of the inversion in key generation", "Thousand core cycles, Ice Lake; bytecode programs unless marked.")
X0, U, BH, RH = 132, 2.1, 13, 21
ya = 104
s.line(X0, ya, X0 + 150 * U, ya, color=P['outline'])
for t in (0, 50, 100, 150):
    s.line(X0 + t * U, ya, X0 + t * U, ya - 3, color=P['outline']); s.text(X0 + t * U, ya - 8, str(t), size=15.5, color=P['faint'], anchor="middle")
y = 130
for curve in ("P-384", "P-521"):
    s.text(24, y, curve, size=15.5, color=P['faint'], bold=True, caps=True)
    if curve == "P-384":
        s.text(X0, y, "inversion", color=O, bold=True); s.text(X0 + 92, y, "remainder", color=P['g2'], bold=True)
    y += 10
    for name, (tot, pct) in DATA[curve]:
        inv = tot * pct / 100
        s.text(X0 - 8, y + 12, name, size=15.5, color=P['sub'], anchor="end")
        s.rect(X0 + inv * U, y, (tot - inv) * U, BH, fill=G); s.rect(X0, y, inv * U, BH, fill=O)
        s.text(X0 + tot * U + 7, y + 12, f"{pct:.0f}%", size=15.5, color=O, bold=True)
        y += RH
    y += 22
s.h = y - 6
s.save("07-share")
