#!/usr/bin/env python3
# Phases of key generation in the C implementation, in one to eight lanes. Data: bench/ablations/results/*/layouts.csv, rows "phases" and "routine phases".
from ablations import rows
from kit import SVG, P
T = {(r["core"], r["curve"], r["backend"] + " routine" * (kind != "phases"), r["form"]): float(r["ns"]) / 1000
     for kind in ("phases", "routine phases") for r in rows("layouts", comparison=kind, op="keygen")}
for k in [k for k in T if k[2].endswith("routine")]:      # at the clock of the programs of the same backend
    one = lambda kind, form: rows("layouts", comparison=kind, op="keygen", core=k[0], curve=k[1], backend=k[2].split()[0], form=form)[0]
    T[k] = float(one("routine phases", k[3])["cycles"]) * float(one("phases", "call")["ns"]) / float(one("phases", "call")["cycles"]) / 1000
PARTS = (("scans", "scans", P['green']), ("trees", "trees", P['g3']), ("steps", "column steps", P['blue']), ("routine", "routine", P['purple']),
         ("inversion", "inversion", P['vermil']), ("rest", "rest", P['g5']))
BARS = (("mulx", "mulx"), ("mulx routine", "mulx, routine"), ("ifma128", "ifma128, 2 lanes"), ("ifma-4", "ifma, 4 lanes"), ("ifma-4 routine", "4 lanes, routine"),
        ("ifma-8", "ifma, 8 lanes"), ("ifma-8 routine", "8 lanes, routine"))
part = lambda k, p: T.get((*k, p), 0) + (T[(*k, "clearing")] if p == "rest" else 0)
share = lambda k, p: float(rows("layouts", comparison="phases", op="keygen", core=k[0], curve=k[1], backend=k[2], form=p)[0]["ratio"])
serial = lambda k: f"{100 * (share(k, 'steps') + share(k, 'inversion') + 1e-9):.0f}%" if part(k, "steps") else ""
s = SVG(540, 800)
s.title("Phases of key generation", "C implementation, warm calls, microseconds.\nRight: the call, and the share of column steps and inversion.")
for i, (_, name, c) in enumerate(PARTS):
    x, y = 24 + 170 * (i % 3), 104 + 22 * (i // 3)
    s.rect(x, y, 12, 12, fill=c); s.text(x + 17, y + 11, name, size=15.5, color=P['sub'])
x0, u, y, told = 152, 10.2, 176, []
for curve in ("P-384", "P-521"):
    s.text(24, y, curve, size=17, bold=True); y -= 15
    for core in ("Ice Lake", "Zen 5"):
        s.text(x0, y + 15, core, size=15.5, color=P['faint']); y += 21
        for b, name in BARS:
            k = core, curve, b
            if (*k, "call") not in T: continue
            s.text(x0 - 8, y + 13, name, size=15.5, color=P['sub'], anchor="end"); x = x0
            for p, _, c in PARTS:
                if part(k, p): s.rect(x, y, u * part(k, p) - 1, 16, fill=c); x += u * part(k, p)
            s.text(x + 8, y + 13, f"{part(k, 'call'):.1f}", size=15.5, bold=True); s.text(516, y + 13, serial(k), size=15.5, color=P['sub'], anchor="end")
            told.append(f"{curve} {core} {name}: " + ", ".join(f"{n} {part(k, p):.1f}" for p, n, _ in PARTS if part(k, p)) + f", call {part(k, 'call'):.1f}" + (serial(k) and ", serial " + serial(k)))
            y += 22
        y += 6
    y += 34
s.h = y - 24
s.aria = "Stacked bars of the time of one key generation in the C implementation, in microseconds, split into phases; serial is the share of column steps and inversion. " + "; ".join(told) + "."
s.save("05-phases"); print(s.aria)
