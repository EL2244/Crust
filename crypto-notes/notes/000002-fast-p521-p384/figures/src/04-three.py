# Layouts of [k]P on P-384 with IFMA in four lanes (bench/ablations/shapes). Bars: Ice Lake; the numbers beside them: time against the comb with four bases, on three cores.
from kit import *
from shapes_data import *
M, CORES = "ice-lake", (("ice-lake", "Ice\nLake"), ("granite-rapids", "Granite\nRapids"), ("zen-4", "Zen 4"))
FORMS = [("one table", "single table", 63, 3), ("four merged digits", "merged digits", 23, 14), ("two bases", "2-base comb", 23, 198), ("four bases", "4-base comb", 23, 290),
         ("six bases in bytecode", "6-base comb", 64, 320)]
gain = lambda x, y: sorted(round(100 * calls(m)[y][1] / calls(m)[x][1] - 100) for m, _ in CORES)
plane, merge = gain("four bases", "four merged digits"), gain("four merged digits", "one table")
s = SVG(540, 470)
y = s.title("Cycles and relative time of the\nvariable-base layouts on P-384", f"Bars: cycles of ECDH by phase, Ice Lake, warm. Right: time relative\nto the 4-base comb. A single table takes {merge[0]} to {merge[-1]}% longer than\nmerged digits, these {plane[0]} to {plane[-1]}% longer than the 4-base comb.")
x0, k, COL, XR = 136, 1.55, (P['g4'], P['orange'], P['red'], P['blue']), (398, 456, 514)
y += 34
for x, yy, col, t in ((24, y, COL[0], "chain doublings, inversion, rest"), (300, y, COL[1], "slope-plane doublings"), (24, y + 24, COL[2], "chain additions; steps 2R + T"), (300, y + 24, COL[3], "tables, sums, lookups")):
    s.rect(x, yy - 12, 22, 13, fill=col); s.text(x + 30, yy, t, size=15.5)
y += 56; alt = []
for x, (_, t) in zip(XR, CORES): s.text(x, y + (0 if "\n" in t else 18), t, size=13.5, color=P['sub'], anchor="end", lh=1.3)
s.text(24, y + 20, "same kernels", size=17, bold=True); y += 32
for form, nm, adds, plane in FORMS:
    tot, used = calls(M)[form][0], form == "four bases"
    if plane == 320:      # the programs: their two loops alone; entry, inversion and exit as long as around a routine
        s.text(24, y + 24, "shared method", size=17, bold=True); y += 36
        red, orange = adds * step(M, "STEP"), plane * step(M, "TWICE")
        blue = tot - red - orange - phases(M, "four bases")["ends"]
    else:
        ph = phases(M, form)
        red, blue, orange = adds * step(M, "addition on the chain"), ph["lanes"] + ph.get("look-ups", 0), plane * step(M, "doubling in the plane")
    parts = [v / 1000 for v in (tot - red - blue - orange, orange, red, blue)]
    s.text(x0 - 10, y + 17, nm, size=15.5, anchor="end", bold=used, color=P['ink'] if used else P['sub'])
    x = x0
    for v, col in zip(parts, COL): s.rect(x, y, max(v * k - 1.2, 0), 23, fill=col); x += v * k
    more = [100 * calls(m)[form][1] - 100 for m, _ in CORES]
    for xr, v in zip(XR, more): s.text(xr, y + 17, "base" if used and xr == XR[1] else "" if used else f"{v:+.0f}%".replace("-0%", "0%").replace("+0%", "0%").replace("-", "−"), size=15.5, anchor="end", bold=used, color=P['ink'] if used else P['sub'])
    alt.append(f"{nm} {tot / 1000:.0f} ({parts[1]:.0f} orange, {parts[2]:.0f} red, {parts[3]:.0f} blue), " + ("the base" if used else ", ".join(f"{v:+.0f}" for v in more) + " percent")); y += 30
y += 8; s.line(x0, y, x0 + 100 * k, y, color=P['outline'])
for v in (0, 50, 100): s.line(x0 + v * k, y, x0 + v * k, y + 4, color=P['outline']); s.text(x0 + v * k, y + 21, str(v), size=15.5, color=P['faint'], anchor="middle")
s.text(x0 + 50 * k, y + 43, "thousand core cycles", size=15.5, color=P['sub'], anchor="middle")
s.h = int(y + 62)
s.aria = ("Horizontal bars of thousand core cycles for one ECDH call on P-384 with IFMA in four lanes, Ice Lake, in four parts, and beside each the time relative to the comb with four bases on Ice Lake, Granite Rapids and Zen 4: " + "; ".join(alt) + ".")
s.save("04-three"); print(s.aria)
