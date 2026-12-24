# One doubling on a chain: five kinds in kernels built and searched alike.
from kit import *
from ablations import rows
KINDS = ["textbook", "tangent", "seven", "six squares", "plane"]; COST = ["8", "8 or 8.5", "7", "8", "8"]      # 8.5: the five-round pair
NAME = dict(zip(KINDS, ("standard", "tangent", "tangent,\nseven", "2M + 6S", "slope\nplane")))      # drawn names of the data keys
SCALAR = {"tangent": "tangent", "textbook 4M+4S": "textbook", "textbook 3M+5S": "textbook", "modified Jacobian": "textbook", "seven first family": "seven", "seven second family": "seven", "2.5M+4.5S": "seven"}
best = {}                                                    # scalar code: the best form of each kind, multiplications called or in line
for r in rows("scalar", comparison="doubling") + rows("scalar", comparison="doubling-in-line"):
    k = (r["curve"], r["core"], SCALAR.get(r["form"]))
    if k[2] and (k not in best or float(r["cycles"]) < float(best[k]["ns"])): best[k] = dict(r, form=k[2], ns=r["cycles"])      # at one clock
R = [r for r in rows("vector", comparison="doubling") + list(best.values()) if r["core"] in ("Ice Lake", "Granite Rapids", "Zen 4")]
NEAR = 5                                                     # what three short searches resolve, in per cent
def fastest(c, b, core): return min((r for r in R if (r["curve"], r["backend"], r["core"]) == (c, b, core) and r["form"] in KINDS), key=lambda r: float(r["ns"]))
ROWS = [(c, b) for c in ("P-384", "P-521") for b in ("scalar", "AVX2", "IFMA-128", "IFMA-256", "IFMA-512", "AVX-512F") if any((r["curve"], r["backend"]) == (c, b) for r in R)]
at_once = lambda c, b, core: int(fastest(c, b, core).get("at_once") or 1)      # multiplications at a time in the fastest kernel
G = [(name, [x for x in ROWS if at_once(*x, "Ice Lake") == n]) for n, name in ((1, "one multiplication at a time"), (2, "two at a time"), (4, "four at a time"))]
assert sum(len(g) for _, g in G) == len(ROWS)
def more(c, b):
    z = [r for r in R if (r["curve"], r["backend"]) == (c, b) and r["form"] in KINDS]
    low = {r["core"]: min(float(q["ns"]) for q in z if q["core"] == r["core"]) for r in z}
    return {k: [100 * (float(r["ns"]) / low[r["core"]] - 1) for r in z if r["form"] == k] for k in KINDS}
up = lambda v: math.floor(v + .5); show = lambda v: "–".join(dict.fromkeys((str(up(min(v))), str(up(max(v))))))
rank = lambda v: (up(min(v)) <= NEAR) + (up(max(v)) <= NEAR)
COL = {"P-384": (P['blue'], "#b5d6ea"), "P-521": ("#b36b00", "#f5d69a")}; SUB = P['sub']
cores = list(dict.fromkeys(r["core"] for r in R))
s = SVG(540, 800)
s.title("Time of one doubling,\nby formula and multiplier", "Extra time in per cent over the fastest formula on the same\ncore, as a range over cores; test kernels, built and searched alike.")
W, H, X0, PITCH = 64, 23, 177, 68.5; X = lambda i: X0 + PITCH * i
def cell(x, y, w, h, curve, r):
    s.rect(x, y, w, h, fill=COL[curve][2 - r], r=3) if r else s.rect(x + .5, y + .5, w - 1, h - 1, stroke=P['g5'], sw=1, r=3)
y = 150; s.text(24, y, f"within {NEAR}%", size=15.5, color=SUB)
for x, r, t in ((100, 2, "on all cores"), (240, 1, "on some"), (366, 0, "on none")):
    for j, c in enumerate(COL): cell(x + 15 * j, y - 12.5, 14, 14, c, r) if r or j == 0 else None
    s.text(x + (36 if r else 21), y, t, size=15.5, color=SUB)
y += 58
for i, (k, c) in enumerate(zip(KINDS, COST)):
    s.text(X(i) + W / 2, y - 19 * ("\n" in NAME[k]), NAME[k], size=15.5, bold=True, anchor="middle", lh=19 / 15.5); s.text(X(i) + W / 2, y + 20, c, size=15.5, color=SUB, anchor="middle")
s.text(24, y + 20, "multiplications", size=15.5, color=SUB); y += 30; alt = []
for name, group in G:
    s.rule(y); y += 21; s.text(24, y, name, size=15.5, color=P['faint'], bold=True, caps=True); last = None; a = []
    for c, b in group:
        y += 28; z = more(c, b)
        if c != last: s.text(24, y, c, size=15.5, color=COL[c][0], bold=True)
        last = c; s.text(80, y, b, size=15.5)
        for i, k in enumerate(KINDS):
            if not z[k]: s.circle(X(i) + W / 2, y - 5.5, 1.8, fill=P['g3']); continue
            r = rank(z[k]); cell(X(i), y - 17, W, H, c, r)
            s.text(X(i) + W / 2, y, show(z[k]), size=15.5, anchor="middle", bold=r == 2, color="white" if r == 2 else P['ink'] if r else SUB)
        a.append(f"{c} {b}: " + ", ".join(f"{' '.join(NAME[k].replace(',', '').split())} {show(z[k]).replace('–', ' to ')}" for k in KINDS if z[k]))
    y += 14; alt.append(f"{name.capitalize()}. " + "; ".join(a))
other = {(c, b): [m for m in cores if at_once(c, b, m) != at_once(c, b, "Ice Lake")] for c, b in ROWS}; other = {k: v for k, v in other.items() if v}
assert other == {("P-384", "IFMA-512"): ["Granite Rapids", "Zen 4"], ("P-521", "IFMA-256"): ["Zen 4"]} and all(fastest(*k, m)["form"] == "plane" and at_once(*k, m) == 4 for k, v in other.items() for m in v)
z5 = [r for r in rows("vector", comparison="doubling", backend="IFMA-512") if r["core"] == "Zen 5"]
lead = [100 * (min(float(r["ns"]) for r in z5 if r["curve"] == c and r["form"] != "plane") / next(float(r["ns"]) for r in z5 if r["curve"] == c and r["form"] == "plane") - 1) for c in COL]
notes = [", ".join(cores) + f". Best form of each kind:\nstandard includes modified Jacobian, tangent the 5M + 3S form.\nA dot: no test kernel. AVX2 on P-384 and AVX-512F use\ndouble-precision floating point, for public data only.",
         "Groups follow the fastest kernel on Ice Lake. Four at a time in the\nplane is fastest for P-384 IFMA-512 on Granite Rapids and Zen 4,\nand for P-521 IFMA-256 on Zen 4.",
         f"On Zen 5 in IFMA-512 the plane is fastest: the others take at\nleast {up(lead[0])}% (P-384) and {up(lead[1])}% (P-521) more time."]
s.rule(y); y += 21
for n, note in enumerate(notes):
    s.text(24, y, note, size=15.5, color=SUB); y += 20 * note.count("\n") + 28
    if n: alt.append(note.replace("\n", " ").replace("–", " to ").rstrip("."))
y -= 44
s.h = int(y + 36)
s.aria = "A table of multipliers and register widths against five doubling formulas; each cell is the extra time in per cent over the fastest formula on the same core, as a range over " + ", ".join(cores) + ". " + ". ".join(alt) + "."
print(s.aria); s.save("02-winners")
