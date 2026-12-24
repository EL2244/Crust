from kit import *
import math as M
B, O, K, SUB = P['blue'], P['vermil'], P['ink'], P['sub']
from ablations import rows
from server_cost import load
from builds import builds
# by how many percent the more expensive choice exceeds the cheaper one, over curves and backends; Ice Lake, whole calls
ends = lambda v: (100 * (min(v) - 1), 100 * (max(v) - 1))
ASM = "ifma ifma128 avx2 mulx".split()
def span(name, among=None, **where):
    return ends([max(q, 1 / q) for r in rows(name, core="Ice Lake", scenario="warm", **where) if not among or r["backend"] in among for q in [float(r["ratio"])]])
def backends(ms):
    v = [[load()["Ice Lake", "scalar", c, "ecdh", "small-" + n][ms] for n in "portable mulx avx2 ifma128 ifma256".split()] for c in ("P-384", "P-521")]
    return ends([max(x) / min(x) for x in v])
def complete():   # against the best incomplete form of the same curve
    r = rows("scalar", core="Ice Lake", comparison="mul", backend="scalar")
    return ends([max(float(x["ratio"]) for x in r if x["curve"] == c and x["form"] == "complete") / min(float(x["ratio"]) for x in r if x["curve"] == c) for c in ("P-384", "P-521")])
us = builds("Ice Lake")      # the routines for mulx, and the one that this core selects
routines = ends([us(a, c, op) / us(b, c, op) for a, b, c, op in (("small-no-avx2", "small-mulx-routines", "P-384", "mul_base"), ("small-no-avx2", "small-mulx-routines", "P-384", "ecdh"),
                                                                 ("small-no-avx2", "small-mulx-routines", "P-521", "ecdh"), ("small-no-routines", "small", "P-384", "mul_base"))])
other = ends([float(r["ratio"]) for r in rows("orders", core="Ice Lake", comparison="cores", op="ecdh") if "Rapids" in r["form"]])
best = {}      # the fastest of all layouts and sizes of the tables, over the one in use
for r in rows("layouts", core="Ice Lake", scenario="warm", comparison="size"): best[r["curve"], r["backend"]] = min(best.get((r["curve"], r["backend"]), 1), float(r["ratio"]))
masked = {}      # the fastest scan by masks, at the layout that suits it
for r in rows("layouts", core="Ice Lake", scenario="warm", comparison="masks"):
    if r["form"] != r["base"]: masked[r["curve"], r["backend"]] = min(masked.get((r["curve"], r["backend"]), 99), float(r["ratio"]))
G = [("between families", [
        ("verification: per-key tables", span("further", ASM, form="with per-key tables")),
        ("ECDH: backend, calls 0.03 ms apart", backends(.03)), ("ECDH: backend, 3 ms apart", backends(3)),
        ("claims: alone or in a batch of 64", span("further", ASM, form="batch of 64")),
        ("$[k]P$: complete formulas", complete()),
        ("verification: six stored multiples", span("further", ASM, form="with 6 multiples")),
        ("$[k]G$: masked lookups or shared scans", ends(masked.values())),
        ("$[k]G$: one lookup a pass or several", span("layouts", comparison="passes", form="one")),
        ("$[k]G$: mixed additions or tree", span("programs", comparison="sums", form="mixed Jacobian")),
        ("$[k]G$: alone or among eight", span("further", ASM, form="public key among 8")),
        ("ECDH: Jacobian or slope plane", span("programs", comparison="bases", form="Jacobian in bytecode")),
        ("verification: two stored multiples", span("further", ASM, form="with 2 multiples"))]),
     ("tuning", [
        ("programs or routine", routines),
        ("ECDH: settings of another core", other),
        ("ECDH: plain or stored orders", span("orders", ASM + ["mulx routine", "ifma routine", "avx2 routine"], comparison="orders", op="ecdh", form="generator's order"))]),
     ("layouts and sizes", [
        ("$[k]P$, vector: single-table windows", span("shapes", comparison="shape-256", form="one table")),
        ("$[k]G$: layout in use or fastest", ends([1 / v for v in best.values()])),
        ("$[k]P$, scalar: paired windows", span("scalar", comparison="mul", form="merged digits")),
        ("$[k]P$: table by co-Z additions", span("multiples", op="ecdh", form="coz")),
        ("$[k]P$: 5-bit or 6-bit digits", span("scalar", comparison="mul", form="five-bit table"))])]
G = [(n, [(t, *v, True) for t, v in r if v]) for n, r in G]
s = SVG(540, 700, "Extra time of the slower choice in each design decision, as a range over curves and backends.")
s.title("Cost of each design decision", "Extra time of the slower choice, as a range over curves and\nbackends. Logarithmic scale, Ice Lake.")
x0, x1 = 290, 512; lo = .5
X = lambda v: x0 + (x1-x0)*M.log(max(v, lo)/lo)/M.log(500/lo)
fmt = lambda v: f"{v:.0f}" if v >= 2 else f"{v:.1f}".rstrip('0').rstrip('.')
y = 126; ticks = (1, 10, 100); rh = 31
for v in ticks: s.text(X(v), y, f"{v}%", size=15.5, color=P['faint'], anchor="middle")
n = sum(len(r) for _, r in G); yend = y + 34*len(G) + rh*n + 14
for v in ticks: s.line(X(v), y+8, X(v), yend, color=P['rule'], w=1)
for (name, rows), c in zip(G, (O, P['g2'], B)):
    y += 34; s.text(24, y, name, size=16, bold=True, color=SUB if name == "tuning" else c)
    for t, a, b, m in rows:
        y += rh; s.rich(24, y, t, size=15.5); xa, xb = X(a), X(b)
        if xb - xa < 7: xa, xb = (xa+xb)/2 - 3.5, (xa+xb)/2 + 3.5
        v = f"up to {fmt(b)}%" if a < .05 else f"{fmt(a)}%" if fmt(a) == fmt(b) else f"{fmt(a)}–{fmt(b)}%"; left = b > 60
        s.text(xa-7 if left else xb+7, y, v, size=15.5, color=SUB, anchor="end" if left else "start", halo=True)
        s.rect(xa, y-12, xb-xa, 13, fill=c)
s.h = int(yend + 22)
s.save("15-stakes")
for n, r in G: print(n + ": " + "; ".join(f"{t.replace(chr(36), str())}, {fmt(a)} to {fmt(b)}%" for t, a, b, _ in r))
