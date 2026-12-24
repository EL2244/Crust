from kit import *
from programs01 import JACOBIAN
B, O, V, K, SUB, G = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub'], P['g4']
cells = {n: (r, l, a == b) for r, (pr, _) in enumerate(JACOBIAN) for l, (_, n, a, b) in enumerate(pr)}
nS = sum(c[2] for c in cells.values()); nM = len(cells) - nS
fused = [("gg", "u")]                                    # Y' = u - 8 gg is the only use of either: one reduction
for a, b in fused:
    uses = [e for pr, su in JACOBIAN for e in [x for _, _, l, r in pr for x in (l, r)] + [x for _, x in su] if re.search(r'\b(%s|%s)\b' % (a, b), e)]
    assert uses == ["u-8*gg"]
assert (nM, nS, len(cells) - len(fused), len(JACOBIAN)) == (3, 5, 7, 3)
cycle = ["g", "be", "u"]                                 # Y -> g -> be -> u -> Y': one multiplication a round
assert [cells[n][0] for n in cycle] == [0, 1, 2]
s = SVG(540, 400, "The standard Jacobian doubling counted in multiplications, reductions, rounds and lanes, with the best values in this note.")
s.title("Four costs of the standard doubling", "One row per round. ● M: multiplication. ■ S: squaring.")
X0, CW = 108, 103; cw, ch = 24, 38; top = 126
col = lambda i: X0 + i*CW + CW/2
def pos(i, n): r, l, _ = cells[n]; return col(i) - 2*cw + cw*(l + .5), top + ch*(r + .5)
def mark(i, n, c):
    x, y = pos(i, n)
    if cells[n][2]: s.rect(x-6, y-6, 12, 12, fill=c)
    else: s.circle(x, y, 6.6, fill=c)
for i, h in enumerate(["M + S", "reductions", "rounds", "lanes"]): s.text(col(i), top-16, h, size=16, bold=True, anchor="middle")
for n in cells: mark(0, n, K)
for n in cells:                                          # reductions: a bar under each result
    x, y = pos(1, n)
    if n == "gg": s.path(f"M{x-8:.1f},{y:.1f} H{x-14:.1f} V{pos(1, 'u')[1]+11:.1f} H{x-8:.1f}", color=K, w=1.3, cap="butt")
    else: s.line(x-8, y+11, x+8, y+11, color=K, w=2.4)
    mark(1, n, G)
for r in range(3): s.rect(col(2)-2*cw, top+ch*r+3, 4*cw, ch-6, fill=P['g6'])
x0, y0 = pos(2, "g"); x1, y1 = pos(2, "u")
s.poly([pos(2, n) for n in cycle], color=K, w=1.6); s.path(f"M{x1:.1f},{y1:.1f} C{x1-26:.1f},{y1:.1f} {x0-26:.1f},{y0:.1f} {x0-9:.1f},{y0:.1f}", color=K, w=1.3, arrow=True)
for n in cells: mark(2, n, K if n in cycle else G)
used = {c[:2] for c in cells.values()}
for r in range(3):
    for l in range(4):
        if (r, l) not in used: s.rect(col(3)-2*cw+cw*l+2, top+ch*r+5, cw-4, ch-10, stroke=V, sw=1.3, dash="3 2")
for n in cells: mark(3, n, G)
y = top + 3*ch + 28
s.text(24, y, "standard", size=15.5, color=SUB); s.text(24, y+26, "this note", size=15.5, color=SUB)
for i, (a, b) in enumerate([("8", "7"), ("7", "6"), ("3", "2"), ("8 of 12", "8 of 8")]):
    s.text(col(i), y, a, size=18, bold=True, anchor="middle"); s.text(col(i), y+26, b, size=18, color=SUB, anchor="middle")
s.h = int(y + 50)
s.save("01-prices")
