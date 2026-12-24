# Two ways to keep the accumulator R off the next lane's sum A. Toy: four lanes, teeth four bits apart; all signs tried.
from kit import *
import itertools
O, B, INK = P['orange'], P['blue'], P['ink']
teeth = [0, 4, 8, 12]
def equal(spare, off):
    "number of sign patterns in which some step R <- 2R + A of the final combination has R = A"
    hit = 0
    for e in itertools.product((1, -1), repeat=16):
        if spare and not all(e[12+j] == -e[15] for j in range(3)): continue
        a = [sum(e[p+j] << p for p in teeth) for j in range(4)]
        R = a[3]+off; bad = False
        for j in (2, 1, 0): bad |= R == a[j]-off; R = 2*R+a[j]-off
        assert R == sum(x << i for i, x in enumerate(e))+off
        hit += bad
    return hit
assert equal(0, 0) > 0 and equal(1, 0) == 0 and equal(0, 8) == 0 and equal(0, 4) > 0
s = SVG(540, 560, "Sixteen bit positions of R, A and R − A in the final combination of four lanes, once with top signs fixed by spare bit positions and once with an offset.")
s.title("Excluding $R = A$ when combining lanes", "Example with four lanes on the same teeth. At a tooth with free\nsigns the coefficient of $R − A$ is even and may be zero.")
c, xr = 23, 452
X = lambda p: xr-(p+1)*c
def strip(y, nm, col, cells):
    s.math(X(15)-8, y+18, nm, size=18, color=col, bold=True, anchor="end")
    for p in range(16):
        s.rect(X(p), y, c-2, c-1, fill=col if p in cells else P['g6'])
        if cells.get(p): s.text(X(p)+c/2-1, y+17, cells[p], size=16, color=INK if col == O else "white", bold=True, anchor="middle")
def ring(p, y): s.rect(X(p)-2.5, y-2.5, c+3, c+4, stroke=INK, sw=1.8)
free = {p: "±" for p in teeth}; ev = {p: "" for p in teeth}
y = 142
s.text(24, y, "spare bit positions: the top signs are fixed", size=16, bold=True)
strip(y+16, "R", O, {**free, 12: "+"}); strip(y+46, "A", B, {**free, 12: "−"}); strip(y+84, "R − A", P['g2'], {**ev, 12: "2"}); ring(12, y+84)
s.line(X(15), y+76, xr-2, y+76, color=INK, w=1); s.text(xr+8, y+101, "nonzero", size=15.5)
y = 302
s.text(24, y, "offset: half the weight of the second tooth", size=16, bold=True)
strip(y+16, "R", O, {**free, 3: "+"}); strip(y+46, "A", B, {**free, 3: "−"}); strip(y+84, "R − A", P['g2'], ev); ring(4, y+84)
s.line(X(15), y+76, xr-2, y+76, color=INK, w=1); s.text(xr+8, y+101, "odd", size=15.5)
s.text(X(4)+c/2-2, y+84+17, "+1", size=15.5, color="white", bold=True, anchor="middle")
s.math(X(4)+c/2-1, y+136, "8 + 8 = 16", size=18, anchor="middle")
for p in (0, 8, 12): s.text(X(p)+c/2-1, y+134, str(p), size=15.5, color=P['faint'], anchor="middle")
s.text(X(15), y+134, "bit", size=15.5, color=P['faint'])
s.h = y+156
s.save("06-tops")
