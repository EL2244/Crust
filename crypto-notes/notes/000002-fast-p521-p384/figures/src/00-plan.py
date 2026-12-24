# Two ways to arrange [k]P on P-384: one chain of six-bit windows, and the run-time comb (counts as in 04-split.py).
from kit import *
assert 63*6 == 378 and 378 + 6 == 384 and 3*96 == 288 and 24*3 == 72 and 23*4 == 92 and 288 + 92 + 4 == 384
K, SUB, O, B, V, GR = P['ink'], P['sub'], P['orange'], P['blue'], P['vermil'], P['g3']
s = SVG(540, 560, "Above, the usual plan: one grey chain of 378 doublings with 63 red ticks for additions. Below, the plan that doubles first: an orange run of 288 doublings in the slope plane with stops at P, 2^96 P, 2^192 P and 2^288 P; four rows of 24 digits, one row a stop; each column of four table entries is summed, 72 additions side by side in lanes; a short grey chain of 92 doublings with 23 red ticks joins the 24 sums.")
s.title("Windowed chain and run-time comb", "$[k]P$ on P-384, arranged in two ways.")
y = 104; s.text(24, y, "usual method: windowed chain", size=16, bold=True)
y += 24; u = 492/378
s.rect(24, y - 4, 492, 8, fill=GR)
for i in range(1, 64): s.rect(24 + 6*i*u - 2, y - 9, 2.4, 18, fill=V)
s.text(24, y + 32, "378 doublings", size=15.5, color=SUB, bold=True); s.text(148, y + 32, "63 additions between them", size=15.5, color=V, bold=True)
y += 52; s.rule(y); y += 28; s.text(24, y, "run-time comb, four lanes", size=16, bold=True)
xr, x0, c, y0, dy, HC = 40, 168, 14.5, y + 58, 34, 9
X = lambda col: x0 + (23 - col)*c
s.text(24, y0 - 30, "first: 288 doublings", size=15.5, color=O, bold=True); s.text(24, y0 - 11, "in the slope plane", size=15.5, color=O)
s.rich(516, y0 - 11, "a small table for each row; a cell is a digit of $k$", size=15.5, color=SUB, anchor="end")
s.rect(xr - 4, y0 + 11, 8, 3*dy, fill=O)
yS = y0 + 3*dy + 22 + 44; yC = yS + 22 + 34
s.rect(X(HC) - 3, y0 - 4, c + 4, yS + 26 - (y0 - 4), fill=P['blueWash'])
for j, t in enumerate(("P", "2^{96}P", "2^{192}P", "2^{288}P")):
    yy = y0 + j*dy; s.line(xr + 76, yy + 11, x0 - 6, yy + 11, color=P['g2'], w=1.2); s.dot(xr, yy + 11, r=4.6)
    s.math(xr + 14, yy + 17, t, size=18)
    for col in range(24): s.rect(X(col), yy, c - 2, 22, fill=B if col == HC else P['g4'])
for j in range(4): s.line(X(HC) + c/2 - 1, y0 + j*dy + 23, X(HC) + c/2 - 1, (y0 + (j + 1)*dy - 1) if j < 3 else yS - 4, color=B, w=1.4, arrow=(j == 3))
s.text(X(HC) - 10, yS - 15, "then: 72 additions in parallel", size=15.5, color=B, bold=True, anchor="end")
for col in range(24): s.rect(X(col), yS, c - 2, 22, fill=B)
s.text(x0 - 10, yS + 17, "24 column sums", size=15.5, color=B, anchor="end")
s.rect(X(23) + c/2 - 1, yC - 4, 23*c, 8, fill=GR)
for col in range(24):
    xx = X(col) + c/2 - 1; s.line(xx, yS + 25, xx, yC - 10, color=P['line'], w=1)
    if col < 23: s.rect(xx - 1.2, yC - 9, 2.4, 18, fill=V)
s.dot(X(23) + c/2 - 1, yC, r=4.5, color=B)
s.text(x0 - 10, yC + 5, "last: a short chain", size=15.5, color=SUB, bold=True, anchor="end")
s.text(x0, yC + 32, "92 doublings", size=15.5, color=SUB, bold=True); s.text(x0 + 114, yC + 32, "23 additions", size=15.5, color=V, bold=True)
s.h = int(yC + 52)
s.save("00-plan")
