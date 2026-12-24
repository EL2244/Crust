# One string of signs, cut as windows or as columns. Every value is computed and checked.
from kit import *
K, L = 343, 10
u = (K-1)//2+2**(L-1); e = [2*(u >> i & 1)-1 for i in range(L)]
assert sum(x << i for i, x in enumerate(e)) == K and all((K >> (i+1) & 1) == (u >> i & 1) for i in range(L-1)) and e[-1] == 1
val = lambda pl: sum(e[p] << (p-min(pl)) for p in pl)
hi, lo, c1, c0 = range(5, 10), range(5), range(1, 10, 2), range(0, 10, 2)
assert (val(hi), val(lo), val(c1), val(c0)) == (11, -9, 341, -339) and 32*11-9 == K == 2*341-339
B, G = P['blue'], P['green']
s = SVG(540, 600, "The bits of 343 shifted by one position give ten signs; the signs are grouped into two windows or into two comb columns.")
s.title("Signed-bit recoding: windows and columns", "Bit $i+1$ of $K$ gives the sign of $2^i$; the top sign is plus.\nFilled: plus. Open: minus.")
c, xr = 37, 424
X = lambda p: xr-(p+1)*c
def cell(p, y, col):
    if e[p] > 0: s.rect(X(p), y, c-5, 28, fill=col); s.text(X(p)+(c-5)/2, y+20, "+", size=18, color="white", bold=True, anchor="middle")
    else: s.rect(X(p)+1, y+1, c-7, 26, fill="white", stroke=col, sw=2); s.text(X(p)+(c-5)/2, y+20, "−", size=18, color=col, bold=True, anchor="middle")
y = 126
for p in range(L):
    s.rect(X(p), y, c-5, 28, fill=P['g6']); s.text(X(p)+(c-5)/2, y+20, str(K >> p & 1), size=17, anchor="middle", color=P['ink'] if p else P['faint'])
s.math(xr+8, y+21, "K = 343", size=19)
y2 = y+70
for p in range(L-1): s.line(X(p+1)+(c-5)/2+4, y+33, X(p)+(c-5)/2-4, y2-6, color=P['g2'], w=1.3, arrow=True)
s.text(X(10)+(c-5)/2-4, y+20, "1", size=17, anchor="middle"); s.line(X(10)+(c-5)/2+4, y+33, X(9)+(c-5)/2-4, y2-6, color=P['g2'], w=1.3, arrow=True)
for p in range(L): cell(p, y2, P['g1']); s.text(X(p)+(c-5)/2, y2+48, str(p), size=15.5, color=P['faint'], anchor="middle")
s.text(xr+8, y2+20, "signs", size=16); s.text(xr+8, y2+48, "bit", size=15.5, color=P['faint'])
def block(y, name, a, b, f):
    s.text(X(9), y, name, size=16, bold=True); s.math(516, y+1, f, size=19, anchor="end")
    for k, (pl, col) in enumerate(((a, B), (b, G))):
        yy = y+16+k*36
        s.line(X(9), yy+14, xr-5, yy+14, color=P['rule'], w=1)
        for p in pl: cell(p, yy, col)
        s.math(xr+8, yy+21, str(val(pl)).replace("-", "−"), size=19, color=col, bold=True)
block(y2+102, "five-bit windows", hi, lo, "343 = 32·11 − 9")
block(y2+228, "comb columns, spacing 2", c1, c0, "343 = 2·341 − 339")
s.h = y2+228+16+72+14
s.save("04-recode")
