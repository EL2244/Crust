from kit import *
import random
# P-384 in limbs of 48 bits: after the fold, slot j has a sum c at the limb's weight and a sum d that belongs 32 bits higher.
for _ in range(1000):
    c, d = random.getrandbits(60), random.getrandbits(60); v = (c >> 32) + d
    assert c + (d << 32) == (c % 2**32) + ((v % 2**16) << 32) + ((v >> 16) << 48)
x, y32 = 2**48, 2**32; assert 2**384 - 2**128 - 2**96 + 2**32 - 1 == x**8 - 1 - x*x - y32*(x*x - 1)
B, O, V, K, SUB, G = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub'], P['g3']
s = SVG(540, 620, "Combined fold and carry propagation for P-384 in 48-bit limbs.")
s.title("Fold and carry propagation for P-384\nin 48-bit limbs", "Top: the four positions into which a high column is folded.\nBottom: carry propagation for one limb; each cell is a byte.")
# the fold: column 8 + j goes to slots j and j + 2, aligned (blue) and 32 bits up (orange)
u = 492/16; X = lambda k: 24 + k*u; y = 214; j = 2
for k in range(16): s.rect(X(k)+1, y, u-2, 24, fill=P['g2'] if k == 8+j else (P['g5'] if k < 8 else P['g6']))
for k in (0, j, j+2, 7, 8+j, 15): s.text(X(k)+u/2, y+43, str(k), size=15.5, color=K if k in (j, j+2, 8+j) else P['faint'], anchor="middle")
s.text(X(5)+4, y+43, "column", size=15.5, color=P['faint'])
src = X(8+j)+u/2; land = [(j+2+32/48, O, "+", 24), (j+2, B, "+", 36), (j+32/48, O, "−", 48), (j, B, "+", 60)]
for n, (k, col, sg, hgt) in enumerate(land):
    xa = src - 9 + 6*n; xb = X(k) + 2
    s.path(f"M{xa:.1f},{y-2} V{y-hgt-6} H{xb:.1f} V{y-3}", color=col, w=1.6, arrow=True)
    s.text(xb+6, y-10, sg, size=17, color=col, bold=True)
s.math(516, y-46, "x^8 = 1 + x^2", size=19, color=B, anchor="end", bold=True); s.math(516, y-20, "+ z(x^2 − 1)", size=19, color=O, anchor="end", bold=True)
y = 278; s.rule(y)
# one limb, bit 0 on the left, a cell per byte
b = 33; Xb = lambda byte: 84 + byte*b; H = 26
def cells(y, a, n, col, lab, bits, labcol=None, m=True):
    end = a + bits/8
    for i in range(n):
        w = min(1, end - (a+i))*b
        s.rect(Xb(a+i)+1, y, w-2, H, fill=col(i) if callable(col) else col)
    (s.math if m else s.text)(24, y+19, lab, size=20 if m else 15.5, color=labcol or K, bold=True)
y0 = y + 44
for byte, lab in ((0, "0"), (4, "32"), (6, "48"), (12, "96")):
    s.text(Xb(byte), y0-14, lab, size=15.5, color=SUB, anchor="middle")
s.text(24, y0-14, "bit", size=15.5, color=SUB)
ys = [y0, y0+36, y0+80, y0+150, y0+186]
for byte in (4, 6): s.line(Xb(byte), y0-8, Xb(byte), ys[4]+H+6, color=P['line'], w=.9)
cells(ys[0], 0, 8, B, "c", 60, B); cells(ys[1], 4, 8, O, "d", 60, O)
cells(ys[2], 4, 8, P['g1'], "v", 60)
s.text(Xb(4)-14, ys[1]+19, "+", size=19, color=K, anchor="middle", bold=True)
s.line(Xb(4), ys[2]-9, Xb(11.5), ys[2]-9, color=K, w=1.2)
cells(ys[3], 0, 6, lambda i: B if i < 4 else P['g1'], "limb", 48, m=False)
cells(ys[4], 6, 6, P['g1'], "carry", 44, m=False)
s.line(Xb(2), ys[0]+H+3, Xb(2), ys[3]-4, color=B, w=1.6, arrow=True)
s.line(Xb(5), ys[2]+H+3, Xb(5), ys[3]-4, color=P['g1'], w=1.6, arrow=True)
s.line(Xb(8.6), ys[2]+H+3, Xb(8.6), ys[4]-4, color=P['g1'], w=1.6, arrow=True)
s.text(Xb(8.6)+10, ys[3]-6, "to the next limb", size=15.5, color=SUB)
s.h = ys[4] + H + 24
s.save("10-fold")
