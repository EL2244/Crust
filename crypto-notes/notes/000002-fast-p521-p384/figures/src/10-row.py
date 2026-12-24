from kit import *
import random
# A P-384 multiplication with one element in one register: limb i (weight x^i, x = 2^48) in lane i.
p = 2**384 - 2**128 - 2**96 + 2**32 - 1; x, z = 2**48, 2**32
val = lambda v: sum(c * x**i for i, c in enumerate(v)); lo = lambda a, b: a*b % 2**52; hi = lambda a, b: a*b >> 52
for _ in range(200):
    a = [random.getrandbits(48) for _ in range(8)]; b = [random.getrandbits(48) for _ in range(8)]
    r = val(a) * x**4 % p; a4 = [r >> 48*i & x-1 for i in range(8)]
    col = [0]*12
    for j in range(4):
        for i in range(8):
            col[i+j] += lo(a[i], b[j]) + lo(a4[i], b[j+4]); col[i+j+1] += 16*(hi(a[i], b[j]) + hi(a4[i], b[j+4]))
    c = col[:8]
    for j, h in enumerate(col[8:]): c[j] += h - z*h; c[j+2] += h + z*h
    assert val(c) % p == val(a)*val(b) % p
B, O, V, INK, SUB = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub']
s = SVG(540, 700, "A P-384 multiplication with one element in one register. With x^4 a mod p precomputed, the sum has twelve columns and needs one fold.")
s.title("P-384 multiplication in one register,\nwith $x^4a$ mod $p$ precomputed", "Row: a register times one broadcast limb of $b$; $x = 2^{48}$, $z = 2^{32}$.\nPale cell: the high halves extend one column further.")
x0 = 68; cw = 28; X = lambda k: x0 + k*cw; rh = 17
def row(y, k, col, pale, h=rh):
    for i in range(9): s.rect(X(k+i)+1, y, cw-2, h-2, fill=col if i < 8 else pale)
y = 150
for k in (0, 7, 8, 11, 15): s.text(X(k)+cw/2, y, str(k), size=15.5, color=P['faint'], anchor="middle")
s.text(X(3.9), y, "column", size=15.5, color=P['faint'], anchor="middle")
y += 10; top = y
for j in range(8): row(y + j*rh, j, B if j < 4 else O, P['blueWash'] if j < 4 else P['orangeWash'])
s.math(516, y+2*rh+2, "a · b_0, …, b_3", size=19, color=B, anchor="end", bold=True)
s.math(24, y+6.6*rh, "a · b_4, …, b_7", size=19, color=O, bold=True)
y += 8*rh
s.path(f"M{X(13):.1f},{y+6} C{X(13):.1f},{y+44} {X(11):.1f},{y+30} {X(9.6):.1f},{y+48}", color=O, w=2, arrow=True)
s.rich(X(8)-10, y+34, "with $x^4a$ mod $p$: four columns lower", size=15.5, color=INK, anchor="end")
y += 56
for j in range(4):
    row(y + j*2*rh, j, B, P['blueWash'], rh-1); row(y + j*2*rh + rh-2, j, O, P['orangeWash'], rh-1)
s.text(516, y+20, "row pairs share", size=15.5, color=SUB, anchor="end"); s.text(516, y+40, "accumulators", size=15.5, color=SUB, anchor="end")
y += 8*rh + 10
for k in range(12): s.rect(X(k)+1, y, cw-2, 24, fill=P['g3'] if k < 8 else V)
s.text(24, y+18, "sum", size=15.5, color=SUB); s.text(X(3)-6, y-9, "one register", size=15.5, color=SUB, anchor="end"); s.math(X(12)+8, y+19, "h", size=20, color=V, bold=True)
s.line(X(8), top-4, X(8), y+30, color=INK, w=1.4)
y += 44
land = [(0, "+"), (32/48, "−"), (2, "+"), (2+32/48, "+")]
s.path(f"M{X(10):.1f},{y-16} V{y+9} H{X(4)+8:.1f}", color=V, w=1.8, arrow=True)
for n, (k, sg) in enumerate(land):
    yy = y + n*24
    for i in range(4): s.rect(X(k+i)+1, yy, cw-2, 19, fill=V if n == 0 else P['vermilWash'], stroke=V if n else "none", sw=1)
    s.text(X(k)-8, yy+16, sg, size=18, color=V, bold=True, anchor="end")
s.text(X(10)+10, y+14, "no cost: by rotation", size=15.5, color=SUB)
s.path(f"M{X(7)+2:.1f},{y+26} h5 V{y+90} h-5", color=SUB, w=1.2); s.text(X(7)+16, y+63, "byte shuffles", size=15.5, color=SUB)
s.math(516, y+92, "x^8 = 1 − z + x^2 + zx^2", size=19, color=V, anchor="end", bold=True)
s.h = int(y + 114)
s.save("10-row")
