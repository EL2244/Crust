#!/usr/bin/env python3
# [k]G on P-384 with eight lanes: digits, tables, teeth, columns, one tree a lane, final combination, inversion.
import hashlib
from kit import SVG, P
n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
k = int.from_bytes(hashlib.sha384(b"an example scalar").digest(), "big") % n | 1
K = (k - 1) // 2 + 2**383
e = [1 if K >> i & 1 else -1 for i in range(384)]            # k = sum e_i 2^i
T, TEETH, LANES = 8, 6, 8
dig = lambda m, t, j: 8 * (TEETH * m + t) + j                # table m, tooth t, column j
entry = lambda m, j: sum(e[dig(m, t, j)] << 8 * (TEETH * m + t) for t in range(TEETH))
A = [sum(entry(m, j) for m in range(T)) for j in range(LANES)]
H = A[7]
for j in range(6, -1, -1): H = 2 * H + A[j]
assert H == k and sorted(dig(m, t, j) for m in range(T) for t in range(TEETH) for j in range(LANES)) == list(range(384))

s = SVG(540, 836, aria="The 384 signed digits of a scalar are divided among eight tables; one column takes every eighth digit; each lane adds the eight entries of its column as a tree; the lane results are combined sequentially; one inversion gives the affine result.")
s.title("Fixed-base multiplication with an\neight-table comb in eight lanes", "P-384: 64 table entries, summed in eight trees. Dark: digit +1.\nLight: digit −1. Orange: one column.")
DK, LT, O, B, V = P['g1'], P['g4'], P['orange'], P['blue'], P['vermil']
col = lambda d: DK if d > 0 else LT
J, M = 5, 7                                                   # the column and the table that are followed
X0, X1 = 24, 516
# all digits
y = 166; w = (X1 - X0 - 7 * 3) / 384
px = lambda i: X0 + (383 - i) * w + (7 - i // 48) * 3
s.text(X0, y - 10, "384 digits, 8 tables", size=15.5, color=P['sub'])
for i in range(384): s.rect(px(i), y, w + .05, 16, fill=col(e[i]))
for b in range(48): s.line(px(8 * b + J) + w / 2, y + 18, px(8 * b + J) + w / 2, y + 23, color=O, w=1.3)
# the digits of one table
y2 = 250; w2 = (X1 - X0 - 5 * 4) / 48
qx = lambda i: X0 + (47 - i) * w2 + (5 - i // 8) * 4
s.line(px(48 * M + 47), y + 26, X0, y2 - 32, color=P['line'], w=.8); s.line(px(48 * M) + w, y + 26, X1, y2 - 32, color=P['line'], w=.8)
s.line(X0, y2 - 32, X0, y2 - 4, color=P['line'], w=.8); s.line(X1, y2 - 32, X1, y2 - 4, color=P['line'], w=.8)
for i in range(48): s.rect(qx(i) + .6, y2, w2 - 1.2, w2 - 1.2, fill=col(e[48 * M + i]))
tx = [qx(8 * t + J) + w2 / 2 for t in range(TEETH)]
s.line(tx[5], y2 - 12, tx[0], y2 - 12, color=O, w=2)
for x in tx:
    s.line(x, y2 - 12, x, y2 - 2, color=O, w=2); s.rect(x - w2 / 2 - .4, y2 - 1, w2 + .8, w2 + .8, stroke=O, sw=1.6)
s.text((tx[2] + tx[3]) / 2, y2 - 19, "6 teeth, spacing 8", size=15.5, color=O, bold=True, anchor="middle")
# grid: tables down, lanes across
gx, lw, gy, rh, c = 84, 54, 338, 25, 5.2
lx = lambda j: gx + (7 - j) * lw
ry = lambda m: gy + (7 - m) * rh
s.rect(lx(J) - 3.5, gy - 4, lw, 8 * rh + 24, fill=P['orangeWash'])
s.text(X0, gy + 8 * rh + 13, "lane", size=15.5, color=P['faint'])
s.text(X1, gy - 12, "cell: one of 32 entries, with sign", size=15.5, color=P['sub'], anchor="end")
for j in range(8): s.text(lx(j) + 3 * c, gy + 8 * rh + 13, str(j), size=15.5, color=O if j == J else P['faint'], bold=j == J, anchor="middle")
for m in range(8): s.text(X0, ry(m) + 11, f"table {m}", size=15.5, color=P['sub'] if m == M else P['faint'])
root = {}
for j in range(8):
    cc, ww = (O, 1.8) if j == J else (P['g2'], 1.1)
    for m in range(8):
        for t in range(TEETH): s.rect(lx(j) + (5 - t) * c, ry(m) + 2, c - .9, 8, fill=col(e[dig(m, t, j)]))
    nodes = [(lx(j) + 6 * c + .5, ry(m) + 6) for m in range(8)]
    for lev in range(3):
        x = lx(j) + 6 * c + 4.2 * (lev + 1); nx = []
        for a, b in zip(nodes[::2], nodes[1::2]):
            s.poly([a, (x, a[1]), (x, b[1]), b], color=cc, w=ww); nx.append((x, (a[1] + b[1]) / 2))
        nodes = nx
    root[j] = nodes[0]
s.rect(lx(J) - 1.6, ry(M) + .4, 6 * c + 2.2, 11.2, stroke=O, sw=1.6)
for t in range(TEETH): s.wire(tx[t], y2 + w2 + 2, lx(J) + (5 - t) * c + 2.1, ry(M) - .5, color=O, w=.9, bend=.62)
# final combination
jy, st = gy + 8 * rh + 44, 21
rx = lambda j: root[j][0] + 3.6
ny = lambda j: jy + (7 - j) * st
for j in range(8):
    cc, ww = (O, 1.8) if j == J else (P['g2'], 1.1)
    s.poly([root[j], (rx(j), root[j][1]), (rx(j), ny(j))], color=cc, w=ww)
for j in range(7, 0, -1): s.line(rx(j), ny(j), rx(j - 1), ny(j - 1), color=B, w=2.4)
for j in range(8): s.dot(rx(j), ny(j), color=B, r=4)
s.text(X0, jy + 84, "final combination", size=16, color=B, bold=True)
s.math(X0, jy + 108, "R ← 2R + A_j", size=19, color=B)
s.text(X0, jy + 131, "7 sequential steps", size=15.5, color=B)
s.math(rx(J) + 7, jy + 10, "A_5", size=19, color=O, bold=True)
iy = ny(0) + 46
s.poly([(rx(0), ny(0) + 6), (rx(0), iy)], color=B, w=2.4)
s.line(rx(0), iy, 150, iy, color=V, w=5, cap="butt")
s.text(rx(0) - 12, iy + 26, "one inversion", size=16, color=V, bold=True, anchor="end")
s.dot(146, iy, color=P['ink'], r=4.5)
s.math(X0, iy + 6, "[k]G = (x, y)", size=19)
s.save("05-sum")
