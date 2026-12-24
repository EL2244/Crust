# Merged digits: two tables of 16 odd multiples span a grid of ten-bit odd digits; only the 38 sums that the scalar asks for are made.
from kit import *
import random
random.seed(24245)
n = 2**384-0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d
K = random.randrange(1, n, 2); Kp = (K-1)//2+2**383
dig = lambda p, w: 2*(Kp >> p & (2**w-1))-(2**w-1)
pos = [10*i for i in range(37)]+[374]                    # 38 windows of ten bits; bits 370..373 are one short window
W = [(dig(p+5, 5), dig(p, 5)) for p in pos]
assert all(dig(p, 10) == 32*a+b for p, (a, b) in zip(pos, W))
assert sum((32*a+b) << p for p, (a, b) in zip(pos, W))+(dig(370, 4) << 370) == K
odd = list(range(-31, 32, 2))
assert sorted(32*a+b for a in odd for b in odd) == list(range(-1023, 1024, 2))     # the grid is every odd digit once
A_, B_, HOT = P['blue'], P['green'], P['vermil']
J = 36; a0, b0 = W[J]
s = SVG(540, 900, "Paired windows on P-384: the leading bits of a scalar in ten-bit windows, the grid of sums of entries from two tables of 16 points, the 38 sums in eight lanes, and the chain with 76 and with 38 additions.")
s.title("Paired windows (merged digits) on P-384", "A ten-bit odd digit is $32d′ + d$: two tables of 16 points replace one\nof 512. Only the required sums are computed, eight at a time.")
# the top forty bits of the scalar as signs
y0 = 128; u = 11.2; x0 = 24; bits = list(range(383, 339, -1)); X = lambda i: x0+(383-i)*u
for i in bits:
    hi = [p for p in pos if p <= i < p+10]
    col = P['g3'] if not hi else (A_ if i-hi[0] >= 5 else B_)
    if Kp >> i & 1: s.rect(X(i)+1, y0, u-2, u-2, fill=col)
    else: s.rect(X(i)+1.6, y0+.6, u-3.2, u-3.2, fill="white", stroke=col, sw=1.2)
for p, w in ((374, 10), (370, 4), (360, 10), (350, 10), (340, 10)):
    s.path(f"M{X(p+w-1)+1:.1f},{y0+u+3:.1f} v4 H{X(p)+u-1:.1f} v-4", color=HOT if p == 360 else P['outline'], w=1.6 if p == 360 else 1.1, cap="butt")
sg = lambda v: ("−" if v < 0 else "")+str(abs(v))
s.math(X(367)+u/2, y0-8, f"d′ = {sg(a0)}", size=18, color=A_, anchor="middle", bold=True)
s.math(X(361)+u, y0-8, f"d = {sg(b0)}", size=18, color=B_, anchor="middle", bold=True)
s.text(x0, y0-8, "leading bits", size=15.5, color=P['faint'])
# the grid: column d′ (here a), row d (here b) (signs are free, so each table holds sixteen points)
g = 10.6; gx, gy = 122, 232; GX = lambda a: gx+(a+31)/2*g; GY = lambda b: gy+(31-b)/2*g
for a in odd:
    for b in odd: s.circle(GX(a), GY(b), .9, fill=P['g3'])
for a in odd:
    if a > 0: s.rect(GX(a)-3.6, gy-24, 7.2, 7.2, fill=A_)
    else: s.rect(GX(a)-3, gy-23.4, 6, 6, fill="white", stroke=A_, sw=1.1)
for b in odd:
    if b > 0: s.rect(gx-24, GY(b)-3.6, 7.2, 7.2, fill=B_)
    else: s.rect(gx-23.4, GY(b)-3, 6, 6, fill="white", stroke=B_, sw=1.1)
s.line(GX(a0), gy-16, GX(a0), GY(b0), color=A_, w=1.4); s.line(gx-16, GY(b0), GX(a0), GY(b0), color=B_, w=1.4)
for j, (a, b) in enumerate(W):
    if j != J: s.dot(GX(a), GY(b), r=3.3, ring=1.2)
s.dot(GX(a0), GY(b0), color=HOT, r=4.6, ring=1.6)
s.math(GX(31)+4, gy-33, "d′ · 32P", size=19, color=A_, anchor="end", bold=True)
s.math(GX(-31)-4, gy-33, "−31", size=16, color=P['faint']); s.math(GX(1)-4, gy-33, "1", size=16, color=P['faint'])
s.math(gx-32, GY(15)+6, "d · P", size=19, color=B_, anchor="end", bold=True)
s.math(gx-32, GY(31)+5, "31", size=16, color=P['faint'], anchor="end"); s.math(gx-32, GY(1)+5, "1", size=16, color=P['faint'], anchor="end"); s.math(gx-32, GY(-31)+5, "−31", size=16, color=P['faint'], anchor="end")
s.math(GX(a0)+9, GY(b0)+6, f"{sg(32*a0+b0)}P", size=19, color=HOT, bold=True, halo=True)
assert len(set(W)) == 38 and all(j == J or (a != a0 and b != b0 and not (a0 < a < a0+14 and abs(b-b0) < 5)) for j, (a, b) in enumerate(W))
# the 38 sums in five registers of eight lanes
ry = GY(-31)+52; c = 15; rx = 24
order = [37]+list(range(36, -1, -1))
for k in range(40):
    x = rx+(k % 8)*c; y = ry+(k//8)*c
    if k < 38: s.rect(x, y, c-3, c-3, fill=HOT if order[k] == J else P['ink'])
    else: s.rect(x+.5, y+.5, c-4, c-4, fill="white", stroke=P['g3'], sw=1)
s.text(rx, ry-12, "8 lanes", size=15.5, color=P['faint'])
s.text(rx+8*c+12, ry+26, "38 sums in parallel,", size=16, bold=True); s.text(rx+8*c+12, ry+47, "common denominator, no inversion", size=16, color=P['sub'])
# forty bits of the chain, before and after; an addition is drawn 1.7 doublings long
cy = ry+5*c+58; d = 9.1; ad = 15.5
def chain(y, ws, hot):
    x = 24
    for k, w in enumerate(ws):
        for _ in range(w): s.rect(x, y-5, d-1.6, 10, fill=P['g3']); x += d
        s.rect(x, y-8, ad-1.6, 16, fill=HOT if k == hot else P['ink']); x += ad
    return x
s.text(24, cy-18, "five-bit windows: 76 additions", size=16, color=P['sub']); chain(cy, [5]*8, -1)
s.text(24, cy+40, "paired windows: 38 additions", size=16, bold=True); chain(cy+58, [10]*4, 0)
assert 4+5*76 == 384 == 10+4+370
s.h = int(cy+88); s.save("04-merged")
