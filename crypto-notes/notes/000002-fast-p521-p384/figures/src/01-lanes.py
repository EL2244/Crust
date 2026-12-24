from kit import *
# P-384 as eight 48-bit limbs in registers of four lanes; a row is a register, a column a lane, a hue an element
B, O, Gn, Pu, K, SUB = P['blue'], P['orange'], P['green'], P['purple'], P['ink'], P['sub']
W = {B: P['blueWash'], O: P['orangeWash'], Gn: P['greenWash'], Pu: "#f6e3ee"}
s = SVG(540, 700, "Three lane assignments for four lanes: one point per lane, one element across lanes, one round across lanes.")
s.title("Three lane assignments", "Row: register. Column: lane. Number: limb. Color: field element.\nArrows: data flow of carries and sums.")
cw, ch = 33, 25; xs = [24, 198, 372]; Wd = 4*cw; top = 276
# a real curve above each register file
f = lambda x: x**3 - 3*x + 3
from curve import branch
def curve(x0):
    X = lambda x: x0 + 14 + (x + 2.2)*25; Y = lambda y: 186 - y*13
    for seg in branch(-3, 3, -3, 2.35): s.poly([(X(a), Y(b)) for a, b in seg], color=P['g2'], w=1.3); s.poly([(X(a), Y(-b)) for a, b in seg], color=P['g2'], w=1.3)
    return lambda x: (X(x), Y(-f(x)**.5))
for x0, h in zip(xs, ["one point per lane", "one element\nacross lanes", "one round\nacross lanes"]): s.text(x0, 112, h, size=16, bold=True, lh=1.2)
def cell(x0, r, l, c, t): s.rect(x0+l*cw+1, top+r*ch+1, cw-2, ch-2, fill=W[c]); s.text(x0+l*cw+cw/2, top+r*ch+ch/2+5.5, str(t), size=15.5, color=K, anchor="middle")
hue = [B, O, Gn, Pu]
# 1: four points
pt = curve(xs[0])
for l, x in enumerate((-1.75, -.55, .75, 1.9)):
    a = pt(x); s.wire(a[0], a[1], xs[0]+cw*(l+.5), top-3, color=hue[l], w=1.3); s.dot(*a, color=hue[l], r=4.2)
    for r in range(8): cell(xs[0], r, l, hue[l], r)
# 2: one element, even limbs in one register and odd limbs in the other
pt = curve(xs[1]); a = pt(.2)
for l in range(4):
    s.wire(a[0], a[1], xs[1]+cw*(l+.5), top-3, color=B, w=1.3)
    for r in range(2): cell(xs[1], 2*r, l, B, 2*l + r)     # two registers, a row apart for the carries between them
assert sorted(2*l + r for l in range(4) for r in range(2)) == list(range(8))
s.dot(*a, color=B, r=4.2)
# 3: four values of one point
pt = curve(xs[2]); a = pt(.2)
for l in range(4):
    s.wire(a[0], a[1], xs[2]+cw*(l+.5), top-3, color=hue[l], w=1.3)
    for r in range(8): cell(xs[2], r, l, hue[l], r)
s.dot(*a, color=K, r=4.2)
# carries: down the registers (1, 3); from an odd limb to the next lane's even limb (2)
for x0 in (xs[0], xs[2]): s.line(x0+Wd+7, top+4, x0+Wd+7, top+8*ch-4, color=SUB, w=1.3, arrow=True)
for l in range(4):                                           # limb 2l to 2l+1 in the lane, then 2l+1 to 2l+2 in the next lane
    xa = xs[1]+cw*(l+.5); s.line(xa-4, top+ch+2, xa-4, top+2*ch-2, color=SUB, w=1.3, arrow=True)
    if l < 3: s.line(xa+4, top+2*ch-2, xa+cw-10, top+ch+3, color=SUB, w=1.3, arrow=True)
s.text(xs[1], top+3*ch+24, "carries cross\nlanes", size=15.5, color=SUB)
yb = top + 8*ch
for l, m in ((0, 1), (3, 2)):
    xa, xb = xs[2]+cw*(l+.5), xs[2]+cw*(m+.5); e = 3 if xb > xa else -3
    s.path(f"M{xa:.1f},{yb+4} Q{(xa+xb)/2:.1f},{yb+24} {xb-e:.1f},{yb+5}", color=SUB, w=1.3, arrow=True)
s.text(xs[2], yb+40, "sums cross lanes", size=15.5, color=SUB); s.text(xs[0], yb+40, "no data crosses lanes", size=15.5, color=SUB)
y = yb + 58; s.rule(y)
rows = [("requires", ["four points", "nothing", "rounds of four"]), ("overhead", ["final combination", "permutations, latency", "idle lanes, moves"]),
        ("used for", ["$[k]G$, tables", "the chain of $[k]P$", "the chain of $[k]P$"])]
for k, (h, v) in enumerate(rows):
    yy = y + 24 + k*48; s.text(24, yy, h, size=15.5, color=P['faint'], bold=True)
    for x0, t in zip(xs, v): s.rich(x0, yy+20, t, size=15.5)
s.h = int(y + 24 + 2*48 + 40)
s.save("01-lanes")
