from kit import *
# P-521, eleven limbs in ring order, biased so that the differences of two Toeplitz cuts are never negative. Unit: 2^47.
pos = lambda i: -(-521*i//11)
width = {7*i % 11: min(pos(i+1), 521) - pos(i) for i in range(11)}
K = [4, 3, 2, 1, 1, 0, 1, 1, 0, 0, 0]
p = 2**521 - 1                               # the biases, less as much in the next limb, add up to 0 modulo p
assert sum((K[7*i % 11] * 2**width[7*i % 11] - K[7*(i-1) % 11 if i else 7*10 % 11]) << pos(i) for i in range(11)) % p == 0
rng = [(K[f] * 2**(width[f]-47), (K[f]+1) * 2**(width[f]-47)) for f in range(11)] + [(0, 0)]
dif = [(rng[f][0] - rng[f+6][1], rng[f][1] - rng[f+6][0]) for f in range(6)]
groups = [("first level", [(rng[f], rng[f+6], str(f), str(f+6) if f < 5 else "") for f in range(6)]),
          ("in $v_0$", [(rng[f], rng[f+3], str(f), str(f+3)) for f in range(3)]),
          ("in $v_1$", [(rng[f+6], rng[f+9], str(f+6), str(f+9) if f < 2 else "") for f in range(3)]),
          ("in $v_0 − v_1$", [(dif[f], dif[f+3], f"δ_{f}", f"δ_{f+3}") for f in range(3)])]
assert all(a[0] >= b[1] for _, g in groups for a, b, _, _ in g)
B, G, INK, SUB = P['blue'], P['g5'], P['ink'], P['sub']
s = SVG(540, 640, "Ranges of the biased limbs of a P-521 element, and the pairs of limbs that two levels of Karatsuba subtract.")
s.title("Biased limbs of a P-521 element\nfor two levels of Karatsuba", "Range of each limb, in ring order, in units of $2^{47}$.")
u = 17; x0 = 52; cw = 38; base = 128 + 10*u
for t in (0, 5, 10): s.text(x0-10, base - t*u + 5, str(t), size=15.5, color=P['faint'], anchor="end")
for f in range(11):
    lo, hi = rng[f]; x = x0 + f*cw
    s.rect(x+3, base-lo*u, cw-6, lo*u, fill=G); s.rect(x+3, base-hi*u, cw-6, (hi-lo)*u, fill=P['g1'])
    s.text(x+cw/2, base+20, str(f), size=15.5, color=INK, anchor="middle")
s.line(x0, base, x0+12*cw, base, color=P['outline'])
s.line(x0+6*cw, base-10*u, x0+6*cw, base+26, color=INK, w=1.6)
for c in (3, 9): s.line(x0+c*cw, base-6.6*u, x0+c*cw, base+26, color=SUB, w=1.1, dash="4 3")
s.text(x0+6*cw+8, base-10*u+13, "first level", size=15.5, color=INK, bold=True); s.text(x0+9*cw+8, base-6.6*u+13, "second level", size=15.5, color=SUB)
s.text(x0+1.5*cw, base-2*u, "bias", size=15.5, color=SUB, anchor="middle")
s.bracket(x0+3, x0+6*cw-3, base+30, "v_0", math=True, size=19, color=INK); s.bracket(x0+6*cw+3, x0+11*cw-3, base+30, "v_1", math=True, size=19, color=INK)
y = base + 74; s.rule(y)
s.rich(24, y+28, "Range of each limb", size=15.5, color=B, bold=True); s.rich(184, y+28, "and of the limb subtracted from it", size=15.5, color=P['vermil'], bold=True)
u = 13; cw = 29; gap = 19; base = y + 70 + 10*u; x = 24
for name, g in groups:
    s.rich(x + len(g)*cw/2, base - 10*u - 12, name, size=15.5, color=INK, anchor="middle")
    s.line(x, base, x+len(g)*cw, base, color=P['outline'])
    for a, b, la, lb in g:
        s.rect(x+3, base-a[1]*u, cw-6, (a[1]-a[0])*u, fill=B); s.rect(x+3, base-b[1]*u, cw-6, (b[1]-b[0])*u, fill=P['vermil'])
        s.math(x+cw/2, base+21, la, size=18 if "_" not in la else 20, color=B, anchor="middle")
        if lb: s.math(x+cw/2, base+45, lb, size=18 if "_" not in lb else 20, color=P['vermil'], anchor="middle")
        x += cw
    x += gap
s.h = int(base + 62)
s.save("10-stairs")
