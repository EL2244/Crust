# The one scalar whose last window adds equal points: n with bits 1..w inverted.
from kit import *
import math
N = {384: 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
     521: 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}
assert all(pow(3, n - 1, n) == 1 for n in N.values())
O, B, V = P['orange'], P['blue'], P['vermil']
s = SVG(540, 690, "For window widths 2 to 11 on P-384 and P-521: bit w of the group order n, and the difference K − n for the exceptional scalar K, whose last addition has equal operands. K is below n exactly when bit w is set.")
s.title("The exceptional scalar $K$ relative to $n$\nfor window widths $w$ from 2 to 11", "$K$ is $n$ with bits 1 to $w$ inverted. Bars: $K − n$, logarithmic scale.")
s.text(516, 134, "filled: 1", size=15.5, color=P['faint'], anchor="end")
# the example: P-384, w = 6
c, xb, n, w = 25, 150, N[384], 6
def bits(y, val, flip):
    for i in range(11, -1, -1):
        x = xb + (11 - i) * c; one = val >> i & 1; hot = flip >> i & 1
        s.rect(x, y, c - 2, c - 2, fill=(V if hot else P['g2']) if one else "white", stroke=V if hot else P['g3'], sw=1)
K = n ^ 2 * (2**w - 1); assert K == n - 102
bits(142, n, 0); bits(176, K, 2 * (2**w - 1))
for i in (11, 6, 1): s.text(xb + (11 - i) * c + c / 2 - 1, 134, str(i), size=15.5, color=V if i == 6 else P['faint'], bold=i == 6, anchor="middle")
s.text(xb - 12, 134, "bit", size=15.5, color=P['faint'], anchor="end")
s.text(24, 160, "P-384", size=16, bold=True); s.math(xb - 12, 161, "n", size=19, anchor="end")
s.math(24, 195, "w = 6", size=18, color=P['sub']); s.math(xb - 12, 195, "K", size=19, anchor="end")
s.math(xb + 12 * c + 6, 195, "n − 102", size=18, color=V, bold=True)
s.rule(224)
# both curves, one row a width; signed logarithmic distance from n
y0, dy, k = 300, 36, 4.3
s.math(32, 272, "w", size=18, color=P['sub'], anchor="middle")
for w in range(2, 12): s.text(32, y0 + (w - 2) * dy + 5.5, str(w), size=16, color=P['sub'], anchor="middle")
for cv, xl in ((384, 52), (521, 290)):
    n = N[cv]; xc = xl + 117
    s.text(xl, 252, "P-%d" % cv, size=16, bold=True); s.math(xc, 272, "n", size=19, anchor="middle")
    s.text(xl, 274, "bit", size=15.5, color=P['faint'])
    s.line(xc, 280, xc, y0 + 9 * dy + 16, color=P['g2'], w=1.2)
    for w in range(2, 12):
        y = y0 + (w - 2) * dy; K = n ^ 2 * (2**w - 1); d = K % 2**(w + 1) - 2**w
        assert K - 2 * d == n and (K < n) == bool(n >> w & 1)
        e = K - n; col = V if e < 0 else B; x = xc + math.copysign(k * math.log2(abs(e)), e)
        s.rect(xl + 2, y - 8, 16, 16, fill=P['g2'] if n >> w & 1 else "white", stroke=P['g3'], sw=1)
        s.line(xc, y, x, y, color=col, w=2); s.dot(x, y, col, r=4.2, ring=1)
        lab = ("−%d" % -e) if e < 0 else "+%d" % e
        s.text(x + (-8 if e < 0 else 8), y + 5.5, lab, size=15.5, color=col, bold=True, anchor="end" if e < 0 else "start")
s.rich(52, 668, "$K < n$: reached by $k$ or $n − k$", size=15.5, color=V, bold=True)
s.rich(516, 668, "$K > n$: not reached", size=15.5, color=B, bold=True, anchor="end")
s.save("06-onebit")
