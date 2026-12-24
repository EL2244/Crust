from kit import *
import random
from fractions import Fraction
# The exact product of two 48-bit limbs by two fused multiply-adds; bits to scale, bit 0 on the right.
fma = lambda x, y, z: float(Fraction(x) * Fraction(y) + Fraction(z))      # one rounding, to nearest
Kc, Cc = 1.5*2.0**100, 1.5*2.0**52
for _ in range(2000):
    u, v = random.randint(-2**48, 2**48), random.randint(-2**48, 2**48); h = fma(u, v, Kc); l = fma(u, v, (Kc + Cc) - h)
    assert u*v == int(h) - int(Kc) + int(l) - int(Cc) and 2**100 <= h < 2**101 and 2**52 <= l < 2**53
    u, v = random.randint(17*2**46, 22*2**46), random.randint(16*2**46, 22*2**46); h = fma(u, v, Cc); l = fma(-u, v, h)
    assert 2**100 <= u*v < 2**101 - 2**54 and u*v == int(h) - int(l) and 2**100 <= h < 2**101 and 2**52 <= l < 2**53
B, O, K, SUB, G = P['blue'], P['orange'], P['ink'], P['sub'], P['g3']
s = SVG(540, 700, "Three ways to split the product of two 48-bit limbs at bit 48 in double-precision floating point.")
s.title("Splitting a limb product at bit 48 in\ndouble-precision floating point", "Bits to scale. Orange: bits that fix the exponent. Blue: high part.\nRight: operations per limb product; F is a fused multiply-add.")
u = 3.0; X = lambda bit: 62 + (101 - bit)*u; H = 22
def bar(y, hi, lo, col): s.rect(X(hi), y, (hi-lo)*u, H, fill=col)
def lab(y, t, col=K): s.math(24, y+17, t, size=19, color=col, bold=True)
def beads(y, ops):
    for i, o in enumerate(ops):
        x = 516 - (len(ops)-i)*27
        s.rect(x+2, y, 25, 25, fill={'F': K, '−': P['g4'], '+': P['g4']}[o]); s.text(x+14.5, y+18, o, size=16, color="#ffffff" if o == 'F' else K, anchor="middle", bold=True)
y = 150
for bit, at in ((100, 100.5), (48, 48), (0, 0)): s.text(X(at)+(8 if bit == 100 else 0), y, str(bit), size=15.5, color=SUB, anchor="middle")
s.text(24, y, "bit", size=15.5, color=SUB); s.text(516, y, "exponent fixed by", size=15.5, color=SUB, anchor="end")
tops = [y+14, y+176, y+338]; end = y + 338 + 150
def panel(y, name, rows, ops):
    s.rule(y); s.text(516, y+26, name, size=16, bold=True, anchor="end"); beads(y+40, ops)
    for i, (t, bars, col) in enumerate(rows):
        yy = y + 14 + i*35; lab(yy, t, col)
        for hi, lo, c in bars: bar(yy, hi, lo, c)
g1, g2 = P['g2'], P['g4']
panel(tops[0], "a constant", [("uv", [(96, 48, g1), (48, 0, g2)], K), ("K", [(101, 99, O)], O), ("h", [(101, 99, O), (99, 48, B)], B), ("l", [(53, 51, O), (48, 0, g1)], K)], "F−F++")
panel(tops[1], "the accumulator", [("uv", [(96, 48, g1), (48, 0, g2)], K), ("H", [(101, 99, O), (99, 48, O)], O), ("H′", [(101, 99, O), (99, 48, B)], B), ("r", [(48, 0, g1)], K)], "F−F+")
panel(tops[2], "the product itself", [("uv", [(101, 100, O), (100, 48, g1), (48, 0, g2)], K), ("h", [(101, 100, O), (100, 48, B)], B), ("l", [(53, 51, O), (48, 0, g1)], K)], "FF++")
s.line(X(48), y+6, X(48), tops[2]+14+2*35+H+6, color=K, w=1, dash="3 3")
s.h = tops[2] + 134
s.save("10-split")
