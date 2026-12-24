# Limbs of 2^521 - 1 on a circle of 521 bits, and the factors 2 of a product in two orders of the limbs.
import math
from kit import *
N = 521
def limbs(l):
    e = [-(-N * i // l) for i in range(l)]            # bit position of limb i
    f = [l * e[i] - N * i for i in range(l)]          # its power of t
    p, t = 2**N - 1, pow(2, pow(l, -1, N), 2**N - 1)
    assert pow(t, l, p) == 2 and sorted(f) == list(range(l)) and all(pow(t, f[i], p) == pow(2, e[i], p) for i in range(l))
    return e, f
s = SVG(540, 836, aria="Limb positions modulo 2^521 - 1 on a circle, joined in the order of the powers of t, and the multiplication matrix for two orderings of the limbs")
s.title("Limb weights modulo $2^{521} − 1$\nas powers of $t$", "Dots: limbs at their bit positions. Lines: multiplication by $t$.\nOrange: a factor of 2.")
O = P['orange']
def clock(cx, cy, r, l, big):
    e, f = limbs(l)
    at = lambda bit, rr: (cx + rr * math.sin(2 * math.pi * bit / N), cy - rr * math.cos(2 * math.pi * bit / N))
    s.circle(cx, cy, r, stroke=P['line'], sw=1)
    by = {f[i]: e[i] for i in range(l)}
    for g in range(l - 1):
        s.line(*at(by[g], r), *at(by[g + 1], r), color=P['g2'], w=1.3 if big else 1.1)
    s.line(*at(by[l - 1], r), *at(0, r), color=O, w=3.4 if big else 2.8, cap="round")
    for i in range(l):
        s.dot(*at(e[i], r), r=4.2 if big else 2.4, ring=1.6 if big else .8)
        if big:
            x, y = at(e[i], r + 31)
            s.math(x, y - 2, f"t^{{{f[i]}}}", size=20, anchor="middle")
            s.text(x, y + 15, e[i] or "bit 0", size=15.5, color=P['faint'], anchor="middle")
clock(178, 306, 108, 11, True)
s.rich(24, 156, "11 limbs", size=16, bold=True)
for k, l in enumerate((9, 12, 18)):
    cy = 190 + 112 * k
    clock(470, cy, 42, l, False)
    s.text(412, cy + 5, l, size=16, bold=True, anchor="end")
s.rule(486)
e, f = limbs(11); c = 20; y0 = 562; mark = 3
for x0, order, name in ((24, list(range(11)), "ordered by bit position"), (296, sorted(range(11), key=lambda i: f[i]), "ordered by power of $t$")):
    s.rich(x0, 520, name, size=16, bold=True)
    for b, j in enumerate(order):
        s.math(x0 + c * b + c / 2 - .75, y0 - 8, str(f[j]), size=16, anchor="middle")
        for a, k in enumerate(order):
            i = (k - j) % 11                           # limb i of a times limb j of b goes to limb k
            two = e[i] + e[j] - N * (i + j >= 11) - e[k]
            assert two in (0, 1) and two == (f[k] < f[j])
            s.rect(x0 + c * b, y0 + c * a, c - 1.5, c - 1.5, fill=O if two else P['g5'])
            if f[i] == mark: s.circle(x0 + c * b + c / 2 - .75, y0 + c * a + c / 2 - .75, 3.6, fill=P['ink'])
s.circle(30, 807, 3.6, fill=P['ink']); s.rich(42, 812, "one limb of $a$ in the matrix of multiplication by $a$", size=15.5, color=P['sub'])
s.save("09-ring")
