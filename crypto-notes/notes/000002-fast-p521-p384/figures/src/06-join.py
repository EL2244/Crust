# Which bit positions meet in a step: toy with 16 positions; every verdict by trying all signs.
from kit import *
import itertools
O, B, V = P['orange'], P['blue'], P['vermil']
teeth = [0, 4, 8, 12]
def meets(r, a, tied=None):
    """share of sign patterns with R = +-A; tied = two positions of R that have one sign"""
    free = [p for p in r if not tied or p != tied[1]]; hit = tot = 0
    for sr in itertools.product((1, -1), repeat=len(free)):
        sg = dict(zip(free, sr))
        if tied: sg[tied[1]] = sg[tied[0]]
        R = sum(sg[p] << p for p in r)
        for sa in itertools.product((1, -1), repeat=len(a)):
            A = sum(x << p for x, p in zip(sa, a)); tot += 1; hit += R in (A, -A)
    return hit, tot
cases = [("final combination of lanes", "2R + A", "2R", [p + 1 for p in teeth], "A", teeth, None),
         ("final combination of lanes", "(R + A) + R", "R", teeth, "A", teeth, None),
         ("the same, lowest digit of R tripled", "", "R", [0, 1, 4, 8, 12], "A", teeth, (0, 1)),
         ("four-bit window", "(R + T) + R", "R", list(range(3, 15)), "T", [0, 1, 2, 3], None),
         ("comb column, four tables", "(R + A) + (R + B)", "R", teeth, "A", [0, 4], None)]
s = SVG(540, 690, "Five double-and-add steps, each drawn as the bit positions used by the two operands of its first addition. The operands can be equal or opposite only in the final combination of lanes computed as (R + A) + R, where both use the same positions.")
s.title("Bit positions of the operands in five\ndouble-and-add steps", "Example with 16 positions; a cell is a term $±2^i$.\nOutlined: a position used by one operand only.")
c, xr, y = 22, 436, 146
X = lambda p: xr - (p + 1) * c
s.text(xr + 12, y - 20, "equal or\nopposite", size=15.5, color=P['sub'])
for name, f, rn, r, an, a, tied in cases:
    hit, tot = meets(r, a, tied); col = V if hit else P['sub']
    assert bool(hit) == (set(r) == set(a))
    s.text(24, y, name, size=15.5, color=P['sub'])
    if f: s.math(xr, y + 1, f, size=18, anchor="end")
    for k, (nm, pl, cc) in enumerate(((rn, r, O), (an, a, B))):
        yy = y + 14 + k * 28
        s.math(X(15) - 12, yy + 17, nm, size=19, color=cc, bold=True, anchor="end")
        for p in range(16): s.rect(X(p), yy, c - 2, c - 1, fill=cc if p in pl else P['g6'])
    if tied: s.rect(X(1), y + 14, 2 * c - 2, c - 1, fill=O)
    lone = min(set(r) ^ set(a), default=None)
    if lone is not None:
        yy = y + 14 + (0 if lone in r else 28); s.rect(X(lone) - 2.5, yy - 2.5, c + 3 + (c if tied else 0), c + 4, stroke=P['ink'], sw=1.8)
        s.text(xr + 12, y + 45, "never", size=16, color=col)
    else:
        assert tot == 8 * hit
        s.text(xr + 12, y + 45, "1 in 8", size=16, color=col, bold=True)
    y += 104
for p in (0, 4, 8, 12): s.text(X(p) + c / 2 - 1, y - 20, str(p), size=15.5, color=P['faint'], anchor="middle")
s.text(X(15) - 12, y - 20, "bit", size=15.5, color=P['faint'], anchor="end")
s.h = y - 4
s.save("06-join")
