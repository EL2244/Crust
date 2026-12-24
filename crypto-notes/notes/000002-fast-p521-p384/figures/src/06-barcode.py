# The same rule for combs and split scalars: the bits of n, and the bits inverted by the last operand.
from kit import *
N = {384: 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
     521: 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}
assert all(pow(3, n - 1, n) == 1 for n in N.values())
B, V = P['blue'], P['vermil']
T = 528; x0, x1 = 24, 516; u = (x1 - x0) / T
X = lambda i: x1 - (i + 1) * u          # left edge of bit i
def bad(n, t, places):
    """odd K < n for which the last addition, of the sum over these bit positions, has equal operands"""
    M = sum(1 << p for p in places)
    return [K for m in range(1, 2**t // n + 1, 2) for K in [(m * n) ^ 2 * M] if K < n]
rows = {384: [("four bases, four-bit digits", 384, [96 * j + i for j in range(4) for i in range(4)]),
              ("eight lanes, 48 teeth", 384, [8 * j for j in range(48)])],
        521: [("13 columns, lowest table last", 521, [13 * j for j in range(6)]),
              ("2 columns, lowest table last", 521, [2 * j for j in range(6)]),
              ("eight lanes, 66 teeth", 528, [8 * j for j in range(66)])]}
s = SVG(540, 664, "The bits of the group orders of P-384 and P-521, with the bits that the mask 2M of the last addition inverts in five layouts. An exceptional scalar below n exists exactly when the highest inverted bit of n is set.")
s.title("Bits of $n$ inverted by the mask of the\nlast addition, for five layouts", "Dark: ones of $n$. Ticks: bits inverted in $n ⊕ 2M$. Dot: the highest\nof them; an exceptional scalar below $n$ exists if it is set in $n$.")
y = 164
for xx, col, lab in ((250, V, "exceptional scalar"), (420, B, "none")):
    s.dot(xx, y - 5, col, r=4.2, ring=1); s.text(xx + 10, y, lab, size=15.5, color=col, bold=True)
for cv in (384, 521):
    n = N[cv]; s.text(x0, y, "P-%d" % cv, size=16, bold=True); y += 10; yb = y
    s.rect(x0, y, x1 - x0, 30, fill=P['g6'])
    i = 0
    while i < T:
        j = i
        while n >> j & 1: j += 1
        if j > i: s.rect(X(j - 1), y, (j - i) * u, 30, fill=P['g1'])
        i = j + 1
    y += 30
    for name, t, places in rows[cv]:
        b = bad(n, t, places); top = max(places) + 1; assert len(b) == (n >> top & 1)
        col = V if b else B; y += 34; xt = X(top) + u / 2
        s.line(xt, yb + 30, xt, y - 9, color=col, w=1)
        for p in places: s.line(X(p + 1) + u / 2, y - 9, X(p + 1) + u / 2, y + 9, color=P['g2'], w=1)
        s.dot(xt, y - 9, col, r=4.2, ring=1)
        lab = "%s: bit %d %s" % (name, top, "set" if n >> top & 1 else "clear")
        s.text(x1 - (20 if top == 66 else 0), y + 29, lab, size=15.5, color=col, bold=True, anchor="end"); y += 30
    y += 40
y -= 22
s.line(x0, y, x1, y, color=P['g3'], w=1)
for i in (512, 384, 256, 128, 0):
    s.line(X(i) + u / 2, y, X(i) + u / 2, y + 4, color=P['g3'], w=1); s.text(X(i) + u / 2 + (2 if i == 0 else 0), y + 21, str(i), size=15.5, color=P['faint'], anchor="end" if i == 0 else "middle")
s.text((X(512) + X(384)) / 2, y + 21, "bit", size=15.5, color=P['faint'], anchor="middle")
s.save("06-barcode")
