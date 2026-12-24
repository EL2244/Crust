# The reduction modulo p = 2^384 - 2^128 - 2^96 + 2^32 - 1 in two folds of three words, to scale.
import random
from kit import *
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
terms = [(0, 1), (128, 1), (96, 1), (32, -1)]
assert sum(sg << sh for sh, sg in [(a, b) for a, b in terms if b > 0]) - 2**32 == 2**384 - p
times = lambda h: sum(sg * (h << sh) for sh, sg in terms)
for _ in range(2000):                                   # the steps drawn, on sums of up to three products
    z = lambda: random.choice([random.getrandbits(384), 2**384 - 1, p, p - 1])
    v = z() * z() + random.choice([0, 1, 2]) * z() * z()
    u = v % 2**576 + (times(v >> 576) << 192) + 2**384
    r = u % 2**384 + times(u >> 384)
    assert u >> 576 <= 1 and r >> 384 <= 1 and (r if r >> 384 else r + p) % 2**384 == v % p
s = SVG(540, 636, aria="Reduction modulo the P-384 prime: twelve words are folded to nine and then to six, each time by adding four shifted copies of the top three words")
s.title("P-384 reduction in two folds of three words", "$2^{384} = 1 + 2^{128} + 2^{96} − 2^{32}$ modulo $p$. Columns are 64-bit words.")
w = 38; X = lambda bit: 516 - bit * w / 64; B, V = P['blue'], P['vermil']; h = 22
top = 124
for k in range(13): s.line(X(64 * k), top, X(64 * k), top + 34, color=P['line'], w=.6)
for k in range(12): s.text(X(64 * k + 32), top - 8, k, size=15.5, color=P['faint'], anchor="middle")
def words(y, n, hi):
    for k in range(n): s.rect(X(64 * k + 64) + 1, y, w - 2, h, fill=B if k >= hi else P['g4'])
def guides(lo, hi, y1, y2):
    for k in range(lo, hi + 1): s.line(X(64 * k), y1, X(64 * k), y2, color=P['line'], w=.6)
def fold(y, base, name):
    for k, (sh, sg) in enumerate(terms):
        yy = y + 34 * k + (8 if k > 1 else 0); col = V if sh % 64 else B; lo = base + sh; cuts = [lo] + [c for c in range(0, 800, 64) if lo < c < lo + 192] + [lo + 192]
        for a, b in zip(cuts, cuts[1:]):
            if sg > 0: s.rect(X(b) + 1, yy, X(a) - X(b) - 2, h, fill=col)
            else: s.rect(X(b) + 1.8, yy + .8, X(a) - X(b) - 3.6, h - 1.6, fill="white", stroke=col, sw=1.6)
        s.math(X(lo + 192) - 8, yy + 18, ("+ " if sg > 0 else "− ") + (f"2^{{{sh}}}" if sh else "") + name, size=20, color=col, anchor="end", bold=True, halo=True)
    return y + 34 * 4 + 8
y = top + 6; words(y, 12, 9)
s.bracket(X(768) + 1, X(576) - 1, y + h + 5, None, color=B); s.math(X(768) - 8, y + 18, "h", size=21, color=B, anchor="end", bold=True)
guides(3, 9, y + 28, 358)
y = fold(y + 46, 192, "h")
s.dot(X(384) - 5, y + 8, r=4.5); s.math(X(384) - 18, y + 15, "+ 2^{384}", size=20, anchor="end", bold=True, halo=True)
s.path(f"M{X(192) + 8},{y - 68} h5 v56 h-5", color=V, w=1.2); s.text(X(192) + 22, y - 45, "one shift\nby 32 bits", size=15.5, color=V, bold=True)
y += 30; s.line(X(576), y, 516, y, color=P['ink'], w=1.2)
y += 8; words(y, 9, 6); s.math(X(576) - 8, y + 18, "h′", size=21, color=B, anchor="end", bold=True)
s.bracket(X(576) + 1, X(384) - 1, y + h + 5, None, color=B)
guides(0, 6, y + 28, y + 46 + 144)
y = fold(y + 46, 0, "h′")
s.line(X(384) - 14, y, 516, y, color=P['ink'], w=1.2)
y += 8; words(y, 6, 9); s.dot(X(384) - 8, y + h / 2, r=4.5)
s.rich(X(384) - 22, y + 17, "carry set: value $≥ p$", size=16, bold=True, anchor="end")
s.rich(516, y + 52, "carry clear: masked addition of $p$", size=16, color=P['sub'], anchor="end")
s.save("09-fold")
