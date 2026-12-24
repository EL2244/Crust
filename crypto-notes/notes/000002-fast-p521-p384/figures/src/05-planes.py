#!/usr/bin/env python3
# One table scan in byte planes answers sixteen table lookups (pshufb).
import hashlib
from kit import SVG, P
h = hashlib.sha256(b"digits 151").digest()
r = [b & 31 for b in h[:16]]                                   # wanted entry, for each of sixteen columns
plane = list(hashlib.sha256(b"one byte of 32 entries").digest())
pshufb = lambda v, c: [0 if x & 0x80 else v[x & 15] for x in c]
ctl = [[(x ^ 16 * g) + 0x70 for x in r] for g in (0, 1)]
part = [pshufb(plane[16 * g:16 * g + 16], ctl[g]) for g in (0, 1)]
assert [a | b for a, b in zip(*part)] == [plane[x] for x in r]
hit = [[not c & 0x80 for c in ctl[g]] for g in (0, 1)]

s = SVG(540, 784, aria="A table of 32 entries of 96 bytes is stored so that one register holds the same byte of sixteen entries. A byte shuffle selects that byte for sixteen columns at once and returns zero where the entry lies in the other group; the two results are combined by OR. The table is read once, whereas masked scans read it sixteen times.")
s.title("Batched table lookup with byte planes:\nsixteen lookups in one scan", "Each register holds the same byte of sixteen entries.\nNumbers: index of the entry requested by each of sixteen columns.")
B, Gn, O = P['blue'], P['green'], P['orange']; hue = (B, Gn); wash = (P['blueWash'], P['greenWash'])
X0, X1, gap = 24, 516, 12
w = (X1 - X0 - gap) / 32; ex = lambda i: X0 + i * w + (gap if i > 15 else 0)
ty, th, F = 168, 96, 5                                          # one unit of height a byte; F is the followed column
s.text(X0, ty - 10, "entries 0 to 15", size=15.5, color=B, bold=True); s.text(ex(16), ty - 10, "entries 16 to 31", size=15.5, color=Gn, bold=True)
s.text(X1, ty - 10, "96 bytes", size=15.5, color=P['faint'], anchor="end")
for i in range(32): s.rect(ex(i) + .7, ty, w - 1.4, th, fill=O if i == r[F] else P['g5'], opacity=.55 if i == r[F] else None)
py = ty + 60
for g in (0, 1): s.rect(ex(16 * g) - 1, py, 16 * w + 2, 4, fill=hue[g])
ry = ty + th + 30
for g in (0, 1):
    for x in (ex(16 * g) - 1, ex(16 * g) + 16 * w + 1): s.line(x, py + 4, x, ry, color=hue[g], w=.8)
    for i in range(16): s.rect(ex(16 * g + i) + .7, ry, w - 1.4, w - 1.4, fill=hue[g])
s.text(ex(0) + 6, ry - 8, "one byte plane, two registers", size=15.5, color=P['sub'])
cw = (X1 - X0) / 16; cx = lambda c: X0 + c * cw; ch = 25
oy = [ry + 170, ry + 170 + ch + 8]
for c in range(16):
    g = r[c] >> 4; col, ww = (O, 2.2) if c == F else (hue[g], 1.0)
    s.wire(ex(r[c]) + w / 2, ry + w, cx(c) + cw / 2, oy[0] - 6, color=col, w=ww, bend=.45)
    s.line(cx(c) + cw / 2, oy[0] - 6, cx(c) + cw / 2, oy[g], color=col, w=ww)
for g in (0, 1):
    for c in range(16):
        if hit[g][c]:
            s.rect(cx(c) + 1.2, oy[g], cw - 2.4, ch, fill=wash[g]); s.text(cx(c) + cw / 2, oy[g] + 18, str(r[c]), size=15.5, color=hue[g], bold=True, anchor="middle")
        else: s.rect(cx(c) + 1.7, oy[g] + .5, cw - 3.4, ch - 1, stroke=P['line'], sw=1)
ly = oy[1] + ch + 22
s.text(X0, ly, "two byte shuffles, combined by OR; an empty cell is zero", size=15.5, color=P['sub'])
by = ly + 14
for c in range(16):
    s.rect(cx(c) + 1.2, by, cw - 2.4, th, fill=O if c == F else P['g5'], opacity=.55 if c == F else None)
    s.rect(cx(c) + 1.2, by + 60, cw - 2.4, 4, fill=hue[r[c] >> 4])
s.text(X0, by + th + 20, "after 96 planes: sixteen complete entries", size=15.5, color=P['sub'])
fy = by + th + 48; s.rule(fy)
for k, (name, m) in enumerate((("masked scans", 16), ("byte planes", 1))):
    y = fy + 16 + 27 * k; s.text(X0, y + 14, name, size=15.5)
    for i in range(m): s.rect(140 + 20.5 * i, y, 17.5, 17.5, fill=P['g3'])
s.text(140 + 26, fy + 16 + 27 + 14, "each square is one pass over the table", size=15.5, color=P['sub'])
s.save("05-planes")
