"""Figure A-call: one ECDH call in C and Rust, by the comb of the programs and by a routine (fastp_ecdh and on_secret in code/small/c/curve.c)."""
from kit import *
O, B = P['orange'], P['blue']
MONO = "'DejaVu Sans Mono', monospace"
s = SVG(540, 800, aria="The steps of one ECDH call in C and Rust, with the comb of the bytecode programs and with a routine")
y = s.title("One ECDH call in C and Rust", "Grey: compiled code. Blue: runs of the interpreter before the key\nis read. Orange: the one run on the key. Time runs downward.")
xl, xr, w, h, gap = 24, 278, 238, 50, 6
def box(x, y, wide, what, code, fill, hh=h):
    s.rect(x, y, wide, hh, fill=fill)
    n = what.count("\n") + 1
    top = y + (hh - 20 * (n + bool(code))) / 2 + 15
    s.rich(x + wide / 2, top, what, size=15.5, anchor="middle", lh=1.29)
    if code: s.text(x + wide / 2, top + 20 * n, code, size=14, color=P['sub'], anchor="middle", font=MONO)
    return y + hh + gap
y += 40
s.text(xl + w / 2, y, "comb of the programs", size=16, bold=True, anchor="middle"); s.text(xr + w / 2, y, "routine", size=16, bold=True, anchor="middle")
y = box(24, y + 14, 492, "choose the program; copy constants, point and seed", "", P['g5'], 34)
box(xr, y, w, "check the point", "MUL  SQR  CHECK", P['blueWash'], 2 * h + 20 + gap + 34 + gap)
y = box(xl, y, w, "check the point", "MUL  SQR", P['blueWash'])
y = box(xl, y, w, "double it; make the table\nat a random scale", "TWICE  MUL  SUB", P['blueWash'], h + 20)
y = box(xl, y, w, "move the entries", "", P['g5'], 34)
y += 14; y0 = y; y += 8
W = P['orangeWash']
y = box(32, y, 476, "set the processor mode; read and check the key", "LOAD  CHECK", W)
y1 = y
y = box(32, y, w - 8, "digits, table scans", "DIGITS  SCAN", W)
y = box(32, y, w - 8, "column steps $R ← 2R + T$", "STEP", W)
box(xr, y1, w - 8, "point to a random scale", "MUL", W)
box(xr, y1 + h + gap, w - 8, "$[k]P$ in one instruction", "TIMES", W)
y1 = y
y = box(32, y, w - 8, "invert the scale", "INVERT", W)
box(xr, y1, w - 8, "invert or divide by the scale", "INVERT  DIVIDE", W)
y = box(32, y, 476, "write $x$; clear memory, registers and stack", "STORE  END", W)
s.rect(24, y0, 492, y - y0 + 2, stroke=O, sw=2)
s.h = int(y + 24)
s.save("A-call")
