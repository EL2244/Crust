"""Figure 14-layers: one ECDH call read at nine levels, and what ties each level to the next; the examples are from code/small/gen/times521x.go."""
from kit import *
O, B, K = P['orange'], P['blue'], P['g2']
MONO = "'DejaVu Sans Mono', monospace"
s = SVG(540, 960, aria="Nine levels of description of one ECDH call in C and Rust, the proofs that link them, and the trusted components")
y = s.title("Levels of the proof for C and Rust\nand the trusted components",
            "Blue: Lean theorems. Orange: trusted and tested.\nDashed grey: untrusted tools.")
x0, w, h, pitch = 24, 300, 44, 88
rows = [("specification", "m", '"ecdh"(k, P)  "on bytes"', O), ("bytecode program", "c", "CHECK TIMES …", None),
        ("scalar multiple", "m", "[k]P,  1 ≤ k < n", None),
        ("digit layout", "m", "R ← 64R + dP", None), ("field formula", "m", "Z′ = 2ZY", None),
        ("machine words", "m", "h = ⌊ab / 2^{64}⌋", None), ("assembly", "c", "mulx %rbp,%rax,%rbx", None),
        ("machine code", "c", "c4 e2 fb f6 dd", None), ("processor", "p", "", O)]
links = [("theorems on the programs", B), ("meaning of the instructions", B), ("digit lemmas, layout checker", B), ("formula theorems", B), ("arithmetic checker", B),
         ("symbolic executor", B), ("script, assembler", O), ("processor model", O)]
top = y + 30; Y = [top + i * pitch for i in range(len(rows))]; xl = x0 + 22
for i, (name, kind, t, c) in enumerate(rows):
    last = kind == "p"
    s.rect(x0, Y[i], w, h, fill=P['orangeWash'] if c else P['wash'])
    if kind == "c":
        s.text(x0 + w - 10, Y[i] + 28, t, size=15.5, anchor="end", font=MONO)
        s.text(x0 + 10, Y[i] + 28, name, size=15.5, color=P['sub'])
    else:
        s.text(x0 + 10, Y[i] + 28, name, size=15.5, color=P['sub'])
        if t: s.math(x0 + w - 10, Y[i] + 29, t, size=18, anchor="end")
    if not last:
        lab, c2 = links[i]
        s.line(xl, Y[i] + h, xl, Y[i + 1], color=c2, w=5, dash=None if c2 == B else "5 4")
        s.text(xl + 14, Y[i] + h + 30, lab, size=15.5, color=c2, bold=True)
# producers that are not trusted, each pointing at what it makes
xr, wr = 362, 136
def producer(yc, t, targets):
    n = t.count("\n") + 1; hh = 16 + 20 * n
    s.rect(xr, yc - hh / 2, wr, hh, stroke=P['g3'], dash="4 3")
    s.text(xr + wr / 2, yc - hh / 2 + 23, t, size=15.5, color=P['sub'], anchor="middle", lh=1.29)
    for tx, ty in targets:
        s.path(f"M{xr},{yc:.1f} C{xr - 22},{yc:.1f} {tx + 30},{ty:.1f} {tx},{ty:.1f}", color=K, w=1.2, arrow=True)
mid = lambda i: Y[i] + h + 24
producer(mid(3), "proof scripts", [(xl + 158, mid(3))])
producer(mid(4), "hint search", [(xl + 170, mid(4))])
producer(Y[6] + h / 2, "generator,\norder search", [(x0 + w + 4, Y[6] + h / 2)])
# the compiled code, which writes the programs and calls the assembly
xc = xr + wr / 2
s.rect(xr, Y[1], wr, h, fill=P['wash']); s.text(xc, Y[1] + 28, "C, Rust source", size=15.5, anchor="middle")
s.path(f"M{x0 + w},{Y[0] + h / 2} H{xr + 22} V{Y[1]}", color=B, w=5, cap="butt")
s.text(xr + 36, Y[0] + h / 2 + 5, "theorems on\nthe source", size=15.5, color=B, bold=True, lh=1.29)
s.path(f"M{xr + wr},{Y[1] + h / 2} h15.5 V{Y[7] + h / 2} H{x0 + w}", color=O, w=5, dash="5 4", cap="butt")
s.text(516, Y[7] + h / 2 + 26, "parsers, compilers", size=15.5, color=O, bold=True, anchor="end")
s.h = int(Y[8] + h + 20)
s.save("14-layers")
