from kit import *
# Limb formats to scale: a box is what the multiplier reads of one operand, the filled part is the limb, the rest is room for uncarried sums.
B, O, V, K, SUB = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub']
ceil = lambda n, l: [-(-n*(i+1)//l) + (n*i//-l) for i in range(l)]        # widths of limbs at bits ceil(n i / l)
half = [0, 44, 87, 131, 174, 218]; e12 = [261*h + s for h in (0, 1) for s in half] + [522]
rows = [("IFMA", "52 bits", 52, 2, [("P-384", [48]*8, "8 × 48"), ("P-521", ceil(521, 11), "11 × 48 or 47"), ("P-521", [52]*10, "10 × 52 plus one bit")]),
        ("Double-precision FMA", "53 bits plus sign", 54, 2, [("P-384", [48]*8, "8 × 48"), ("P-521", ceil(521, 11), "11 × 48 or 47"), ("P-521", [b-a for a, b in zip(e12, e12[1:])], "12 × 44 or 43")]),
        ("32-bit integers", "31 bits plus sign", 32, 1, [("P-384", [28]*13 + [20], "14 × 28"), ("P-384", [24]*16, "16 × 24"), ("P-521", ceil(521, 18), "18 × 29")])]
s = SVG(540, 700, "Limb formats of P-384 and P-521 for three vector multipliers, to scale.")
s.title("Limb formats of P-384 and P-521\nfor three vector multipliers",
        "Box: multiplier operand, to scale. Blue: limb. Orange: spare bits.\nRight: multiply instructions per schoolbook multiplication.")
u, x0, h, y = 0.66, 24, 20, 140
for name, gloss, box, per, fs in rows:
    s.rule(y); s.text(x0, y+24, name, size=16, bold=True); s.text(516, y+24, gloss, size=15.5, color=SUB, anchor="end"); y += 34
    for curve, ws, lab in fs:
        n = int(curve[2:]); over = n - sum(ws); assert over in (0, 1, -1) and max(ws) <= box
        s.text(x0, y+17, curve, size=15.5, color=K, bold=True); s.text(x0+58, y+17, lab, size=15.5, color=SUB)
        yy = y + 25
        for i, w in enumerate(ws):
            x = x0 + i*(box*u + 2)
            s.rect(x, yy, w*u, h, fill=B)
            if box > w: s.rect(x + w*u, yy, (box-w)*u, h, fill=O)
        if over == 1: s.rect(x0 + len(ws)*(box*u + 2) + 3, yy-4, 2.2, h+8, fill=V)      # the 521st bit, drawn three bits wide
        s.text(516, yy+16, str(per*len(ws)**2), size=17, color=K, bold=True, anchor="end")
        y += 55
    y += 6
s.h = y + 4
s.save("10-limbs")
