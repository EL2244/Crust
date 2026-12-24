#!/usr/bin/env python3
# An inversion as batches of divsteps with the update one batch behind, and one batch in program order.
from kit import *
from ablations import rows
# the loop of invert52, one letter an instruction, in program order, by the remarks of the generator:
# S first and s other instructions of a step, o hand-overs between inner batches, v other vector instructions and prefetches
text = open(os.path.dirname(os.path.abspath(__file__)) + "/../../code/small/asm/machine_x86_64.S").read()
body = re.search(r"\nLinvert52_pass:\n(.*?)\tsubq \$768", text, re.S)[1]
kind = lambda i: "S" if i.startswith("bzhiq") else "s" if "/* step" in i else "o" if "handOver" in i else "v"
LOOP = "".join(kind(l.strip()) for l in body.split("\n") if re.match(r"\t[a-z]", l))
PASSES, STEPS = 20, LOOP.count("S")
assert (STEPS, STEPS + LOOP.count("s"), LOOP.count("o"), len(LOOP)) == (51, 383, 36, 651)
whole, bare = (float(rows("divsteps", comparison="batch", curve="P-384", core="Ice Lake", form=f)[0]["cycles"]) for f in ("the code", "the code; without vector instructions"))
O, B, G, SUB = P['orange'], P['blue'], P['g4'], P['sub']
s = SVG(540, 600, "An inversion as 20 batches of divsteps with the update of the full-length numbers delayed by one batch, and the instructions of one batch in program order.")
s.title("Inversion in batches of divsteps, with\nthe update delayed by one batch", "P-384, ifma, Ice Lake: 20 batches of 51 divsteps.\nTime runs to the right.")
L, R = 24, 516
W, GAP, J, JM = 98, 60, 20, 16               # a batch, the batches left out, the hand-overs at the end and in the middle of a batch
X = {1: L, 2: L + W, 3: L + 2 * W, PASSES: L + 3 * W + GAP}; X[PASSES + 1] = X[PASSES] + W
ys, yu, H = 150, 262, 44
s.text(L, ys - 12, "divsteps on single words", color=O, bold=True)
for k in (1, 2, 3, PASSES):
    s.rect(X[k], ys, W - J - 1, H, fill=O); s.rect(X[k] + W - J, ys, J - 1.5, H, fill=P['g2'])
    s.rect(X[k] + (W - J - JM) / 2 - 1, ys, JM + 1, H, fill="white"); s.rect(X[k] + (W - J - JM) / 2, ys, JM - 1, H, fill=P['g2'])
    s.text(X[k] + (W - J - JM) / 4, ys + 28, str(k), size=18, color=P['ink'], bold=True, anchor="middle")
for k in (1, 2, PASSES - 1):                 # the matrix of batch k is applied during batch k + 1
    s.rect(X[k + 1], yu, W - J - 1, H, fill=B); s.text(X[k + 1] + (W - J) / 2, yu + 28, str(k), size=18, color="#ffffff", bold=True, anchor="middle")
s.rect(X[PASSES + 1], yu, R - X[PASSES + 1], H, fill=B); s.text((X[PASSES + 1] + R) / 2, yu + 28, str(PASSES), size=18, color="#ffffff", bold=True, anchor="middle")
s.rect(X[PASSES] - J, ys, J - 1.5, H, fill=P['g2'])          # the hand-over of the batch before the last
for yy, dx in ((ys, (GAP - J) / 2), (yu, GAP / 2 - J / 2)): s.text(X[3] + W + dx, yy + 26, "· · ·", size=18, color=SUB, anchor="middle", bold=True)
for k in (1, 2, PASSES):                     # down: a matrix
    s.wire(X[k] + W - 4, ys + H + 2, X[k] + W + 21, yu - 3, color=O, w=2, arrow=True)
s.wire(X[PASSES] - 4, ys + H + 2, X[PASSES] + 21, yu - 3, color=O, w=2, arrow=True)
for k in (2, 3):                             # up: low words of the updated f and g
    s.wire(X[k] + W - J - 18, yu - 2, X[k] + W - J + 4, ys + H + 3, color=B, w=2, arrow=True)
s.text(X[1] + W - 4, ys + H + 42, "matrix", size=15.5, color=O, bold=True, anchor="end")
s.text(X[3] + W - 17, ys + H + 48, "low words", size=15.5, color=B, bold=True)
s.text(L, yu + 18, "update of", color=B, bold=True); s.rich(L, yu + 39, "$f, g, d, e$", size=17, color=B)
s.rect(X[PASSES + 1], ys, R - X[PASSES + 1], H, fill=G)      # the loop turns once more for the last update, and these steps are discarded
s.text(R, ys - 12, "discarded", size=15.5, color=SUB, anchor="end")
# one batch in program order
yb = yu + H + 6; yq = yb + 76; x1, x2 = X[3], X[3] + W - 1.5; L2 = 96
s.path(f"M{x1:.1f},{yb:.1f} v5 H{x2:.1f} v-5", color=SUB, w=1.2)
s.line(x1, yb + 5, L2, yq - 6, color=P['line'], w=.9); s.line(x2, yb + 5, R, yq - 6, color=P['line'], w=.9)
s.text((x1 + x2) / 2 + 14, yq - 16, f"one batch: {len(LOOP)} instructions", size=15.5, color=SUB, anchor="middle")
w = (R - L2) / len(LOOP); TH = 34
rows = {"s": (yq, O), "o": (yq + TH + 8, P['g2']), "v": (yq + 2 * (TH + 8), B)}
i = 0
while i < len(LOOP):
    c = LOOP[i].lower(); j = i + 1
    while j < len(LOOP) and LOOP[j].lower() == c and LOOP[j] != "S": j += 1
    yy, col = rows[c]; gap = .9 if LOOP[i] == "S" else 0
    s.rect(L2 + i * w + gap, yy, max((j - i) * w - gap, .45), TH, fill=col); i = j
for c, t in (("s", "divsteps"), ("o", "hand-over"), ("v", "update")):
    s.text(L, rows[c][0] + 22, t, size=14, color=rows[c][1], bold=True)
yt = yq + 3 * (TH + 8) + 20
s.rich((L2 + R) / 2, yt, f"{whole:.0f} cycles; {bare:.0f} without the vector instructions", size=16, bold=True, anchor="middle")
s.h = int(yt + 24)
s.save("07-tail")
