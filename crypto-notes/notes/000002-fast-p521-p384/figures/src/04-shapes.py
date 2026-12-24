# Three layouts of [k]P on P-384. Lengths are shares of one call's cycles (Ice Lake, warm; bench/ablations/results).
from kit import *
from shapes_data import *
# phase list: (kind, count, cycles); kinds: D doubling on the chain, R doubling in the slope plane, A addition on the chain,
# T table made serially, L work in lanes, I inversion and the end of the call
def windows(ws, d, a): return [x for w in ws for x in (('D', w, w*d), ('A', 1, a))]
M = "ice-lake"
# Phases by time stamps, as shares of the call without stamps. In lanes, additions take the time of their step, and the rest of the chain goes to the doublings.
def parts(form, comparison, backend):
    p, c = phases(M, form, backend), calls(M, comparison, backend)[form][0]
    return c, {n: v*c/sum(p.values()) for n, v in p.items()}
def lanes(form, ws):
    (c, p), a = parts(form, "shape-256", "ifma"), step(M, "addition on the chain")
    return c, p["run"], p["lanes"], windows(ws, (p["chain"] - len(ws)*a)/sum(ws), a)
c1, p1 = parts("one table", "designs", "mulx")
cm, rm, lm, wm = lanes("four merged digits", [16]*23)
c4, r4, l4, w4 = lanes("four bases", [4]*23)
rest = lambda c, ph: ph + [('I', 1, c - sum(x[2] for x in ph))]
SH = [
 ("single table", "mulx, one lane", 1, c1, rest(c1, [('T', 1, p1["run"] + p1["lanes"] + p1["look-ups"])] + windows([6]*63, p1["chain"]/378, p1["additions"]/63))),
 ("merged digits", "IFMA, four lanes", 4, cm, rest(cm, [('R', 14, rm), ('L', 4, lm)] + wm)),
 ("run-time comb", "IFMA, four lanes", 4, c4, rest(c4, [('R', 290, r4), ('L', 4, l4)] + w4)),
]
cnt = lambda ph, k: sum(n for q, n, c in ph if q in k)
for nm, be, ln, tot, ph in SH: assert abs(sum(c for q, n, c in ph)-tot) < 2, nm
assert [cnt(s[4], 'DR') for s in SH] == [378, 382, 382] and [cnt(s[4], 'A') for s in SH] == [63, 23, 23]
assert 63*6+6 == 384 == 24*16 == 4*96 == 4*24*4          # every bit of the scalar is covered
for nm, be, ln, tot, ph in SH: print(nm, {k: round(100*sum(c for q, n, c in ph if q == k)/tot, 1) for k in 'TLRDAI'})

s = SVG(540, 900, "Timelines of one P-384 variable-base multiplication in three layouts: single table, merged digits and run-time comb.")
s.title("Three layouts for variable-base\nmultiplication on P-384", "One ECDH call per column, Ice Lake; time runs downwards. Length:\nshare of the call’s cycles. Width: points processed in parallel.")
TOP, H, LW, PITCH = 196, 620, 11, 14
CX = [58, 238, 416]
GREY, ADD, LANE, PLANE, INV = P['g3'], P['vermil'], P['blue'], P['orange'], P['ink']
def lab(x, y, n, t, c):
    s.text(x, y, n, size=17, bold=True, color=c); s.text(x, y+19, t, size=15.5, color=c)
for (nm, be, ln, tot, ph), cx, hx in zip(SH, CX, (24, 190, 372)):
    s.text(hx, 146, nm, size=17, bold=True); s.text(hx, 166, be, size=15.5, color=P['sub'])
    y = TOP; u = H/tot; pos = {}; gap = 0
    for q, n, c in ph:
        h = c*u; pos.setdefault(q, [y, y]); pos[q][1] = y+h
        if q in 'DR': s.rect(cx-LW/2, y, LW, h+.3, fill=GREY if q == 'D' else PLANE)
        if q == 'T': s.rect(cx-LW/2, y, LW, h, fill=LANE)
        if q == 'I': s.rect(cx-LW/2, y, LW, h, fill=INV)
        if q == 'L':
            for l in range(ln): s.rect(cx-LW/2-l*PITCH, y, LW, h, fill=LANE)
        y += h
    y = TOP
    for q, n, c in ph:                                   # additions last, so that they lie on top
        if q == 'A': s.rect(cx-LW/2-4, y, LW+8, c*u, fill=ADD)
        y += c*u
    assert abs(y-TOP-H) < .1
    lx = cx+18; D, A = cnt(ph, 'D'), cnt(ph, 'A')
    if 'T' in pos: s.text(lx-2, TOP+33, "1 table", size=17, bold=True, color=LANE)
    if nm == "merged digits": lab(lx-2, pos['L'][0]+40, "4 tables", "72 sums", LANE); s.text(lx-2, TOP+14, "14 doublings", size=15.5, color="#b87d00")
    if nm == "run-time comb":
        r0, r1 = pos['R']; f = lambda i: r0+(r1-r0)*i/290
        for l, i in ((3, 0), (2, 96), (1, 192)):          # the bases leave the chain of consecutive doublings and go down to their lanes
            x = cx-l*PITCH; yy = max(f(i), r0+.8)
            s.path(f"M{cx-LW/2:.1f},{yy:.1f} H{x+5:.1f} q-5,0 -5,5 V{r1:.1f}", color=LANE, w=1.4, cap="butt")
        for i, t in ((0, "P"), (96, "2^{96}P"), (192, "2^{192}P"), (288, "2^{288}P")):
            s.math(lx, f(i)+(10 if i == 0 else 6 if i < 288 else 0), t, size=18, color=LANE)
        lab(lx-4, f(128), "290", "doublings,\nslope plane", "#b87d00")
        lab(lx-2, pos['L'][0]+52, "4 tables", "72 sums", LANE)
    m = (pos['A'][0]+pos['A'][1])/2
    lab(lx, m-34, str(D), "doublings", P['sub']); lab(lx, m+14, str(A), "additions", ADD)
    if cx == CX[0]: s.text(lx, TOP+H-3, "inversion, final steps", size=15.5)
    s.text(hx, TOP+H+36, f"{tot/1000:.0f}k cycles", size=16, bold=True)
    sh = 100*sum(c for q, n, c in ph if q in 'DR')/tot
    s.text(hx, TOP+H+57, f"{sh:.0f}% in doublings", size=15.5, color=P['sub'])
s.h = TOP+H+80
s.save("04-shapes")
