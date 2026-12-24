from kit import *
import json, math as M
B, O, GR, SUB = P['blue'], P['vermil'], P['green'], P['sub']
D = json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/data/12-null.json"))
s = SVG(540, 760, "Histogram of single-call times with the SMT sibling thread idle or active, and the apparent gain of the best of N comparisons of a build with its own copy.")
s.title("Timing a build against its own copy", "Top: times of single calls, by state of the SMT sibling thread.\nBottom: apparent gain of the best of $N$ comparisons.")
x0, x1, yb, yt = 70, 510, 290, 112; X = lambda v: x0 + (x1-x0)*(v - 50)/70
H = {k: dict(map(tuple, v)) for k, v in D["hist"].items()}; tot = 2*D["pairs"]; top = 4*max(H["shared"].values())/tot      # the bar of quiet calls is cut
for b in range(50, 120):
    y = yb
    for k, c in (("alone", B), ("mixed", P['g3']), ("shared", O)):
        h = min((yb-yt)*H[k].get(b, 0)/tot/top, y - yt)
        if h > .15: s.rect(X(b) + .4, y - h, X(b + 1) - X(b) - .8, h, fill=c); y -= h
b = max(H['alone'], key=H['alone'].get); s.rect(X(b) - 2, yt + 46, X(b + 1) - X(b) + 4, 5, fill='#fff')
s.line(x0, yb, x1, yb, color=P['outline'])
for v in (50, 60, 80, 100, 120): s.line(X(v), yb, X(v), yb + 4, color=P['outline']); s.text(X(v), yb + 22, str(v), size=15.5, color=P['faint'], anchor="middle")
s.text(x1, yb + 44, "thousand cycles", size=15.5, color=SUB, anchor="end")
s.text(X(55), yt + 28, f"sibling idle, {100*D['share']['alone']:.0f}% of calls (bar cut)", size=15.5, color=B, bold=True)
s.text(X(55), yt + 4, f"unclassified, {100*D['share']['mixed']:.1f}% in all", size=15.5, color=SUB)
s.text(X(72), yb - 60, f"sibling active, {100*D['share']['shared']:.0f}%", size=15.5, color=O, bold=True)
x0, x1, yb, yt = 70, 352, 690, 372
X = lambda n: x0 + (x1-x0)*M.log(n/2)/M.log(300/2); Y = lambda g: yb + (yt-yb)*M.log(g/.05)/M.log(30/.05)
for g in (.1, 1, 10): s.line(x0, Y(g), x1, Y(g), color=P['rule']); s.text(x0 - 8, Y(g) + 5, f"{g:g}%", size=15.5, color=P['faint'], anchor="end")
s.line(x0, yb, x1, yb, color=P['outline'])
for n in (2, 10, 100, 300): s.line(X(n), yb, X(n), yb + 4, color=P['outline']); s.text(X(n), yb + 22, str(n), size=15.5, color=P['faint'], anchor="middle")
s.text(x0 - 46, yt - 6, "apparent gain", size=15.5, color=SUB); s.rich(x1 + 24, yb + 22, "comparisons $N$", size=15.5, color=SUB)
for k, c, t, w, dy in (("apart", O, "blocks of 20 calls", 2.2, 0), ("turns", P['orange'], "20 interleaved pairs", 2.2, 0), ("quiet", P['sky'], "20 pairs, sibling idle", 2.2, -4), ("quiet200", B, "200 pairs, sibling idle", 2.2, 4)):
    pts = [(X(n), Y(100*(1 - v))) for n, v in zip(D["N"], D["best"][k]) if v and 2 <= n <= 300]
    s.poly(pts, color=c, w=w); s.circle(*pts[-1], 3.5, fill=c); s.text(pts[-1][0] + 10, pts[-1][1] + 5 + dy, t, size=15.5, color=c, bold=True)
s.h = yb + 44
s.save("12-null")
