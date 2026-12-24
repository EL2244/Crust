import json, os, math as M, collections
from kit import *
here = os.path.dirname(os.path.abspath(__file__))
C = json.load(open(os.path.join(here, '../../map/concepts.json')))
for c in C: c['layer'] = c['id'].split('.')[0]
moves = [c for c in C if c['layer'] == 'move']
cols = [('doubling', ['dbl', 'theory']), ('addition', ['add']), ('scalar mult.', ['kp', 'kg', 'exc']), ('inversion', ['inv']), ('verification', ['ver']), ('field', ['fe', 'vec']), ('machine', ['uarch', 'sched', 'meas', 'ct', 'assure', 'prob'])]
n = collections.Counter((m, k) for c in C if c['level'] <= 3 for m in c.get('moves', []) for k, (_, ls) in enumerate(cols) if c['layer'] in ls)
K, G, O, B = P['ink'], P['g2'], P['orange'], P['blue']
s = SVG(540, 800, "Eight rows, one per recurring technique, each with a small sketch; seven columns for the layers of the implementation; the area of a disc is the number of ideas in the note that use the technique in that layer.")
y0 = s.title("Recurring techniques by layer", "Disc area: number of ideas in this note that use the technique.") + 104
cx = lambda k: 314 + 31 * k; H = 72
for k, (name, _) in enumerate(cols):
    s.text(cx(k) + 5, y0 - 6, name, size=15.5, color=P['sub'], rotate=-90); s.line(cx(k), y0 + 4, cx(k), y0 + 8 * H - 6, color=P['rule'], w=1)
def curve(x, y):            # y^2 = x^3 - x + 1, the tangent at P meets -2P
    f = lambda u: u**3 - u + 1; q = lambda u, v: (x + 24 + 16 * u, y - 9 * v); r = -1.3247179
    us = [r + (1.95 - r) * (i / 60)**2 for i in range(61)]
    for sg in (1, -1): s.poly([q(u, sg * M.sqrt(max(f(u), 0))) for u in us], color=G, w=1.3)
    u = -.78; v = M.sqrt(f(u)); l = (3*u*u - 1) / (2*v); u3 = l*l - 2*u; v3 = v + l * (u3 - u); assert abs(v3*v3 - f(u3)) < 1e-9
    s.line(*q(u - .7, v - .7*l), *q(u3 + .4, v3 + .4*l), color=O, w=2); s.dot(*q(u, v), r=3, ring=1.2); s.dot(*q(u3, v3), r=3, ring=1.2)
def share(x, y):
    for i in range(4): s.circle(x + 8 + 14*i, y - 10, 4, fill=K)
    s.line(x, y + 1, x + 58, y + 1, color=K, w=1.6); s.circle(x + 29, y + 13, 5, fill=O)
def rounds(x, y):
    for j in range(2):
        for i in range(4): s.rect(x + 15*i, y - 15 + 16*j, 13, 13, fill=O if j else P['g3'])
def chain(x, y):
    s.line(x, y + 14, x + 58, y + 14, color=K, w=2.4)
    for i in range(4): s.line(x + 2, y - 18 + 6*i, x + 20, y - 18 + 6*i, color=O, w=2.4); s.path(f"M{x+20},{y-18+6*i} C{x+40-5*i},{y-18+6*i} {x+54-9*i},{y} {x+54-9*i},{y+12}", color=P['g3'], w=1)
def ring(x, y):
    s.circle(x + 29, y, 19, stroke=G, sw=1.3)
    for i in range(11): a = 2*M.pi * M.ceil(521*i/11) / 521 - M.pi/2; s.dot(x + 29 + 19*M.cos(a), y + 19*M.sin(a), color=O if i == 0 else K, r=2.6, ring=1)
def ruler(x, y):
    for i in range(1, 16):
        v = (i & -i).bit_length(); s.line(x + 3.7*i, y + 17, x + 3.7*i, y + 17 - 8.5*v, color=O if i in (4, 10) else P['g3'], w=2.2 if i in (4, 10) else 1.4)
def guess(x, y):
    s.line(x, y - 10, x + 30, y - 10, color=O, w=2.4); s.line(x + 42, y - 10, x + 58, y - 10, color=O, w=2.4)
    s.poly([(x+36, y-17), (x+43, y-10), (x+36, y-3), (x+29, y-10)], color=K, w=1.4, closed=True); s.path(f"M{x+36},{y-3} v17 h22", color=G, w=1.3, dash="3 3")
def price(x, y):
    s.line(x, y + 16, x + 58, y + 16, color=G, w=1); s.rect(x + 8, y - 16, 12, 32, fill=K); s.rect(x + 20, y + 2, 36, 14, fill=O)
glyph = dict(zip('carry-a-line share-denominator count-rounds off-the-chain ride-free prove-away guess-check price-the-call'.split(), (curve, share, rounds, chain, ring, ruler, guess, price)))
LABEL = dict(zip(glyph, ("Keep a line instead of y", "Use a common denominator", "Minimize rounds", "Move work off the critical path", "Absorb constants in the representation",
                         "Exclude exceptional cases by proof", "Compute a candidate, verify it cheaply", "Measure whole calls")))
for i, m in enumerate(moves):
    g = glyph[m['id'][5:]]
    y = y0 + H*i + H/2; g(24, y)
    w = LABEL[m['id'][5:]].split(' '); ls = ['']
    for t in w:
        if len(ls[-1]) + len(t) > 20: ls.append('')
        ls[-1] = (ls[-1] + ' ' + t).strip()
    s.text(102, y + 6 - 10.5*(len(ls) - 1), '\n'.join(ls), size=17, bold=True, lh=1.24)
    for k in range(len(cols)):
        if n[m['id'], k]: s.circle(cx(k), y, 14.5 * M.sqrt(n[m["id"], k] / max(n.values())), fill=P['g1'], stroke='white', sw=1.5)
s.h = int(y0 + 8*H + 12)
s.save("00-moves")
