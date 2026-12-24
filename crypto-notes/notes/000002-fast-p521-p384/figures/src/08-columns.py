from kit import *
import random
# Three ways to place the digits of four half-size scalars: u (on A), v (on R) and the halves g, h of the scalar of G (on G, G').
def naf(k, w):
    d = {}; p = 0
    while k:
        if k & 1:
            r = k % (1 << w); r -= (1 << w) if r >> (w-1) else 0; d[p] = r; k -= r
        k >>= 1; p += 1
    return d
def joint(u, v):                                            # digits (i, j) in -3..3, not both even
    d = {}; p = 0
    near = lambda x: (x + 4) % 8 - 4
    while u or v:
        if (u | v) & 1:
            i, j = near(u), near(v)
            odd = lambda x: next(t for t in (1, -1, 3, -3) if (x - t) % 8 == 4)
            if i == -4: i, j = 0, odd(v)
            elif j == -4: i, j = odd(u), 0
            d[p] = (i, j); u -= i; v -= j
        u >>= 1; v >>= 1; p += 1
    return d
def at_places(k, places):                                   # odd digits of k from its lowest set bit, at the given positions
    d = {}
    for p, q in zip(places, places[1:] + [None]):
        d[p] = ((k >> p) | 1) - ((((k >> q) | 1) << (q - p)) if q else 0)
    return d
def steer(k, occupied, W=8):                                # digits below 2^W, moved down onto occupied positions
    p = (k & -k).bit_length() - 1; places = [p]
    while (k >> p) | 1 >= 1 << W:
        q = p + W
        while abs(((k >> p) | 1) - (((k >> (q+1)) | 1) << (q+1-p))) < 1 << W: q += 1
        z = [t for t in occupied if p + 4 <= t <= q]
        p = q if q in occupied or not z else max(z); places.append(p)
    return at_places(k, places)
val = lambda d: sum(x << p for p, x in d.items())
def plans(u, v, g, h):
    a = [naf(u, 5), naf(v, 5), naf(g, 9), naf(h, 9)]
    assert list(map(val, a)) == [u, v, g, h]
    J = joint(u, v); sg = steer(g, J); sh = steer(h, set(J) | set(sg))
    assert val({p: d[0] for p, d in J.items()}) == u and val({p: d[1] for p, d in J.items()}) == v
    assert val(sg) == g and val(sh) == h and all(d % 2 and abs(d) < 256 for d in [*sg.values(), *sh.values()])
    five = list(range(0, 261, 5))
    c = [at_places(x | 1, five) for x in (u, v, g, h)]
    assert [val(d) for d in c] == [x | 1 for x in (u, v, g, h)]
    return a, [J, sg, sh], [c[0], c[1], {p: (c[2][p], c[3][p]) for p in five}]   # last form: one table for G and G' together
rnd = random.Random(8); N = 2000; tot = [0, 0, 0, 0, 0, 0]
for _ in range(N):
    a, b, c = plans(*[rnd.getrandbits(260) | 1 << 260 for _ in range(4)])
    for k, pl in enumerate((a, b, c)):
        pts = sum(map(len, pl)); cols = len(set().union(*pl))   # the first point starts the chain
        tot[2*k] += (pts if k == 0 else cols) - 1; tot[2*k+1] += 0 if k == 0 else pts - cols
tot = [round(t / N) for t in tot]; print(tot)
a, b, c = plans(*[rnd.getrandbits(260) | 1 << 260 for _ in range(4)])
O, B, K, SUB = P['orange'], P['blue'], P['ink'], P['sub']
s = SVG(540, 760, "Digit positions of four half-size scalars over 45 bit positions in three recodings, and the additions that remain in the doubling chain.")
s.title("Three recodings of four half-size scalars\nfor verification on P-521", "45 of 261 bit positions, highest on the left. A dot is a table entry;\nconnected entries are summed off the critical path.")
x0, x1, lo, n = 78, 512, 98, 45
X = lambda p: x1 - (p - lo) * (x1 - x0) / (n - 1)
y = 160; pitch = 21
for name, plan, labels, cols, joined, k in (("separate sliding windows", a, "A R G G′", (B, B, SUB, SUB), False, 0),
        ("joint digits, digits of $G$ and $G′$ aligned with them", b, "A,R G G′", (B, SUB, SUB), True, 1),
        ("digits at every fifth bit, one column per lane", c, "A R G,G′", (B, B, SUB), True, 2)):
    s.rich(24, y, name, size=16, bold=True); y += 26; y0 = y; yc = y0 + len(plan) * pitch + 10
    occ = sorted(p for p in set().union(*plan) if lo <= p < lo + n)
    for r, lab in enumerate(labels.split()):
        s.math(24, y0 + r*pitch + 6, lab.replace(",", ", "), size=17, color=cols[r], bold=True)
        s.line(x0 - 6, y0 + r*pitch, x1 + 4, y0 + r*pitch, color=P['rule'], w=1)
    for p in occ:
        rs = [r for r, d in enumerate(plan) if p in d]
        s.line(X(p), y0 + rs[0]*pitch, X(p), yc, color=P['line'], w=.7)
        if joined and len(rs) > 1: s.line(X(p), y0 + rs[0]*pitch, X(p), y0 + rs[-1]*pitch, color=K, w=2)
        for r in rs: s.dot(X(p), y0 + r*pitch, color=cols[r], r=3.6, ring=.8)
    s.line(x0 - 6, yc, x1 + 4, yc, color=K, w=1.4); s.text(24, yc + 5.5, "chain", size=15.5)
    for p in occ:
        m = 1 if joined else sum(p in d for d in plan)
        for j in range(m): s.rect(X(p) - 3.2, yc - 3.2 + 7.6*j, 6.4, 6.4, fill=P['vermil'], stroke="white", sw=.8)
    s.text(516, yc + 33, f"{tot[2*k]} additions in the chain" + (f", {tot[2*k+1]} outside it" if joined else ""), size=16, anchor="end", color=K)
    y = yc + 50
    if k < 2: s.rule(y); y += 30
s.h = int(y + 2)
s.save("08-columns")
