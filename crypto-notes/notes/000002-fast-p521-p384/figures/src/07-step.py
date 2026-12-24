#!/usr/bin/env python3
# Two divsteps as data-flow graphs; the programs are run against the rules, and the cycles follow from the graph.
import random
from kit import *
M = 2**64; sg = lambda x: x % M - (M if x % M >> 63 else 0)
bzhi = lambda a, i: a % M if i % 256 >= 64 else a % 2**(i % 256)
# (result, instruction, operands, function)
TEN = [("H", "sar", "B", lambda B: sg(B) >> 1), ("T", "bzhi", "AB", bzhi), ("z", "sar", "c", lambda c: sg(c) >> 63),
       ("i", "lea", "c", lambda c: c + 1), ("m", "neg", "c", lambda c: -c),
       ("X", "xor", "Tz", lambda T, z: T % M ^ z % M), ("s", "cmp", "Tz", lambda T, z: z % M < T % M),
       ("B′", "sub", "HX", lambda H, X: H - X), ("A′", "cmov", "sHA", lambda s, H, A: H if s else A), ("c′", "cmov", "smi", lambda s, m, i: m if s else i)]
PUB = lambda sign, inc: [("H", "sar", "B", lambda B: sg(B) >> 1), ("T", "bzhi", "AB", bzhi), ("s", "bzhi", "cB", lambda c, B: bzhi(c, B) >> 63),
       ("i", "lea", "c", lambda c: c + inc), ("m", "neg", "c", lambda c: -c),
       ("B′", "±", "HT", lambda H, T: H + sign * T), ("A′", "cmov", "sHA", lambda s, H, A: H if s else A), ("c′", "cmov", "smi", lambda s, m, i: m if s else i)]
def run(prog, env):
    env = dict(env)
    for o, _, a, f in prog: env[o] = f(*[env[x] for x in a])
    return env
r = random.Random(1)
for _ in range(20000):
    f, g, c, e = r.randrange(-2**50, 2**50) | 1, r.randrange(-2**50, 2**50), r.randrange(-9, 9), r.randrange(2)
    sw = g & 1 and c >= 0
    o = run(TEN, dict(A=64 * f % M, B=(128 * g + e) % M, c=c % M))
    want = (g, (g - f) // 2, -c) if sw else (f, (g + (g & 1) * f) // 2, c + 1)
    assert (sg(o["A′"]), sg(o["B′"]) >> 1, sg(o["c′"])) == (64 * want[0], 64 * want[1], want[2])
    for sign, inc in ((-1, 0), (-1, 1), (1, 1)):                                 # here the register holds 2^63 + c
        o = run(PUB(sign, inc), dict(A=64 * f % M, B=128 * g % M, c=(2**63 + c) % M))
        assert (sg(o["A′"]), sg(o["B′"]), sg(o["c′"] - 2**63)) == (64 * (g if sw else f), 64 * (g + (g & 1) * sign * f), -c if sw else c + inc)
def levels(prog):
    lv = dict(A=0, B=0, c=0)
    for o, _, a, _f in prog: lv[o] = 1 + max(lv[x] for x in a)
    return lv
assert len(TEN) == 10 and max(levels(TEN).values()) == 3 and max(levels(PUB(1, 1)).values()) == 2
O, BL, GR = P['orange'], P['blue'], P['g3']
s = SVG(540, 800, "The packed words of a divstep, and the dependency graphs of the ten-instruction half-delta step (three cycles) and of the step with a public sign (two cycles).")
s.title("Packed divstep: word format and\ndependency graphs of two rules", "Orange: dependencies on the critical path.")
# the two words at the end of a group of 26 steps, bits to scale
L, bw = 68, 7; X = lambda bit: L + (64 - bit) * bw
y = 128
for name, lo, top, a, b in (("A", 6, 35, "v", "f"), ("B", 7, 36, "r", "g")):
    s.math(L - 12, y + 18, name, size=20, anchor="end", bold=True)
    s.rect(X(64), y, (64 - top) * bw, 24, fill=P['blueWash']); s.rect(X(lo + 27), y, 27 * bw, 24, fill=P['g5'])
    s.rect(X(64), y, 64 * bw, 24, stroke=P['outline'], sw=1)
    s.math((X(64) + X(top)) / 2, y + 18, a, size=20, anchor="middle", color=BL, bold=True); s.math(X(lo + 14), y + 18, b, size=20, anchor="middle", bold=True)
    y += 30
s.rect(X(8), y - 30, bw, 24, fill=P['ink'])
s.text((X(64) + X(36)) / 2, 120, "matrix column", size=15.5, color=BL, bold=True, anchor="middle"); s.text(X(20), 120, "low bits", size=15.5, color=P['sub'], anchor="middle")
s.path(f"M{X(8)},{y - 2} v5 H{X(0)} v-5", color=P['ink'], w=1.2); s.rich(X(0), y + 22, "128 if $g$ is odd, else 0", size=15.5, bold=True, anchor="end")
W, H, RH = 78, 28, 62
XS = dict(H=107, T=199, z=303, i=391, m=477); XS.update({"B": 130, "A": 232, "c": 391, "B′": 130, "A′": 232, "c′": 391})
def panel(y0, name, prog, xs, faint=()):
    lv = levels(prog); top = max(lv.values()); late = {o: top for o in ("B′", "A′", "c′")}
    for o, _, a, _f in reversed(prog):
        for x in a: late[x] = min(late.get(x, 99), late[o] - 1)
    Y = lambda o: y0 + 44 + lv[o] * RH - (14 if lv[o] == 0 else 0)
    s.rule(y0 - 6); s.text(24, y0 + 16, name, size=15.5, color=P['faint'], bold=True, caps=True)
    tight = lambda x, o: late[o] == lv[o] and late[x] == lv[x] and lv[o] == lv[x] + 1
    E = [(x, o) for o, _, a, _f in prog for x in a]
    for hot in (False, True):
        for x, o in E:
            if tight(x, o) != hot: continue
            ins = sorted([z for z, w in E if w == o], key=lambda z: xs[z] + (40 if z == "A" and o == "A′" else 0)); dx = (ins.index(x) - (len(ins) - 1) / 2) * 18
            if x == "A" and o == "A′":
                s.path(f"M{xs[x] + 6},{Y(x) + 20} C{xs[x] + 18},{Y(x) + 34} {xs[x] + 18},{Y(x) + 34} {xs[x] + 18},{Y(x) + 52} V{Y(o) - 22} C{xs[x] + 18},{Y(o) - 10} {xs[o] + dx},{Y(o) - 10} {xs[o] + dx},{Y(o)}", color=GR, w=1.2); continue
            y1 = Y(x) + (20 if lv[x] == 0 else H)
            if lv[o] - lv[x] == 2: s.line(xs[x], y1, xs[x], y1 + RH - 8, color=GR, w=1.2); y1 += RH - 8
            if hot: s.wire(xs[x], y1, xs[o] + dx, Y(o), color="white", w=6)
            s.wire(xs[x], y1, xs[o] + dx, Y(o), color=O if hot else GR, w=2 if hot else 1.2)
    for x in "BAc": s.math(xs[x], Y(x) + 14, x, size=20, anchor="middle", bold=True)
    for o, ins, a, _f in prog:
        hot = late[o] == lv[o]
        s.rect(xs[o] - W / 2, Y(o), W, H, fill=P['orangeWash'] if hot else "white", stroke=O if hot else P['outline'], sw=1.3, dash="4 3" if o in faint else None)
        s.rich(xs[o], Y(o) + 19.5, f"$" + o + "$  " + ins, size=16, anchor="middle")
    for k in range(1, top + 1): s.text(40, y0 + 44 + k * RH + 20, str(k), size=15.5, color=P['faint'], anchor="middle")
    s.text(24, y0 + 44 + RH - 8, "cycle", size=15.5, color=P['faint'])
    return y0 + 44 + top * RH + H
y = panel(y + 48, "half-delta: 10 instructions", TEN, {**XS, "X": 176, "s": 318})
y = panel(y + 30, "public sign: 7 or 8 instructions", PUB(1, 1), {**XS, "s": 303}, faint=("i",))
s.h = int(y + 24)
s.save("07-step")
