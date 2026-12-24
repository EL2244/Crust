from kit import *
import random
# One P-521 element in three registers of four lanes; limbs numbered by their exponent in Z[t]/(t^11 - 2).
p = 2**521 - 1; pos = [-(-521*(8*f % 11)//11) for f in range(11)]; val = lambda a: sum(z << e for z, e in zip(a, pos)) % p
a = [random.getrandbits(48) for _ in range(11)]; b = [random.getrandbits(48) for _ in range(11)]
A = lambda q: a[q] if q >= 0 else 2*a[q+11]; c = [0]*11; use = {}
for v in range(3):
    for x in range(11):
        g = 10 - 4*v - x; use[x, v] = g
        for l in range(4):
            if 10-4*v-l >= 0: c[10-4*v-l] += (b[g] if g >= 0 else 2*b[g+11])*A(x-l)
assert val(c) == val(a)*val(b) % p
B, O, K, SUB = P['blue'], P['orange'], P['ink'], P['sub']
s = SVG(540, 700, "A P-521 multiplication at 256 bits: eleven windows of four limbs of a, each multiplied by three broadcast limbs of b, one per output register.")
s.title("P-521 multiplication at 256 bits: limb\nwindows of $a$ and broadcast limbs of $b$", "Numbers are limb indices. Orange: limb doubled, since $t^{11} = 2$.\nDark: a register used unchanged.")
cw, ch = 24, 29; x0 = 24; X = lambda q: x0 + (10-q)*cw; top = 174
def cell(x, y, q, dark=False, w=cw):
    d = q < 0; s.rect(x+1, y+1, w-2, ch-3, fill=(O if d else B) if dark else ('#f7d68a' if d else P['blueWash']))
    s.text(x+w/2, y+ch/2+5, str(q % 11), size=15.5, color="#ffffff" if dark and not d else K, anchor="middle", bold=dark)
for q in range(10, -5, -1): cell(X(q), top, q, True)
for hi, n in ((10, 4), (6, 4), (2, 3), (-1, 4)): s.bracket(X(hi)+2, X(hi)+n*cw-2, top-3, up=True)
s.math(X(10)+2*cw, top-19, "A_0", size=18, anchor="middle"); s.math(X(6)+2*cw, top-19, "A_1", size=18, anchor="middle")
s.math(X(2)+1.5*cw, top-19, "A_2", size=18, anchor="middle"); s.math(X(-1)+2*cw, top-19, "2A_0", size=18, anchor="middle")
y0 = top + ch + 30; xb = 412; wb = 35
for v in range(3): s.math(xb + v*wb + wb/2, top+ch/2+7, f"C_{v}", size=18, anchor="middle")
s.rich(xb + 1.5*wb, top-19, "limb of $b$ for", size=15.5, color=SUB, anchor="middle")
for r, x in enumerate(range(10, -1, -1)):
    y = y0 + r*(ch+3)
    s.line(X(x-3)+cw+4, y+ch/2, xb-4, y+ch/2, color=P['line'], w=.8)
    for l in range(4): cell(X(x-l), y, x-l, dark=x in (10, 6))
    for v in range(3): cell(xb + v*wb, y, use[x, v], w=wb)
yb = y0 + 11*(ch+3)
s.text(24, yb-62, "2 registers,\n9 valignq,\n1 addition", size=15.5, color=SUB)
s.bracket(xb+1, xb+3*wb-1, yb+1); s.text(516, yb+26, "33 broadcast–window pairs, 66 multiply-adds", size=15.5, color=SUB, anchor="end")
s.h = yb + 44
s.save("10-windows")
