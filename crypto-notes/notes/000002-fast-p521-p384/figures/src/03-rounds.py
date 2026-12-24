# Four doublings and an addition in rounds of four products: four checked schedules, and Edwards curves beside them.
from kit import *
from addprog import *
def dbl(k, r, i, o, pend=False, extra=('', '', '')):
    """seven-multiplication doubling number k in rounds r..r+2, state suffix i -> o; L = U·V - F + N²; gives minus the double"""
    F = f'F{i} = k{i}·l{i}   ' if pend else ''
    return f'''round {r}   g{k} = N{i}²   p{k} = U{i}·V{i}   {F}Z{o} = N{i}·Z{i}   {extra[0]}
 L{k} = p{k} − F{i} + g{k}
round {r+1}   A{k} = L{k}²   b{k} = X{i}·g{k}   G{k} = g{k}²   {extra[1]}
 D{k} = A{k} − 3b{k}   X{o} = A{k} − 2b{k}
round {r+2}   F{o} = L{k}·D{k}   {extra[2]}
 N{o} = 2F{o} + G{k}   U{o} = D{k} + N{o}   V{o} = D{k} − N{o} + L{k}
'''
END = '''E = Q − J − 3W
round %d   c = J·(N4 + E)   d = E·(r − J)
 X' = E + W   N' = 2c + 2d   U' = E − N'   V' = E + N' − r   F' = −d
'''
# 39 multiplications: four doublings of seven, an addition of eleven
S15 = dbl(1,1,0,1)+dbl(2,4,1,2)+dbl(3,7,2,3)+dbl(4,10,3,4,extra=('','zz = Z4²','xz = x·zz   yz = y·Z4'))+'''h = xz − X4
round 13   S = yz·zz   hh = h²
 r = 2S − N4
round 14   Q = r²   j = h·hh   w = X4·hh   hz = (h + Z4)²
 J = 4j   W = 4w   Z' = hh + zz − hz
'''+END % 15
# the entry is scaled by the denominator before the last doubling, and then by that doubling's N²
def last5(r): return f'''round {r}   g4 = N3²   p4 = U3·V3   Z4 = N3·Z3
 L4 = p4 − F3 + g4
round {r+1}   A4 = L4²   b4 = X3·g4   xz = xq·g4   t = yq·Z4
 D4 = A4 − 3b4   X4 = A4 − 2b4   h = xz − X4
round {r+2}   F4 = L4·D4   G4 = g4²   hh = h²   S = t·g4
 N4 = 2F4 + G4   r = 2S − N4
round {r+3}   Q = r²   j = h·hh   w = X4·hh   hz = h·Z4
 J = 4j   W = 4w   Z' = −2hz
'''+END % (r+4)
EARLY = ('', 'q = Z3²', 'xq = x·q   yq = y·q')
S14 = dbl(1,1,0,1)+dbl(2,4,1,2)+dbl(3,7,2,3,extra=EARLY)+last5(10)
# two doublings in five rounds
TWO = '''round 1   g1 = N0²   p1 = U0·V0   Z1 = Z0·N0
 L1 = p1 − F0 + g1
round 2   A1 = L1²   b1 = X0·g1   G1 = g1²
 X1 = A1 − 2b1   D1 = A1 − 3b1
round 3   m1 = L1·D1   u1 = D1·(D1 + 2A1)   v1 = L1·G1
 N1 = 2m1 + G1   L2 = u1 + v1
round 4   A2 = L2²   g2 = N1²   t2 = L2·X1   Z2 = Z1·N1
round 5   b2 = X1·g2   u2 = L2·A2   v2 = g2·(g2 − 6t2)
 X2 = A2 − 2b2   N2 = 2u2 + v2   l2 = A2 − 3b2   k2 = L2   U2 = l2 + N2   V2 = l2 − N2 + L2
'''
S13 = TWO+dbl(3,6,2,3,pend=True,extra=EARLY)+last5(9)
# 16R + T as (8R + T) + 8R; state X, N, Z, L
S12 = '''round 1   A0 = L²   XX = X²   g0 = N²   s0 = (L + X)²
 q0 = s0 − A0 − XX
round 2   c0 = L·A0   h0 = g0·(g0 − 3q0)   Z1 = N·Z   b0 = g0·X
 N1 = −2c0 − h0   X1 = A0 − 2b0   D0 = A0 − 3b0
round 3   DD = D0²   m0 = L·N1   Z2 = N1·Z1   g1 = N1²
 L1 = DD − m0
round 4   A1 = L1²   G1 = g1²   z2 = Z2²   b1 = g1·X1
 X2 = A1 − 2b1   D1 = A1 − 3b1
round 5   u = L1·G1   v = D1·(A1 − b1)   M1 = L1·D1   p = x·z2
 L2 = u + 3v   N2 = −2M1 − G1
round 6   A2 = L2²   s2 = (N2 + Z2)²   g2 = N2²
 Z3 = s2 − g2 − z2
round 7   z3 = z2·g2   b2 = g2·X2   U = p·g2   w = y·Z3
 X3 = 4A2 − 8b2   D2 = A2 − 3b2   H = 4U − X3
round 8   HH = H²   S = 4w·z3   G2 = g2²   M2 = L2·D2
 N3 = −16M2 − 8G2   r = 2S − N3
round 9   J = 4H·HH   rr = r²   V = 4X3·HH   s3 = (Z3 + H)²
 E = 3V + J − rr   W = s3 − 4z3 − HH
round 10   EE = E²   F = r·E   K = N3·J   Z4 = W·E
 r2 = 2F − 4K   N4 = 2K
round 11   J2 = 4E·EE   t = r2·N4   rr2 = r2²   V2 = 4V·EE
 X' = rr2 + J2 − 2V2   E2 = V2 − X'
round 12   e = E2·(3X' + 3V2 − J2)   tJ = t·J2   F2 = r2·E2   K2 = N4·J2
 N' = 2F2 + 2K2   L' = −2tJ − e   Z' = −2Z4
'''
# twisted Edwards, a = -1, extended coordinates (Hisil, Wong, Carter, Dawson); the entry is (Y-X, Y+X, 2dT, 2Z)
def edbl(i): return f'''round {2*i+1}   A = X{i}²   B = Y{i}²   C = Z{i}²   K = (X{i} + Y{i})²
 H = A + B   E = H − K   G = A − B   F = 2C + G
round {2*i+2}   X{i+1} = E·F   Y{i+1} = G·H   T{i+1} = E·H   Z{i+1} = F·G
'''
ED = ''.join(edbl(i) for i in range(4))+'''round 9   A = (Y4 − X4)·ym   B = (Y4 + X4)·yp   C = T4·td   D = Z4·zd
 E = B − A   F = D − C   G = D + C   H = B + A
round 10   X' = E·F   Y' = G·H   T' = E·H   Z' = F·G
'''
progs = [Prog(t) for t in (S15, S14, S13, S12, ED)]
for p in (P384, P521):
    for _ in range(4):
        c = Curve(p); R, T = c.point(), c.point(); Z = c.rnd(); X, N = c.over(R, Z); U, V = c.rnd(), c.rnd()
        for q, s in zip(progs[:3], (16, 16, 16)):
            e = q.run(dict(X0=X, N0=N, Z0=Z, U0=U, V0=V, F0=U*V+N*N-c.L(X, Z), x=T[0], y=T[1]), p)
            assert c.back(e["X'"], e["N'"], e["Z'"]) == c.add(c.mul(s, R), T) and (e["U'"]*e["V'"]-e["F'"]+e["N'"]**2-c.L(e["X'"], e["Z'"])) % p == 0
        e = progs[3].run(dict(X=X, N=N, Z=Z, L=c.L(X, Z), x=T[0], y=T[1]), p)
        assert c.back(e["X'"], e["N'"], e["Z'"]) == c.add(c.mul(16, R), T) and e["L'"] == c.L(e["X'"], e["Z'"])
p = 2**255-19; inv = lambda v: pow(v, -1, p); d = -121665*inv(121666) % p
ea = lambda P, Q: ((P[0]*Q[1]+P[1]*Q[0])*inv(1+d*P[0]*Q[0]*P[1]*Q[1]) % p, (P[1]*Q[1]+P[0]*Q[0])*inv(1-d*P[0]*Q[0]*P[1]*Q[1]) % p)
B = (15112221349535400772501151409588531511454012693041857206046113283949847762202, 4*inv(5) % p); T = ea(B, ea(B, B)); W = B
for _ in range(4): W = ea(W, W)
e = progs[4].run(dict(X0=B[0]*7, Y0=B[1]*7, Z0=7, ym=(T[1]-T[0])*5, yp=(T[1]+T[0])*5, td=2*d*T[0]*T[1]*5, zd=10), p)
assert (e["X'"]*inv(e["Z'"]) % p, e["Y'"]*inv(e["Z'"]) % p) == ea(W, T)
grids = []
for q in progs:
    n = max(r for *_, r in q.ops); g = [[(o, k) for o, k, r in q.ops if r == i+1] for i in range(n)]
    assert all(1 <= len(x) <= 4 for x in g); grids.append(g)
assert [(len(g), sum(map(len, g))) for g in grids] == [(15, 39), (14, 41), (13, 44), (12, 47), (10, 40)]
# which multiplications belong to the addition (everything that is not one of the doublings)
ADD = [set('zz xz yz S hh Q j w hz c d'.split())]+[set('q xq yq xz t S hh Q j w hz c d'.split())]*2
ADD += [set('z2 p z3 U w HH S J rr V s3 EE F K Z4 J2 t rr2 V2 e tJ F2 K2'.split())]
s = SVG(540, 620, aria="Five grids, four cells wide, one row per round. Four doublings and an addition on a Weierstrass curve take 15 rounds with 39 multiplications, 14 with 41, 13 with 44 and 12 with 47, where one cell is empty. On an Edwards curve they take 10 full rounds with 40 multiplications.")
s.title("Four-lane schedules for four doublings\nand one addition", "Rounds and multiplications of each schedule for $16R + T$.\nEach row is a round, each cell a multiplication.")
cw, ch, y0 = 19, 24, 196; xs = [52, 146, 240, 334, 440]
for gi, (g, x0) in enumerate(zip(grids, xs)):
    for r, row in enumerate(g):
        isadd = (lambda o: o in ADD[gi]) if gi < 4 else (lambda o: r >= 8)
        row = sorted(row, key=lambda z: (isadd(z[0]), z[1] == 'M'))
        for j in range(4):
            x, y = x0+j*cw, y0+r*ch
            if j >= len(row): s.rect(x+1.5, y+1.5, cw-4, ch-4, stroke=P['g3'], sw=1); continue
            o, k = row[j]; col = P['orange'] if isadd(o) else P['g2']
            s.rect(x+1, y+1, cw-3, ch-3, fill=col)
    w = 4*cw-2; n = sum(map(len, g))
    s.text(x0+w/2, y0-14, str(n), size=22, bold=True, anchor="middle")
    s.text(x0+w/2, y0+len(g)*ch+22, f"{len(g)} rounds", size=16, anchor="middle", color=P['ink'], bold=True)
s.text(xs[0], y0-44, "Weierstrass", size=16, color=P['sub']); s.line(xs[0], y0-38, xs[3]+4*cw-2, y0-38, color=P['outline'])
s.text(xs[4], y0-44, "Edwards", size=16, color=P['sub']); s.line(xs[4], y0-38, xs[4]+4*cw-2, y0-38, color=P['outline'])
s.text(xs[3]+4*cw-2, y0-44, "multiplications", size=15.5, color=P['faint'], anchor="end")
for r in (1, 5, 10, 15): s.text(40, y0+r*ch-6, str(r), size=15.5, color=P['faint'], anchor="end")
ly = y0+13.2*ch
for k, (col, t) in enumerate(((P['g2'], "doubling"), (P['orange'], "addition"), (None, "idle lane"))):
    x, y = 352, ly+k*25+14
    s.rect(x, y, cw-3, ch-7, fill=col) if col else s.rect(x+.5, y+.5, cw-4, ch-8, stroke=P['g3'], sw=1)
    s.text(x+25, y+14, t, size=16, color=col or P['faint'], bold=bool(col))
s.save("03-rounds")
