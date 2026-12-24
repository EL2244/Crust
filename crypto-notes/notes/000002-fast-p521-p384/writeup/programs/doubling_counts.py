#!/usr/bin/env python3
"""The doublings of chapter 2, as printed there or in the linked formula files: each is run as a chain on P-384, checked
against the group law, and counted. Per doubling in a long chain:
  M, S        multiplications and squarings
  linear      additions, subtractions and small multiples (divisions by 2 and 4 included), without the sign of Z';
              a value that is used twice is computed once
  multiples   the small multiples among them
  reductions  the rank of the factors of all multiplications as linear forms in earlier products: a sum of products
              that is used as a factor is reduced once, and combinations of reduced values are free
  depth       growth of the longest chain of dependent multiplications, a lower bound on rounds at any width
  4, 2 lanes  rounds of a schedule found greedily (longest remaining chain first), an upper bound
Then the five-bit windows, and the affine step with its Weierstrass coefficients."""
from fractions import Fraction as Fr
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
a = p - 3
G = (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
     0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)
inv = lambda v: pow(v, -1, p)
def add(P, Q):
    l = ((3*P[0]**2 + a) * inv(2*P[1]) if P == Q else (Q[1] - P[1]) * inv(Q[0] - P[0])) % p
    x = (l*l - P[0] - Q[0]) % p
    return x, (l*(P[0] - x) - P[1]) % p
neg = lambda P: (P[0], -P[1] % p)
def twice(P, k):
    for _ in range(k): P = add(P, P)
    return P

class Trace:
    def __init__(s): s.products, s.linear, s.multiples = [], 0, 0      # a product: (is a square, left factor, right factor)
class V:
    """A value, with its expression as a linear form in the products (inputs count as 0)."""
    def __init__(s, t, v, f=None): s.t, s.v, s.f = t, v % p, f or {}
    def comb(s, o, c):
        s.t.linear += 1; f = dict(s.f)
        for k, x in o.f.items(): f[k] = f.get(k, 0) + c*x
        return V(s.t, s.v + c*o.v, {k: x for k, x in f.items() if x})
    def __add__(s, o): return s.comb(o, 1)
    def __sub__(s, o): return s.comb(o, -1)
    def __neg__(s): return V(s.t, -s.v, {k: -x for k, x in s.f.items()})
    def scale(s, c, cp): s.t.linear += 1; s.t.multiples += 1; return V(s.t, cp*s.v, {k: c*x for k, x in s.f.items()})
    def __rmul__(s, c): return s.scale(c, c)
    def __truediv__(s, c): return s.scale(Fr(1, c), inv(c))
    def __mul__(s, o): s.t.products.append((s is o, s.f, o.f)); return V(s.t, s.v*o.v, {len(s.t.products) - 1: 1})
sq = lambda v: v*v

def standard(X, Y, Z):
    d = sq(Z); g = sq(Y); be = X*g; al = 3*((X - d)*(X + d)); X1 = sq(al) - 8*be
    return X1, al*(4*be - X1) - 8*sq(g), sq(Y + Z) - g - d
def modified(X, N, Z, w):
    L = 3*sq(X) + w; g = sq(N); A = sq(L); v = X*g; D = A - 3*v; k = sq(g)
    return A - 2*v, 2*(L*D) + k, -(N*Z), w*k
def eight(X, N, Z, L):
    g = sq(N); v = g*X; A = sq(L); D = A - 3*v; N1 = 2*(L*D) + sq(g)
    return A - 2*v, N1, -(N*Z), sq(D) + L*N1
def seven(X, N, Z, L):
    g = sq(N); v = g*X; A = sq(L); D = A - 3*v; E = sq(D); u = L - D; N1 = A + E - (u - g)*(u + g)
    return A - 2*v, N1, -(N*Z), E + L*N1
def second(X, N, Z, U, W, F):
    g = sq(N); L = U*W - F + g; A = sq(L); v = X*g; D = A - 3*v; m = L*D; N1 = 2*m + sq(g)
    return A - 2*v, N1, -(N*Z), D + N1, D - N1 + L, m
def line(X, N, Z, r, A, B):
    r1 = A*B - r*N; g = sq(N); v = X*g; Q = sq(r1); A1 = 3*v - Q
    return Q - 2*v, 2*(A1*r1) - sq(g), N*Z, r1, A1, V(A1.t, A1.v, A1.f)
def slope2(nu, m, U, k, Y, Z):
    def step(nu, m, U, k):
        s = sq(U); c = U + nu; k2 = 2*k; Y1 = 2*((c + k2)*(k2 - c) + m + s); k1 = sq(Y1)
        nu1 = sq(Y1 + nu) - 2*s - m - k1; m1 = sq(nu1)
        return nu1, m1, 2*m1 - 8*(k1*(m + U)), k1, Y1
    r = step(nu, m, U, k); s = step(*r[:4])
    return (*s, 2*((sq(Y + r[4]) - k - r[3])*Z))
def pairs(X, N, Z, t, i):
    g = sq(N); mu = sq(t) + i - g; Z1 = (2*Z)*N; v = g*X; GG = sq(g); B = sq(mu); D = B - 12*v
    E = sq(D); N1 = sq(D + mu) + 8*GG - B - E
    return D + 4*v, N1, Z1, mu + N1, 2*E - B
def lanes4(X, N, Z, K, E):
    g = sq(N); L = E + K*N; z = N*Z; v = g*X; A = sq(L); GG = sq(g); D = A - 3*v
    return A - 2*v, 2*(L*D) + GG, -z, L, sq(D)
def five(X, N, Z, L):
    g = sq(N); A = sq(L); q = L*X; zn = Z*N; v = g*X; N1 = g*(g - 6*q) + 2*(L*A); X1 = A - 2*v; D = A - 3*v
    L1 = sq(D) + L*N1; g1 = sq(N1); v1 = g1*X1; A1 = sq(L1); gg = sq(g1); w = 3*v1; D1 = A1 - w
    return A1 - 2*v1, gg + 2*(L1*D1), zn*N1, D1*(3*A1 - w) + L1*gg
def plane(s, t, e, w, eta):
    ee = sq(e); se = s*e; F = se - sq(w); s1 = ee*se; t1 = sq(F); w1 = sq(t)*F - s1
    return s1, t1, w1 - t1, w1, eta*F
def plane2(t, d, z, tt, p):      # plane-dbl2-3m17s
    w = p - d; e = w - tt; ee = sq(e); GG = (sq(d + e) - sq(d) - ee)/2; F = GG - sq(w); t1 = sq(F)
    s1 = (sq(GG + ee) - sq(GG - ee))/4; t4 = sq(tt); w1 = (sq(F + t4) - sq(F - t4))/4 - s1; e1 = w1 - t1; ee1 = sq(e1)
    G1 = (sq(s1 + e1) - sq(s1) - ee1)/2; tn = G1 - sq(w1); f = (sq(t + F) - tt - t1)/2
    return tn, G1*ee1, z*f, sq(tn), tn*sq(t1)
def squares(X, N, Z, T, XX, L):      # dbl-all-squares-10s
    g = sq(N); A = sq(L); Z1 = sq(N + Z) - g - T; gg = sq(g); T1 = sq(Z1); v = sq(X + g) - XX - gg
    X1 = 4*A - 4*v; E = 3*v - 2*A; XX1 = sq(X1)
    return X1, 4*(sq(L + E) - A - sq(E)) - 8*gg, Z1, T1, XX1, 3*(XX1 - sq(T1))
def projective(X, Y, Z, W):      # dbl-projective-two-levels-11m3s
    XX = sq(X); YY = sq(Y); ZZ = sq(Z); XY = X*Y; YZ = Y*Z; u = Z*(3*W - 6*X); A = YY - u; X3 = 3*XX
    B = 6*(X*W) - X3 - 9*ZZ
    return 2*(XY*A - YZ*B), (YY + u)*A + (X3 - 3*ZZ)*B, 8*(YY*YZ), 8*(YY*(Y*W))
def madd(X, N, Z, x, y):      # madd-tangent-7m4s
    zz = sq(Z); h = x*zz - X; r = 2*((y*Z)*zz) - N; hh = sq(h); J = 4*(h*hh); W = 4*(X*hh); E = sq(r) - J - 3*W
    c = J*(N + E); d = E*(r - J); N1 = 2*(c + d)
    return E + W, N1, hh + zz - sq(h + Z), E - N1, E + N1 - r, -d
def dadd(X, Y, Z, x, y):      # dadd-chords-13m5s: 2R + T
    zz = sq(Z); h = x*zz - X; r = (y*Z)*zz - Y; hh = sq(h); J = h*hh; W0 = X*hh; W = Y*J; D = 3*W0 + J - sq(r)
    E = 2*W - r*D; C = sq(D); GG = C*D; K = W0*C; X1 = sq(E) + GG - 2*K
    return X1, E*(K - X1) - W*GG, (Z*h)*D

x, y = G; z = 5; X, Y, N, L = x*z**2, y*z**3, 2*y*z**3, (3*x*x + a)*z**4; h = inv(2)
jacN = lambda s: (s[0]*inv(s[2])**2 % p, s[1]*h*inv(s[2])**3 % p)
jac = lambda s: (s[0]*inv(s[2])**2 % p, s[1]*inv(s[2])**3 % p)
def fromSlope(s):     # U = 2 m - 6 X k
    nu, m, U, k, Y, Z = s; return jac(((2*m - U)*inv(6*k), Y, Z))
def slopes(P):
    P1 = add(P, P); P2 = add(P1, P1); l = lambda Q: (3*Q[0]**2 + a)*inv(2*Q[1]); s = (l(P) + l(P1)) % p
    return s, (P[0] - P1[0])*inv(s) % p, (P1[0] - P2[0])*inv(s) % p
ratio = lambda s: (s[0]*inv(s[2]) % p, s[1]*inv(s[2]) % p)
s0, t0, e0 = slopes(G)
def cut(P):      # the state planeCut of reps.txt at scale 1
    x, y = P; M = 3*x*x + a; d = (12*x*y*y - M*M)*inv(4*y*y); q = 2*y*inv(d); return (M*inv(y) - q) % p, d % p, q % p
tc, dc, qc = cut(G); cutRatio = lambda t, d, tq: (d*inv(t*t) % p, tq*inv(t*t) % p)
forms = [  # name, step, start, doublings per step, sign per step, reading of the state, the same reading of a point
    ("standard, a = -3", standard, (X, Y, z), 1, 1, jac, None),
    ("modified Jacobian", modified, (X, N, z, a*z**4), 1, 1, jacN, None),
    ("tangent, eight", eight, (X, N, z, L), 1, 1, jacN, None),
    ("tangent, eight, as scheduled", lanes4, (X, N, z, 0, L), 1, 1, jacN, None),
    ("tangent, previous line", line, (X, N, z, 0, 1, L), 1, 1, jacN, None),
    ("tangent, first seven", seven, (X, N, z, L), 1, 1, jacN, None),
    ("tangent, second seven", second, (X, N, z, 0, 0, N*N - L), 1, 1, jacN, None),
    ("tangent, 2.5M + 4.5S", slope2, (-L*h, L*L*h*h, L*L*h - 6*X*Y*Y, Y*Y, Y, z), 2, 1, fromSlope, None),
    ("tangent, two-lane form", pairs, (X, N, z, 0, 2*L + N*N), 1, -1, jacN, None),
    ("five-round double doubling", five, (X, N, z, L), 2, 1, jacN, None),
    ("slope plane", plane, (s0, t0, e0, t0 + e0, 1), 1, 1, ratio, lambda P: ratio(slopes(P))),
    ("slope plane, 3M + 17S for two", plane2, (tc, dc, 1, tc*tc, tc*qc), 2, 1, lambda s: cutRatio(s[0], s[1], s[4]),
     lambda P: cutRatio(cut(P)[0], cut(P)[1], cut(P)[0]*cut(P)[2])),
    ("ten squarings, a = -3", squares, (X, N, z, z*z, X*X, L), 1, 1, jacN, None),
    ("complete projective, a = -3", projective, (x*z, y*z, z, (y*y - x**3 - a*x)*z), 1, 1,
     lambda s: (s[0]*inv(s[2]) % p, s[1]*inv(s[2]) % p), None),
]
def rank(rows):
    piv = {}
    for r in rows:
        r = {k: Fr(c) for k, c in r.items()}
        while r:
            k = max(r)
            if k not in piv: piv[k] = r; break
            c = r[k] / piv[k][k]
            for j, u in piv[k].items():
                r[j] = r.get(j, 0) - c*u
                if not r[j]: del r[j]
    return len(piv)
def rounds(pr, lanes):
    dep = [set(l) | set(r) for _, l, r in pr]; height = [1]*len(pr)
    for i in reversed(range(len(pr))):
        for j in dep[i]: height[j] = max(height[j], height[i] + 1)
    if not lanes: return max(height)
    done, n = set(), 0
    while len(done) < len(pr):
        ready = [i for i in range(len(pr)) if i not in done and dep[i] <= done]
        done |= set(sorted(ready, key=lambda i: (-height[i], i))[:lanes]); n += 1
    return n
def measure(step, start, k):
    t = Trace(); s = [V(t, v) for v in start]
    for _ in range(k): s = step(*s)
    S = sum(q for q, _, _ in t.products)
    return [v.v for v in s], (len(t.products) - S, S, t.linear, t.multiples, rank([f for _, l, r in t.products for f in (l, r)]),
                              rounds(t.products, 0), rounds(t.products, 4), rounds(t.products, 2))
print("%-30s %5s %5s %7s %10s %11s %6s %8s %8s" % ("form", "M", "S", "linear", "multiples", "reductions", "depth", "4 lanes", "2 lanes"))
for name, step, start, per, sign, read, look in forms:
    (s1, c1), (_, c2) = measure(step, start, 13), measure(step, start, 25)
    P = twice(G, 13*per); P = P if sign > 0 else neg(P)
    assert read(s1) == (look(P) if look else P), name
    print("%-30s %5s %5s %7s %10s %11s %6s %8s %8s" % (name, *("%g" % ((v - u) / (12*per)) for u, v in zip(c1, c2))))

T = twice(add(G, add(G, G)), 7); want = add(twice(G, 5), T)
t = Trace(); s = [V(t, v) for v in (X, N, z, 0, 0, N*N - L)]
for _ in range(5): s = second(*s)
s = madd(*s[:3], V(t, T[0]), V(t, T[1]))
xs, ys = jacN([v.v for v in s])
assert (xs, ys) == want and (s[3].v*s[4].v - s[5].v + s[1].v**2 - (3*xs*xs + a)*s[2].v**4) % p == 0
print("window of five bits, second form and the addition that updates L:", len(t.products))
t = Trace(); s = [V(t, v) for v in (X, Y, z)]
for _ in range(4): s = standard(*s)
s = dadd(*s, V(t, T[0]), V(t, T[1])); assert jac([v.v for v in s]) == want
print("window of five bits, four standard doublings and a double-and-add:", len(t.products))

P = G; lam = (3*x*x + a)*inv(2*y) % p; d = (3*x - lam*lam) % p; yy = y
for _ in range(8):      # y' = lam d - y, lam' = d^2 / 2y' - lam, d' = lam^2 - 2 d - lam'^2
    Q = add(P, P); assert d == (P[0] - Q[0]) % p and yy == P[1] and lam == (3*P[0]**2 + a)*inv(2*P[1]) % p
    R = add(Q, T); u = (R[0] - P[0]) % p; v = (R[1] - P[1] - lam*u) % p      # any point, with P at the origin
    assert (v*v + 2*lam*u*v + 2*yy*v - u**3 - d*u*u) % p == 0
    y1 = (lam*d - yy) % p; l1 = (d*d*inv(2*y1) - lam) % p; d, lam, yy, P = (lam*lam - 2*d - l1*l1) % p, l1, y1, Q
print("affine step on (slope, d, y): right; with P at the origin the curve is v^2 + 2 slope u v + 2 y v = u^3 + d u^2")
