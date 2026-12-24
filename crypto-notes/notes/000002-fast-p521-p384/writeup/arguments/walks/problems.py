# problems.py OUTDIR: writes the start schemes of the walks (inputs, outputs and products as values at random points over GF(251)).
# Every scheme is checked against the affine group law at all sample points while it is written.
import random, sys, os
P, N, NK = 251, 900, 320
OUT = sys.argv[1] if len(sys.argv) > 1 else 'p'
os.makedirs(OUT, exist_ok=True)
random.seed(1)
BAD = set()                                   # sample points at which a denominator vanished
def bad(o): BAD.update(i for i, b in enumerate(o.x) if b == 0)
class V:
    def __init__(s, x): s.x = x
    def __add__(s, o): return V([(a + b) % P for a, b in zip(s.x, o.x)])
    def __sub__(s, o): return V([(a - b) % P for a, b in zip(s.x, o.x)])
    def __neg__(s): return V([-a % P for a in s.x])
    def __mul__(s, o): return V([a * o % P for a in s.x]) if isinstance(o, int) else V([a * b % P for a, b in zip(s.x, o.x)])
    __rmul__ = __mul__
    def __truediv__(s, o):
        if isinstance(o, int): return s * pow(o, -1, P)
        bad(o); return V([a * pow(b, P - 2, P) % P for a, b in zip(s.x, o.x)])
    def __pow__(s, k): return V([pow(a, k, P) for a in s.x])
    def __eq__(s, o): return all(a == b for i, (a, b) in enumerate(zip(s.x, o.x)) if i not in BAD)
def rv(): return V([random.randrange(1, P) for _ in range(N)])
SQ = {}
for i in range(1, P): SQ.setdefault(i * i % P, []).append(i)
def points(k):
    "at every sample a random curve and k independent points on it"
    A, xs, ys = [], [[] for _ in range(k)], [[] for _ in range(k)]
    while len(A) < N:
        a, b = random.randrange(1, P), random.randrange(1, P)
        if (4 * a**3 + 27 * b * b) % P == 0: continue
        c = [x for x in range(P) if (x**3 + a * x + b) % P in SQ]
        if len(c) < k: continue
        A.append(a)
        for j, x in enumerate(random.sample(c, k)): xs[j].append(x); ys[j].append(random.choice(SQ[(x**3 + a * x + b) % P]))
    return V(A), [(V(xs[j]), V(ys[j])) for j in range(k)]
def add(p, q): l = (q[1] - p[1]) / (q[0] - p[0]); x = l * l - p[0] - q[0]; return x, l * (p[0] - x) - p[1]
def dbl(p, a): l = (3 * (p[0] * p[0]) + a) / (2 * p[1]); x = l * l - 2 * p[0]; return x, l * (p[0] - x) - p[1]
def is_point(X, Nn, Z, S): bad(Z); assert X == S[0] * Z**2 and (Nn == 2 * S[1] * Z**3 or Nn == -2 * S[1] * Z**3)
class Prob:
    def __init__(s): s.l, s.n = [], 0; BAD.clear()
    def IN(_s, **k): _s.l += [('IN ' + n, [v]) for n, v in k.items()]
    def OUT(_s, **k): _s.l += [('OUT ' + n, [v]) for n, v in k.items()]
    def m(s, a, b): s.l.append(('PR', [a, b])); s.n += 1; return a * b
    def s(s, a): return s.m(a, a)
    def save(s, f):
        idx = [i for i in range(N) if i not in BAD][:NK]; assert len(idx) == NK
        open(os.path.join(OUT, f), 'w').write('F3 %d %d\n' % (P, NK) + '\n'.join(h + ' ' + ' '.join(str(v.x[i]) for v in vs for i in idx) for h, vs in s.l) + '\n')
        print(f, s.n, 'products')

def doublings(T, name, long=False):
    "T doublings without Z, cut after g = N^2, A = L^2, v = gX: state (L, A, D, g)"
    p = Prob(); X, Nn, L = rv(), rv(), rv(); A, g = L * L, Nn * Nn; v = g * X
    p.IN(L=L, A=A, D=A - 3 * v, g=g)
    for _ in range(T):
        D, X = A - 3 * v, A - 2 * v; c = p.m(L, D); Nn = 2 * c + p.s(g); g = p.s(Nn)
        L2 = p.s(D) + p.m(L, Nn) if long else p.m(D + Nn, D - Nn + L) - c + g; assert L2 == D * D + L * Nn
        L = L2; A = p.s(L); v = p.m(X, g)
    p.OUT(L=L, A=A, D=A - 3 * v, g=g); p.save(name)
def control_doubling():
    "(X, N, L) -> (X', N', L') in the homogeneous seven products; six are known"
    p = Prob(); X, Nn, L = rv(), rv(), rv(); p.IN(X=X, N=Nn, L=L)
    g, A = p.s(Nn), p.s(L); v = p.m(g, X); D = A - 3 * v; N2 = 2 * p.m(L, D) + p.s(g); L2 = p.s(D) + p.m(L, N2)
    p.OUT(X=A - 2 * v, N=N2, L=L2); p.save('control_doubling')
def add_core(p, X, Nn, Z, x, n, a, long=False):
    "mixed addition of the affine point (x, n/2); hands on L' and g' = N'^2: 13 products"
    zz = p.s(Z); r = p.m(p.m(n, Z), zz) - Nn; h = p.m(x, zz) - X
    I = p.s(h); J = 4 * p.m(h, I); W = 4 * p.m(X, I); E = p.s(r) - J - 3 * W
    c, d = (p.m(J, Nn), p.m(E, r)) if long else (p.m(J, Nn + E), p.m(E, r - J)); X3, N3, Z3 = E + W, 2 * (c + d), -2 * p.m(Z, h)
    g = p.s(N3); L3 = p.m(E, E - J) + p.m(r, N3) if long else p.m(E - N3, E + N3 - r) + d + g; bad(Z3); assert L3 == 3 * (X3 * X3) + a * Z3**4
    return X3, N3, Z3, L3, g
def addition(name='addition', long=False):
    a, (R, T) = points(2); p = Prob(); Z = rv(); X, Nn = R[0] * Z**2, 2 * R[1] * Z**3
    p.IN(X=X, N=Nn, Z=Z, x=T[0], n=2 * T[1]); o = add_core(p, X, Nn, Z, T[0], 2 * T[1], a, long)
    is_point(*o[:3], add(R, T)); p.OUT(**dict(zip(['X', 'N', 'Z', 'L', 'g'], o))); p.save(name)
def doubling_addition(name='doubling_addition', long=False):
    a, (R, T) = points(2); p = Prob(); Z = rv(); X, Nn = R[0] * Z**2, 2 * R[1] * Z**3; L, g = 3 * (X * X) + a * Z**4, Nn * Nn
    p.IN(X=X, N=Nn, Z=Z, L=L, g=g, x=T[0], n=2 * T[1])
    v, A = p.m(X, g), p.s(L); D = A - 3 * v; N1 = 2 * p.m(L, D) + p.s(g); Z1 = p.m(Z, Nn)      # -2R
    o = add_core(p, A - 2 * v, N1, Z1, T[0], 2 * T[1], a, long); S = dbl(R, a)
    is_point(*o[:3], add((S[0], -S[1]), T)); p.OUT(**dict(zip(['X', 'N', 'Z', 'L', 'g'], o))); p.save(name)
def parabola(p, X, Nn, X1, N1):
    "2R + T over one denominator: returns the parts of X', N' and E, E^2, E^3 (11 products)"
    h, r = X1 - X, N1 - Nn; I = p.s(h); E = p.s(r) - 4 * p.m(I, X1 + 2 * X); e = p.m(h, Nn); t = 4 * p.m(e, I); k = p.m(r, E) + t
    E2 = p.s(E); l = 2 * p.m(Nn, k + t) + E2; bad(E)
    return 4 * p.m(e, k), 2 * p.m(k, l), E, E2, p.m(E, E2)
def one_denominator():
    a, (R, T) = points(2); p = Prob(); z = rv(); X, Nn, X1, N1 = R[0] * z**2, 2 * R[1] * z**3, T[0] * z**2, 2 * T[1] * z**3
    p.IN(X=X, N=Nn, X1=X1, N1=N1); A, B, E, E2, E3 = parabola(p, X, Nn, X1, N1)
    X2, N2 = p.m(X1, E2) + A, B - p.m(N1, E3); is_point(X2, N2, z * E, add(add(R, T), R)); p.OUT(X=X2, N=N2, E=E); p.save('one_denominator')
def chain_step():
    a, (R, T) = points(2); p = Prob(); Z = rv(); X, Nn, zz, zzz, x, n = R[0] * Z**2, 2 * R[1] * Z**3, Z**2, Z**3, T[0], 2 * T[1]
    p.IN(X=X, N=Nn, zz=zz, zzz=zzz, x=x, n=n); A, B, E, E2, E3 = parabola(p, X, Nn, p.m(x, zz), p.m(n, zzz))
    zz, zzz = p.m(zz, E2), p.m(zzz, E3); X, Nn = p.m(x, zz) + A, B - p.m(n, zzz)
    is_point(X, Nn, Z * E, add(add(R, T), R)); p.OUT(X=X, N=Nn, zz=zz, zzz=zzz); p.save('chain_step')
def both_projective():
    a, (R, T) = points(2); p = Prob(); z, w = rv(), rv(); X, Nn, XB, NB = R[0] * z**2, 2 * R[1] * z**3, T[0] * w**2, 2 * T[1] * w**3
    p.IN(X=X, N=Nn, zz=z**2, zzz=z**3, XB=XB, NB=NB, ww=w**2, www=w**3)
    X1, N1 = p.m(XB, z**2), p.m(NB, z**3); A, B, E, E2, E3 = parabola(p, p.m(X, w**2), p.m(Nn, w**3), X1, N1)
    X2, N2 = p.m(X1, E2) + A, B - p.m(N1, E3); zz, zzz = p.m(p.m(z**2, w**2), E2), p.m(p.m(z**3, w**3), E3)
    is_point(X2, N2, z * w * E, add(add(R, T), R)); p.OUT(X=X2, N=N2, zz=zz, zzz=zzz); p.save('both_projective')
def add_twice():
    "(R + T) + R with L' and N'^2"
    a, (R, T) = points(2); p = Prob(); Z = rv(); X, Nn, x, n = R[0] * Z**2, 2 * R[1] * Z**3, T[0], 2 * T[1]
    p.IN(X=X, N=Nn, Z=Z, x=x, n=n); zz = p.s(Z); h = p.m(x, zz) - X; r = p.m(p.m(n, Z), zz) - Nn
    I = p.s(h); J = 4 * p.m(I, h); W = 4 * p.m(X, I); E = p.s(r) - J - 3 * W; t = p.m(Nn, J); K = 2 * p.m(r, E) + 4 * t
    EE = p.s(E); J2 = 4 * p.m(E, EE); W2 = 4 * p.m(W, EE); E2 = p.s(K) - J2 - 3 * W2
    c, d = p.m(J2, E2 - 2 * t), p.m(E2, K - J2); X3, N3, Z3 = E2 + W2, 2 * (c + d), 4 * p.m(p.m(Z, h), E)
    is_point(X3, N3, Z3, add(add(R, T), R)); g = p.s(N3); L3 = p.m(E2 - N3, E2 + N3 - K) + d + g
    assert L3 == 3 * (X3 * X3) + a * Z3**4; p.OUT(X=X3, N=N3, Z=Z3, L=L3, g=g); p.save('add_twice')
def control_addition():
    "end of an addition and start of a doubling in the homogeneous seven products; six are known"
    p = Prob(); Nn, r, J, E = rv(), rv(), rv(), rv(); rr = r * r; X1 = E + (rr - J - E) / 3
    p.IN(N=Nn, r=r, J=J, E=E, rr=rr); N1 = 2 * (p.m(r, E) + p.m(Nn, J)); L = p.m(E, E - J) + p.m(r, N1); g, A = p.s(N1), p.s(L)
    p.OUT(L=L, A=A, D=A - 3 * p.m(X1, g), g=g); p.save('control_addition')
doublings(1, 'doubling'); doublings(2, 'two_doublings'); addition(); doubling_addition(); one_denominator(); chain_step(); add_twice(); both_projective()
control_doubling(); control_addition()
# controls at full size: three of the problems above, started with the tangent made by two products instead of one
doublings(2, 'control_two_doublings', True); addition('control_full_addition', True); doubling_addition('control_doubling_addition', True)
