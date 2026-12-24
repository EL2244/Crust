"""The integer functions of specs/rime-capped.md, by the letter of that file."""
from math import cos, factorial, isqrt, pi

q, G, ONE = 8380417, 523776, 2**127
I = [ONE//factorial(k) for k in range(16)]
COS = [round(2**24*cos(pi*m/256)) for m in range(512)]
def mul(a, b):
    a1, a0, b1, b0 = a >> 64, a % 2**64, b >> 64, b % 2**64; x = 2*a1*b1 + (a1*b0 >> 63) + (a0*b1 >> 63); assert 0 <= x < 2**128
    return x
def Exp(x, s, n, both=True):
    x2, ev, od = mul(x, x), I[2*n], I[2*n + 1]
    for k in range(n - 1, -1, -1): ev, od = I[2*k] + mul(ev, x2), I[2*k + 1] + mul(od, x2)
    od = mul(od, x); p, m = ev + od, ev - od
    for _ in range(s): p, m = mul(p, p) if both else 0, mul(m, m)
    return p, m
class Grid:
    def __init__(g, o, fine):
        dA = G//o["l"]; dB = dA//o["ratio"]
        g.N, g.D, g.e, g.h, g.c, g.KAP, g.sh = (16*o["l"]*o["ratio"], o["bb"]*dB, o["bb"], o["hb"], o["cb"], 2**141//(o["bb"] - o["ba"]), 55) if fine else (16*o["l"], dA, 1, o["ha"], o["ca"], o["ba"]*2**113, 27)
        g.kappa = (1, 2**41*(o["bb"] - o["ba"])) if fine else (o["ba"], 2**41)
        g.gam, g.lam = Exp(g.scale(g.D**2) >> 4, 5, 7, False)[1], Exp(g.scale(2*g.e*g.D), 0, 7)[1]; g.c0 = mul(g.c*2**63, Exp(g.scale(g.D**2) >> 6, 4, 7, False)[1])
    def scale(g, X): x = X*g.KAP >> g.sh; assert X < 2**64 and x < 2**128; return x
    def signed(g, X, r, s, n): p, m = Exp(g.scale(abs(X)) >> r, s, n); return (m, p) if X < 0 else (p, m)
    def weights(g, A, gap=True):
        """The pairs (k, W) of Round: the point k is taken at W of the 2^96 values of U. With gap false the long gap is left out, as a control."""
        N, D, e, h = g.N, g.D, g.e, g.h; k0 = min(A//D, N - 1); s = A - k0*D; t = 2*s - D
        p, m = g.signed(D*t, 5, 4, 5); w = mul(g.c0, Exp(g.scale(t*t) >> 6, 4, 4, False)[1])
        cu, cd = (min(N - 1 - k0, h), min(k0 + 1, h)) if gap else (h, h); Y = D - s + cu*D if cu < h else s + cd*D
        Tp, Tm = g.signed(e*(2*Y + e), 0, 0, 3); g1, g2 = mul(g.gam, Tm), mul(mul(g.gam, g.lam), Tp)
        def side(w, a, cx):
            out = []
            if cx == 0: w, a = mul(w, Tm), mul(a, g.lam)
            if cx == 1: a = mul(a, Tm)
            for i in range(h): out.append(w >> 31); w, a = mul(w, a), mul(a, g1 if cx == i + 2 else g2 if cx == i + 1 else g.gam)
            return out
        W = side(mul(w, m), mul(mul(g.gam, m), m), cd) + side(mul(w, p), mul(mul(g.gam, p), p), cu)
        return [(k0 - x if x < h else k0 + 1 + x - h, W[x]) for x in range(2*h)]
def accept_bound(e):
    """The number of values of U that Accept takes, among 2^96."""
    return 2**96 if e <= 0 else 0 if e >= 2**87 else max((Exp(2**35*e, 11, 7, False)[1] >> 31) - 2**24, 0)
def spec(c):
    nz = [(i, x) for i, x in enumerate(c) if x]
    return [((abs(sum(x*COS[i*(2*j + 1) % 512] for i, x in nz)) + 49)**2 + (abs(sum(x*COS[(i*(2*j + 1) + 384) % 512] for i, x in nz)) + 49)**2 >> 40) + 1 for j in range(128)]
def auto(c):
    nz, a = [(i, x) for i, x in enumerate(c) if x], [0]*256
    for i, x in nz:
        for j, y in nz: a[(i - j) % 256] += x*y*(1 if i >= j else -1)
    return a[:128]
def passes(c): return sum(x*x for x in auto(c)[1:]) <= 2048 and max(spec(c)) <= 256*490
def quot(a, b): return a//b if a >= 0 else -(-a//b)
def Factor(A, n):
    L = [[0]*n for _ in range(n)]
    for i in range(n):
        norm = 0
        for j in range(i):
            L[i][j] = quot(A[i][j] - sum(x*y for x, y in zip(L[i][:j], L[j][:j])), L[j][j]); norm += L[i][j]**2
            if abs(L[i][j]) > 2**30 or norm > 2**60: return None
        if A[i][i] - norm < 2**40: return None
        L[i][i] = isqrt(A[i][i] - norm)
    return [L[i][i] for i in range(n)]
def product(values):
    v, x = 2**62, -62
    for y in values: v *= y; s = v.bit_length() - 63; v = v >> s if s >= 0 else v << -s; x += s
    return v, x
ceil_div = lambda a, b: -(-a//b)
def slopes(o): return [ceil_div(o["chi"]*f*f*b*x, 2**39) for f, b, x in ((o["f1"], o["b1"], o["x1"]), (o["f2"], o["ba"], o["x2"]), (o["f2"], o["bb"] - o["ba"], o["x2"]))]
def admit_product(o, places, S, margin=36):
    """The pair (v, x) that Admit compares, with the scale taken out of x, or None at a refusal."""
    m, (be1, beA, beD) = o["m"], slopes(o); y1, y0 = [2**48 + o["a1"]*2**33 - be1*s for s in S], [2**48 + o["a2"]*2**33 - beA*s for s in S]
    if min(y1 + y0) <= 0: return None
    g = [ceil_div(2**24*beD*s, y) for s, y in zip(S, y0)]
    if sum(g) >= 2**31: return None
    kr, dg = [32*sum(g[t]*COS[j*(2*t + 1) % 512] for t in range(128)) for j in range(256)], []
    for row in places:
        d = Factor([[(a == b)*(2**60 - m*2**margin) - kr[abs(a - b)] for b in row] for a in row], m)
        if d is None: return None
        dg += d
    (v1, x1), (v0, x0) = product(y1), product(y0); v, x = product([v1]*5 + [v0]*6 + dg)
    return v, x + 5*x1 + 6*x0 - 48*1408 - 180*m
def admit(o, places, S):
    r = admit_product(o, places, S)
    return r is not None and (r[0] << max(r[1] + o["fe"], 0)) >= (o["fm"] << max(-r[1] - o["fe"], 0))
top = lambda M: 256//M*M
room = lambda M, n: 256*n//top(M) + 8*isqrt(n) + 64
bits = lambda M, g: (M**g - 1).bit_length()
def group(M): return min((g for g in range(1, 65) if M**g <= 2**64), key=lambda g: (bits(M, g)/g, g))
def enc_len(M, n): g = group(M); return ceil_div(n//g*bits(M, g) + bits(M, n % g), 8)
score = lambda o: [min(max(min(b, o["l"] - b) - o["d0"], 0)**3, o["cap"]) for b in range(o["l"])]
