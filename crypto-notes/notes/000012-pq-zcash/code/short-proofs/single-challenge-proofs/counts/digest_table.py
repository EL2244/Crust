# The digest table of Section G: the least digest that bounds the attacker's success by b, for c = 1, 3 and 8.
# The attacker has 2^64 steps, beside a year of honest proofs at 2^26 steps each. Every step counts as a query.
# The two levels of the prehash share a twentieth of the main term. Their strength is log2 of time over advantage squared, at c = 8.
from math import ceil, log2, sqrt

g, UNSENT, YEAR = 12, 20, 50000*365.25*86400
EPS = 153.8                             # -log2 of eps, from lane_shapes.out

def two_stage(t1, t2, w):
    """The gap for a random function, with t1 calls before the submission and t2 after it."""
    p = 2.0**-w
    beta, u = sqrt(4/3*(t1 + 2)**3*p + 2*p), 1.75*(t2 + 1)*sqrt(p)
    return beta**2 + 6*beta*u + 3*u**2

def sponge(cap):
    """Theorem M(b) for a sponge of capacity cap on 1,600 bits, with every term of its sum at the largest value."""
    def gap(t1, t2, w):
        p, pc, t = 2.0**-w, 2.0**-cap, t1 + t2
        a, u = sqrt(1.34*(t1 + 1)**3*(p + pc)), 1.74*(t2 + 1)*sqrt(p + (t + 1)*pc)
        return a**2 + 6*a*u + 3*u**2 + 49*(t + 1)**1.5*2.0**-800
    return gap

def tests(name, T, b):
    """(steps after the submission, main term, coefficient of eps)"""
    if name == "Theorem C3":
        return [(T, b*b/(T + 1), 4*(T + 1)*2.0**-g*b)]
    v, Tb = 2.0**-g, T + 1
    Q = (sqrt(min(1, 2*sqrt(v))*(T - T*T/(2*Tb))) + sqrt(v))**2
    Phi, kappa = Tb**2*(sqrt(5.02*Q/b) + 1.16)**2 + 1000, (2*T + 1)**2*v/(Tb**2*Q)
    out = []
    for i in range(ceil(8*log2(4*sqrt(Phi)/T))):
        L = 2**(i/8)*T; theta = 4*(L*L - 1)/3
        out.append((T + L, b*max(1 - Phi/(4*L*L), theta/(theta + Phi)), b*theta*kappa))
    return out

def width(name, T, b, c, bound=two_stage):
    """Least width, with the time and the advantage that each LWE instance must resist; None if eps is too large."""
    best = None
    for t2, main, coeff in tests(name, T, b):
        room = 0.95*main - coeff*2**-EPS
        if room > 0:
            w = next((w for w in range(100, 600) if bound(c*T, c*t2, w) <= room), 999)
            if not best or w < best[0]: best = (w, log2(c*(T + t2)), log2(0.05*main/8))
    return best

def largest(ok, lo=0.0, hi=40.0):
    """The largest x in [lo, hi] with ok(x), to 0.005, for ok that holds up to a point."""
    while hi - lo > 0.005:
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo

if __name__ == "__main__":
    T = 2.0**64 + YEAR*2**26
    print("log2 of proofs %.2f, honest steps %.2f, T %.2f" % (log2(YEAR), log2(YEAR*2**26), log2(T)))
    for name in ("extension", "Theorem C3"):
        for lb in (1, 10, 20, 25):
            r = [width(name, T, 2.0**-lb, c) for c in (1, 3, 8)]
            if r[0]: print("%s, success 2^-%d: width %s, bytes sent %s, time 2^%.1f, advantage 2^%.1f, strength %.0f"
                           % (name, lb, [x[0] for x in r], [ceil((x[0] - UNSENT)/8) for x in r], r[2][1], r[2][2], r[2][1] - 2*r[2][2]))
            else: print("%s, success 2^-%d: eps is too large" % (name, lb))
    cube = lambda t1, t2, w: 1251*(t1 + t2)**3/2.0**w
    print("against 1251 t^3/2^w, extension, success 2^-20: width", [width("extension", T, 2.0**-20, c, cube)[0] for c in (1, 3, 8)])
    print("sponge, extension, success 2^-20, c = 8: width by capacity", {cap: width("extension", T, 2.0**-20, 8, sponge(cap))[0] for cap in (320, 340, 360, 512)})
    print("twice the steps, extension, success 2^-20: width", [width("extension", 2*T, 2.0**-20, c)[0] for c in (1, 3, 8)])
    least = lambda T: max(i/10 for i in range(150, 300) if (width("extension", T, 2**(-i/10), 8) or (999,))[0] <= 252)
    x = width("extension", T, 2**-least(T), 8)
    print("width 252, c = 8: success at most 2^-%.1f (time 2^%.1f, advantage 2^%.1f, strength %.0f), and 2^-%.1f for an idle attacker"
          % (least(T), x[1], x[2], x[1] - 2*x[2], least(T - 2.0**64)))
    kappa_S = lambda T: 6*T*T*2.0**-160 + 6.02*T**3*2.0**-256 + 2*T*2.0**-256
    print("block proof: round error 2^-160, 256-bit digests, kappa_S 2^%.1f" % log2(kappa_S(T)))
    for steps in (26, 30, 34, 38):
        T2 = 2.0**64 + YEAR*2**steps
        lb = largest(lambda x: (width("extension", T2, 2**-x, 8) or (999,))[0] <= 252)
        print("2^%d steps a proof, width 252, c = 8: b' 2^-%.2f, kappa_S 2^%.2f, sum 2^%.2f"
              % (steps, lb, log2(kappa_S(T2)), log2(2**-lb + kappa_S(T2))))
    for name, eps in (("lanes", EPS), ("scalar folds", 133.65), ("grid", 129.35)):      # from fold_shape.out and grid_bound.out
        lb = largest(lambda x: any(0.95*main > coeff*2**-eps for _, main, coeff in tests("extension", T, 2**-x)))
        print("eps 2^-%.2f (%s): 4(T+1)^2 2^-g eps 2^%.1f, extension at any width at best 2^-%.2f"
              % (eps, name, log2(4*(T + 1)**2) - g - eps, lb))
