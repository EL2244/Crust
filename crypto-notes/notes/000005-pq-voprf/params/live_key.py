"""Mirror of KeyKnobs.ok (lean/Sylvanite/Proof/Math/Live/KeyCoins.lean) and the choice of its free constants."""
import math
from fractions import Fraction as Fr
from live import exp_up, gamma_up, quad_exp

def norm_fail(n, F, Y):
    "least f with normOk n F Y f"
    return -(-(3*1024**4+4*Y*1024**3+Y**4)**n*1024**(F+1)*2**20//((8*1024**4)**n*Y**(F+1)))
def best_y(n, F): return min(range(1024, 1600), key=lambda Y: n*math.log((3+4*Y/1024+(Y/1024)**4)/8)-(F+1)*math.log(Y/1024))
def best_u(f): return min((Fr(i, 1024) for i in range(1024)), key=lambda u: f(float(u)))
csqrt = lambda x: math.isqrt(math.ceil(x)-1)+1

def key_coins(J, s):
    "knobs, the parts of the failure bound, and r = the rate of groups 0 and 1 and (K2), rounded down to 1/1000; r = 0 if a side condition fails"
    N, d, n, m, tau, L = [s[k] for k in "deg d n m tau weight".split()]; g0, g1, g2 = s["pk"]["groups"]; R = J["field"]["rings"][str(d)]
    cls = lambda i: i % d if i % d < d//2 else d-1-i % d
    TT = R["tt_upper"]; tn = max(TT); t = Fr(tn, 2**20); t2 = R["l2sq"]; t4 = Fr(sum(TT[cls(k)]**2 for k in range(N)), 2**40)
    ne = 2*n*tau*m; s1 = int(s["sigma1_sq"]); CL = int(s["CL"]); K = 2**J["kappa"]
    def tail(b):
        T = Fr(b-g0["e"], K); u = Fr(max(0, math.floor(256*(1-ne*N/T))), 256); return gamma_up(ne, u, u*T/N)
    tails = {b: tail(b) for b in set(g0["bd"])}; spec = sum(tails[g0["bd"][cls(k)]] for k in range(N//2))
    Y0, Y1 = best_y(ne*N, g0["f2"]), best_y(m*m*tau*N, g1["f2"]); f0, f1 = norm_fail(ne*N, g0["f2"], Y0), norm_fail(m*m*tau*N, g1["f2"], Y1)
    a = csqrt(2*n*L**4*t4); best = None
    for i in range(1, 100):
        X = ne*N*t2*(400+i)//400; b = csqrt(s1*N*X)
        e1 = lambda u, c=float: quad_exp(1, c(t), N*ne*t2, c(ne*t4), 0, u, X)
        e2 = lambda u, c=float: quad_exp(1, c(L*L*t+s1), N*(2*n*L*L*t2+X), (a+b)**2, c(2*(g2["f2"]+t*g1["f2"])), u, CL*CL)
        ut, uk = best_u(e1), best_u(e2); v = (1-float(spec)-f0/2**20-math.exp(e1(float(ut))))*(1-m*math.exp(e2(float(uk))))
        if best is None or v > best[0]: best = (v, X, b, ut, uk, exp_up(e1(ut, Fr)), m*exp_up(e2(uk, Fr)))
    _, X, b, ut, uk, pt, k2 = best
    ok = all(x+g0["e"] < 2**g0["nb"] and x > g0["e"] for x in g0["bd"]) and all(g["f2"] < 2**g["fb"] for g in (g0, g1, g2)) and k2 <= 1 and f1 <= 2**20
    r = (1-Fr(f0, 2**20)-spec-pt)*(1-Fr(f1, 2**20))*(1-k2)
    return dict(knobs=dict(tn=tn, t2=t2, Y0=Y0, f0=f0, Y1=Y1, f1=f1, X=X, a=a, b=b, ut=ut, uk=uk),
                parts=dict(spec=float(spec), f0=f0/2**20, pt=float(pt), f1=f1/2**20, k2=float(k2)), r=Fr(max(0, math.floor(r*1000)), 1000) if ok else Fr(0))

if __name__ == "__main__":
    import json, os, sys
    J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "suites.json")))
    for s in J["suites"]: o = key_coins(J, s); print(s["name"], o["r"], {k: round(v, 4) for k, v in o["parts"].items()})
