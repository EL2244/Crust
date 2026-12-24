"""Exact mirrors of the Bool checks in lean/Sylvanite/Proof/Math/Live."""
import math
from fractions import Fraction as Fr

# Live/SubGNum.lean, SubGInt.lean, SubGLaws.lean
def round_up(x): return Fr(math.ceil(x*2**64), 2**64)
def exp_low(y, n): return sum((y**j/math.factorial(j) for j in range(n)), Fr(0))
def exp_up(e):
    "at least min(1, exp e)"
    return round_up(1/exp_low(Fr(math.floor(-e*2**32), 2**32), 96)) if e <= 0 else Fr(1)
def neg_log_up(u): return round_up(sum((u**j/j for j in range(1, 49)), Fr(0))+u**49/(1-u))
def gamma_up(n, u, x):
    "at least min(1, (1-u)^-n exp(-x))"
    return exp_up(n*neg_log_up(u)-x)
def quad_exp(v, s, F, V, C, u, T): return u/(2*v*s)*(v*F+C/(1-u)-T)+(u/(2*s))**2*V/(1-u)
def lad_var(W): return W*Fr(2143100000, 6283184)

# Live/AttemptNorm.lean
def comp_err(q, D): return (q+2**D)//2**(D+1)
def _exp_low7(x, rho):
    a = Fr(3141592, 10**6)*(1-rho*rho)*x; return sum((a**j/math.factorial(j) for j in range(7)), Fr(0))
def tail_ok(k, n, s2):
    b, x, rho, g, e = k
    return 0 <= b and 0 <= x and 0 < rho <= 1 and x*s2 <= b*b and (1+Fr(1, 2**56))*2**40 <= g*rho*_exp_low7(x, rho) and g**n*10**6 <= e*2**(40*n)
def tail_knob(n, s2, e):
    "(b, x, rho, g, e): the least b, up to rounding, with Pr[|v|^2 > n b^2] <= e/10^6"
    lo, hi = 1.0, 3.0
    for _ in range(50):
        y = (lo+hi)/2
        if n/2*(y-1-math.log(y)) >= math.log(10**6/e)+1e-3: hi = y
        else: lo = y
    while True:
        x = Fr(math.ceil(hi/(2*3.141592)*10**7), 10**7); rho = Fr(round(10**6/math.sqrt(hi)), 10**6)
        g = math.ceil((1+Fr(1, 2**56))*2**40/(rho*_exp_low7(x, rho))); b = Fr(math.isqrt(math.ceil(x*s2*10**6))+1, 1000)
        if tail_ok((b, x, rho, g, e), n, s2): return b, x, rho, g, e
        hi *= 1+1e-5
def norm_bounds(J, s, k):
    N, n, d, m, tau, G, L, Fh = [int(s[x]) for x in "deg n d m tau cts weight fh_sq".split()]; q = int(s["q"]); br, bw, bb, t = k["r"][0], k["w"][0], k["b"][0], k["tau"]
    return (G*n*N*(br*br+(br+comp_err(q, s["du"]))**2)+((1+L*L)*t*t+(tau-1)*(1+Fr(d, 2)*Fh))*G*tau*m*N*(bb+Fr(1, 2))**2, G*m*N*(bw+t*comp_err(q, s["dv"]))**2)
def norm_dims(s):
    N, n, m, tau, G = [s[x] for x in "deg n m tau cts".split()]; hi = Fr(214310, 100)
    return dict(r=(G*n*N, hi*int(s["lad_r"]["W"])), w=(G*m*N, hi*int(s["lad_w"]["W"])), b=(G*tau*m*N, hi*int(s["lad_beta"]["W"])/4**s["kappa_beta"]))
def norm_check(J, s, k, X0, X1):
    dm = norm_dims(s); Ww = int(s["lad_w"]["W"]); x0, x1 = norm_bounds(J, s, k)
    return (all(tail_ok(k[v], *dm[v]) for v in dm) and 16*4**s["kappa_beta"] <= 2143*int(s["lad_beta"]["W"]) and 4 <= k["sw"] and k["sw"]**2 <= 2143*Ww
            and s["slots"]*2*10**6 <= k["e0"]*k["sw"] and Fr(*s["t_s1sq"]) <= k["tau"]**2 and 4*dm["w"][0]*k["w"][0]**2 < int(J["field"]["p"])**2 and x0 <= X0 and x1 <= X1)
def norm_knobs(J, s, ps=(5000, 5000, 5000)):
    "ps: failure budgets, in units of 10^-6, of r (charged again for the error drawn as r is), w and beta. The knob e0 bounds the chance that some gamma_j is zero. Returns knobs, X0, X1 and the total e."
    dm = norm_dims(s); k = {v: tail_knob(*dm[v], e) for v, e in zip("rwb", ps)}
    k["tau"] = Fr(math.isqrt(math.ceil(Fr(*s["t_s1sq"])*10**6))+1, 1000); k["sw"] = math.isqrt(2143*int(s["lad_w"]["W"])); k["e0"] = -(-s["slots"]*2*10**6//k["sw"])
    X0, X1 = map(math.ceil, norm_bounds(J, s, k)); assert norm_check(J, s, k, X0, X1)
    return k, X0, X1, ps[1]+k["e0"]+ps[2]+2*ps[0]
def norm_knobs_lean(k):
    "the NormKnobs term"
    q = lambda x: f"{x.numerator} / {x.denominator}"; t = lambda v: f"⟨{q(v[0])}, {q(v[1])}, {q(v[2])}, {v[3]}, {v[4]}⟩"
    return f"⟨{t(k['r'])}, {t(k['w'])}, {t(k['b'])}, {q(k['tau'])}, {k['sw']}, {k['e0']}⟩"

# Live/AttemptZ.lean, AttemptKey.lean, AttemptBlind.lean
def z_fail(W, Jr, X, T, zb, u):
    v = Fr(X, 2)+lad_var(W); return Jr*2*exp_up(-Fr(4**(zb-1))/(2*v))+gamma_up(Jr//2, u, u*T/(2*v))
def z_knob(W, Jr, X, T, zb):
    "(u, e): the z test fails with probability at most e/10^6"
    x = Fr(T)/(Jr*(Fr(X, 2)+lad_var(W))); u = Fr(max(0, round(1000*(1-1/x))), 1000)
    return u, math.ceil(z_fail(W, Jr, X, T, zb, u)*10**6)
def blind_rate(J, s):
    "knobs and f: a Blind attempt fails with probability at most f/1000 under every key"
    best = None
    for ps in [(a, b, c) for a in (1000, 2000, 4000, 8000) for b in (2000, 5000, 10000, 20000) for c in (1000, 3000)]:
        k, X0, X1, e = norm_knobs(J, s, ps)
        z0 = z_knob(int(s["lad_y1"]["W"]), s["j1"], X0, int(s["t1_sq"]), s["zb1"]); z1 = z_knob(int(s["lad_y2"]["W"]), s["j2"], X1, int(s["t2_sq"]), s["zb2"])
        tot = e+z0[1]+z1[1]+4
        if X0 <= int(s["b_sq"]) and X1 <= int(s["w_sq"]) and (best is None or tot < best[0]): best = (tot, k, X0, X1, e, z0, z1)
    return best[1:], -(-best[0]//1000)
def key_rate(s, a1):
    "the guard's knobs and alpha: an attempt succeeds with probability at least alpha/1000 if its secrets pass with a1/10^6"
    P = s["pk"]; u, e = z_knob(int(P["lad_g"]["W"]), P["jg"], int(P["f2_total"]), int(P["tg2"]), P["zbg"])
    return u, e, (a1*(10**6-e-2)//10**6-2)//1000

# Witness/ClientPlainNum.lean, ClientPlainSuites.lean
def plain_witness(J, s):
    "(a, b, Delta, E): a key with V = Delta shows the input to a server whose proof is not checked; None if q leaves no room"
    q, n, l1 = int(s["q"]), s["cts"]*s["m"]*s["deg"], J["field"]["rings"][str(s["d"])]["l1"]; vw, vb = 342*int(s["lad_w"]["W"]), Fr(3411, 10)*int(s["lad_beta"]["W"])/4**s["kappa_beta"]
    for b in range(1, 99):
        left = Fr(1, 260)-n*s["tau"]*4*exp_up(-(b-Fr(1, 2))**2/(2*vb))
        if left <= 0: continue
        a = 1000*math.ceil(math.sqrt(2*vw*math.log(4*n/left))/1000+1); E = a+l1*comp_err(q, s["dv"])
        if (2*E+1)*2*l1*b+2*E < q: return a, b, 2*E+1, E
