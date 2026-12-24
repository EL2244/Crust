#!/usr/bin/env python3
"""Re-verifies every inequality from suites.json, with the costs of Module-LWE from evidence/mlwe/levels.out, and prints the derived bounds.
Soundness, decryption and privacy-budget conditions use integers, rationals or intervals; sampler totals, the Renyi loss, margins and estimates use floats.
usage: check.py [--fast | --emit]
--fast skips the projection certificates and the MLWE estimates. --emit skips them too and, in place of the table, prints
the sizes and parameter digests as JSON without comparing them with suites.json. SUITES names another file to check."""
import hashlib, json, math, os, sys
from fractions import Fraction as Fr
from math import comb, gcd, isqrt
from mpmath import iv, mp, mpf
from sympy import isprime, primerange, factorint
import live, live_key, live_lift
iv.dps = 50; mp.dps = 50
J = json.load(open(os.environ.get("SUITES") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "suites.json")))
# (t, mu) for the projection lemma at c = 3, certified by jl.py and in Lean: x <= (J ln(1/mu) - level ln 2)/t
CERT = [(Fr(*t), Fr(*mu)) for t, mu in J["projection_certificates"]]
HW, LAM = J["digest_words"], J["level"]; bad = []; EMIT = {}; FULL = "--fast" not in sys.argv and "--emit" not in sys.argv
def estimate(n, q, m):
    "primal block size and cost, then the least cost in each model, by the lattice estimator's runs in evidence/mlwe/levels.out"
    rows = [x.split(" | ") for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "evidence/mlwe/levels.out"))]
    c = {(r[1], r[2]): (float(r[3]), int(r[4])) for r in rows if r[0] == f"{n} {q} {m}"}
    if not c: sys.exit(f"evidence/mlwe/levels.out has no estimate for {n} unknowns, modulus {q} and {m} samples")
    return (*c["ADPS16:classical", "usvp"][::-1], *(min(v[0] for k, v in c.items() if k[0] == md) for md in ("ADPS16:classical", "ADPS16:quantum", "MATZOV:list_decoding-classical")))
def ck(name, ok):
    if not ok: bad.append(name); print("FAIL", name)
I = lambda x: iv.mpf(Fr(x).numerator)/iv.mpf(Fr(x).denominator)
def lg(x):
    x = Fr(x); f = lambda n: math.log2(n >> max(0, n.bit_length()-60))+max(0, n.bit_length()-60)
    return f(x.numerator)-f(x.denominator)
def lsum(*v): m = max(v); return m+math.log2(sum(2**(x-m) for x in v))
def nmul(a, b):
    n = len(a); o = [0]*n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i+j < n: o[i+j] += x*y
                else: o[i+j-n] -= x*y
    return o
words = lambda n, b: -(-n*b//64)
ceil_sqrt = lambda x: isqrt(math.ceil(x)-1)+1
def xok(Jr, x): return any((I(x) <= (Jr*iv.log(1/I(mu))-LAM*iv.log(2))/I(t)) is True for t, mu in CERT)
def siblings(D, l):
    t = Fr(0); s = 1
    while s < D: t += Fr(D//s*(comb(D-s, l)-comb(D-2*s, l)), comb(D, l)); s *= 2
    return float(t)
def sib_max(h, l):
    f = {(0, 0): 0, (0, 1): 0}
    for k in range(1, h+1):
        for n in range(0, min(l, 1 << k)+1):
            half = 1 << (k-1); f[k, n] = 0 if n == 0 else max((1+f[k-1, n]) if a == 0 else f[k-1, a]+f[k-1, n-a] for a in range(max(0, n-half), n//2+1))
    return f[h, l]
F = J["field"]; p, l, g = int(F["p"]), int(F["l"]), int(F["g"]); lf = [int(x) for x in F["l_factors"]]
ck("field", isprime(p) and l*g+1 == p and math.prod(lf) == l and all(isprime(x) for x in lf) and 5*l >= 2**(LAM+3) and g >= 2**(2*LAM) and p < 2**(64*J["wide_words"]-100) and min(lf) > 2**25 and p < 256**F["p_bytes"])
big = g
for r in primerange(2, 2**20):
    while big % r == 0: big //= r
ck("g is a small part times a prime", g//big < 2**24 and isprime(big))
for d, r in F["rings"].items():
    d = int(d); t = r["t"]; y0 = int(r["y0"])
    ck("ring", nmul(t, [int(x) for x in r["t_prime"]]) == [p]+[0]*(d-1) and sum(x*pow(y0, i, p) for i, x in enumerate(t)) % p == 0 and pow(y0, d, p) == p-1)
    ck("ring norms", r["l2sq"] == sum(x*x for x in t) and r["l1"] == sum(map(abs, t)) and y0 == pow(int(F["rings"]["256"]["y0"]), 256//d, p))
    for c in range(d//2):
        re = sum(x*iv.cos(iv.pi*j*(2*c+1)/d) for j, x in enumerate(t) if x); im = sum(x*iv.sin(iv.pi*j*(2*c+1)/d) for j, x in enumerate(t) if x)
        ck("tt_upper", ((re*re+im*im)*2**20).b <= r["tt_upper"][c])
K = J["kappa"]; ck("cos", len(J["cos_t"]) == 257 and all(abs(J["cos_t"][u]-2**(K+1)*iv.cos(iv.pi*u/512)).b <= .5 for u in range(257)))
S0L, S0H = [Fr(*x) for x in J["s0_sq"]]; s0 = iv.pi/iv.log(iv.mpf(2048)/2045); ck("s0", I(S0L).b <= s0.a and s0.b <= I(S0H).a)
def ladder(d):
    W = 1; b = 255
    for z1, z2 in d["steps"]:
        n = z1*z1*W+z2*z2; ck("ladder", z1 > 0 and z2 > 0 and gcd(z1, z2) == 1 and n <= 82*W); W = n; b = z1*b+255*z2
    ck("ladder W", W == int(d["W"]) and b == int(d["max_abs"]) and b <= 2**61 and len(d["steps"]) <= 20); return W, b, len(d["steps"])+1
def tailc(n, bits):
    "c with (c e^((1-c^2)/2))^n <= 2^-bits"
    c = 1.0
    while n*(math.log(c)+(1-c*c)/2) > -bits*math.log(2): c += .001
    return c
def decs(D, d, ell, eta, gr, a, q):
    ck("threshold", a == d or a >= d+2); return Fr(comb(D, d+2), (comb(a, d+1) if a > d else 1)*q**eta), Fr(comb(a, ell), comb(D, ell)*2**gr)
if FULL:
    import jl
    for t, mu in CERT: ck("jl", jl.certify(iv.mpf(t.numerator)/t.denominator, 3, mpf(mu.numerator)/mu.denominator*(1-mpf(10)**-20))[0])
    iv.dps = 50
def digest(s):
    "parameter digest: every constant of params.rs and the field constants, all as JSON integers"
    pick = lambda o, ks: {k: int(o[k]) for k in ks.split()}; P = s["pk"]; r = F["rings"][str(s["d"])]
    v = pick(s, "id mode deg n d s m tau cts slots n_main reps fold q qb gen e beta du dv weight j1 j2 t1_sq t2_sq zb1 zb2 b_sq w_sq lc_sq fh_sq kappa_beta")
    v.update({k: s[k]["steps"] for k in ("lad_r", "lad_w", "lad_y1", "lad_y2", "lad_beta")}, client=pick(s["client"], "log_d k rows mu ell eta grind"), p=p, l=l, g=g, t=r["t"], y0=int(r["y0"]), cos_t=J["cos_t"])
    v["pk"] = dict(pick(P, "log_d k rows ell eta rho grind jg tg2 zbg"), lad_g=P["lad_g"]["steps"], groups=[dict(pick(x, "first count f2 fb spectral nb"), bd=x["bd"]) for x in P["groups"]])
    return hashlib.shake_256(b"Sylvanite-v1-params"+json.dumps(v, sort_keys=True, separators=(",", ":")).encode()).hexdigest(8*HW)
ck("suite list", [(s["name"], s["id"], s["mode"], s["tau"]) for s in J["suites"]] == [("P192T", 2, 0, 2), ("V192", 3, 1, 1), ("V192T", 4, 1, 2), ("B192", 5, 2, 1)] and K == 8)
rows = {}
for s in J["suites"]:
    nm = s["name"]; c_ = lambda w, ok: ck(nm+": "+w, ok); o = rows[nm] = {}
    N, n, d, m, tau, G, L, e = [s[k] for k in "deg n d m tau cts weight e".split()]; q = int(s["q"]); qb = s["qb"]; R = F["rings"][str(d)]; TT = R["tt_upper"]; t2, l1 = R["l2sq"], R["l1"]; h = N//2
    D, No, nN, mb = G*tau*m*N, G*m*N, G*n*N, tau*m; Z = lambda k: int(s[k]); s1 = Fr(*s["t_s1sq"]); fq = list(factorint(q-1))
    prim = lambda x: all(pow(x, (q-1)//r, q) != 1 for r in fq)
    c_("q", isprime(q) and qb == q.bit_length() and (q-1) % 2**17 == 0 and p % q != 0 and (2**27 < q < 2**32 or (q % 2**32 == 1 and q < 2**48)))
    c_("primitive root", prim(s["gen"]) and not any(prim(x) for x in range(2, s["gen"])) and all(int(v) == pow(s["gen"], (q-1)//(2*int(k)), q) for k, v in s["psi"].items()))
    c_("K", isprime(e) and (q-1) % e == 0 and pow(s["beta"], (q-1)//e, q) != 1 and q**e >= 2**(LAM+1) and s["lam"] == LAM and e <= 8)
    c_("shape", N == s["s"]*d and s["slots"] == G*m*s["s"] and s["t_l2sq"] == t2 and s1 == Fr(max(TT), 2**20) and (tau == 2) == (s["fh_sq"] > 0))
    c_("ranges", 512 % N == 0 and s["du"] < qb and s["dv"] < qb and all((q-1) % (2 << z["log_d"]) == 0 and z["grind"] <= 24 for z in (s["client"], s["pk"])) and all(x["spectral"] or (x["nb"] == 0 and x["bd"] == []) for x in s["pk"]["groups"]))
    # certificate => K1
    P = s["pk"]; gs = P["groups"]; B2 = int(P["B2"]); c_("groups", [(x["first"], x["count"]) for x in gs] == [(0, 2*n*mb), (2*n*mb, m*mb), (2*n*mb+m*mb, tau)] and gs[0]["spectral"] and not gs[2]["spectral"])
    for x in gs:
        F2 = x["f2"]; c_("guard", B2+2**x["fb"] <= q+F2 and F2 < q)
        if x["spectral"]:
            E0 = -(-h*F2//2); c_("bd", len(x["bd"]) == d//2 and all(0 <= b < 2**32 and 2**K*h*F2+E0+2**x["nb"] <= q+b and b+E0 < q for b in x["bd"]))
            c_("table error", 8*x["e"]**2 >= (h-1)*x["M"]*F2 and 2**K*x["M"] >= max(x["bd"])+x["e"])
    F1, F2, F3 = [x["f2"] for x in gs]; sg1, sv, sk, sg2 = Z("sigma1_sq"), Z("sigma_v"), Z("sigma_k"), Z("sigma2")
    c_("sigma1", all(TT[i]*(gs[0]["bd"][i]+gs[0]["e"]) <= sg1*2**(20+K) for i in range(d//2)))
    c_("sigma_v", all(TT[i]**2*(gs[1]["bd"][i]+gs[1]["e"]) <= sv*sv*2**(40+K) for i in range(d//2)) if gs[1]["spectral"] else s1*s1*h*F2 <= sv*sv)
    c_("sigma_k", s1*(d//2)*F3 <= sk*sk and sg2 >= sv+sk)
    xg = Fr(*P["xg"]); c_("guard projection", int(P["tg2"]) <= xg*B2 and 9*B2 <= q*q and xok(P["jg"], xg) and P["jg"] % 4 == 0 and P["zbg"] < qb and P["f2_total"] == F1+F2+F3)
    # privacy of one attempt
    Fh = s["fh_sq"]; sM, FM, sK, FK = Z("sM_sq"), Z("FM_sq"), Z("sK_sq"), Z("FK_sq")
    c_("M bounds", sM >= sg1+(1+L*L)*s1+(tau-1)*(1+Fr(d, 2)*Fh) and FM >= G*N*min(sg1, s1*F1)+D*(1+L*L)*t2+(tau-1)*No*(1+Fh))
    c_("Kt bounds", sK >= sg2**2 and FK >= G*N*(min(sv, ceil_sqrt(s1*s1*F2))+ceil_sqrt(m*s1*F3))**2)
    def mom(Jr, F_, s_, u, k): return Fr(math.prod((Jr+2*i)*(F_+2*i*s_) for i in range(k)), math.prod(2*(1+2*i)*u*u for i in range(k)))
    m1, m2 = mom(s["j1"], FM, sM, Z("u1"), s["k1"]), mom(s["j2"], FK, sK, Z("u2"), s["k2"]); c_("moment bounds", max(m1, m2) <= Fr(1, 2**100))
    (Wr, br, Lr), (Ww, bw, Lw), (W1, b1, L1), (W2, b2, L2), (Wb, bb, Lb), (Wg, bg, Lg) = [ladder(x) for x in (s["lad_r"], s["lad_w"], s["lad_y1"], s["lad_y2"], s["lad_beta"], P["lad_g"])]
    kb = s["kappa_beta"]; lam = (Fr(4**kb, Wb)+Fr(sg1, Wr)+Fr(sg2**2, Ww)+Fr(Z("u1")**2, W1)+Fr(Z("u2")**2, W2))/S0L
    bud = I(lam)*iv.log(2*D*(1+iv.mpf(2)**s["eps_bits"]))/iv.pi; c_("privacy budget", bud.b <= 1 and 1 <= kb <= 60 and 2**111 <= 2143*Wb and 36*4**kb <= 2143*Wb); o["budget"] = float(bud.b)
    eps = D*2*iv.exp(-iv.pi/I(lam))*(1+iv.mpf(1)/1000); o["lg 4 Dm eps1"] = 2+math.log2(float(eps.b)); c_("4 Dm eps1", 4*eps.b <= mpf(2)**-100)
    # projections, decryption without failure
    B, W, CL, T1, T2 = Z("B"), Z("W"), Z("CL"), Z("t1_sq"), Z("t2_sq"); x1, x2 = Fr(*s["x1"]), Fr(*s["x2"])
    c_("projections", Z("b_sq") == B*B and Z("w_sq") == W*W and Z("lc_sq") == CL*CL and T1 <= x1*B*B and T2 <= x2*W*W and 3*B <= q and 3*W <= q and xok(s["j1"], x1) and xok(s["j2"], x2))
    cols = [2*nN+2*D+(tau-1)*No, No, (2*n*mb+m*mb+tau)*N]
    c_("projection shapes", all(x % 8 == 0 for x in cols+[s["j1"], s["j2"], P["jg"]]) and all(x*q < 2**65 for x in cols) and all(2**z <= q-1 for z in (s["zb1"], s["zb2"], P["zbg"])))
    c_("decryption margin", 2*L*B < q and 2*(CL*B+L*W) < L*q and (tau == 1 or 4*(1+Fh+t2)*B*B < q*q)); o["decrypt"] = 2*(CL*B+L*W)/(L*q)
    # honest ranges and the norm test
    du, dv = s["du"], s["dv"]; eu, ev = q//2**(du+1)+1, q//2**(dv+1)+1; am = (bb >> kb)+3; hl1 = ceil_sqrt(d*Fh) if Fh else 0
    c_("honest lifts", 2*(br+eu) < q and 2*(bw+l1*ev) < q and 2*L*l1*am < q and 2*am*(1+hl1) < q and bw < 2**47)
    c_("decrypt ranges", 2*l1*((bb >> kb)+2) < q and 2*(bw+l1*((q+2**dv) >> (dv+1))) < q)
    c_("integer z", nN*(2*br+eu)+D*(1+L)*l1*am+No*am*(1+hl1)+b1 < 2**62 and No*(bw+l1*ev)+b2 < 2**62 and max(T1, T2, B*B, W*W, CL*CL) < 2**120)
    gn = lambda W_, k: tailc(k, 130)*math.sqrt(W_*S0H*k/(2*math.pi)); an = gn(Fr(Wb, 4**kb), D)+.5*math.sqrt(D)
    xi = gn(Wr, nN)**2+(gn(Wr, nN)+eu*math.sqrt(nN))**2+an*an*((1+L*L)*s1+(tau-1)*(1+d/2*Fh)); wn = gn(Ww, No)+math.sqrt(s1*No)*ev
    c_("norm test fails with probability below 2^-127", xi < .99*B*B and wn < .99*W); o["norm margin"] = f"{B/math.sqrt(xi):.2f} {W/wn:.2f}"
    # client proof
    C = s["client"]; k, ell, mu, Dl = C["k"], C["ell"], C["mu"], 1 << C["log_d"]; nw = nN+D+s["j1"]+s["j2"]; Kq = q**e
    c_("client shape", C["rows"] == -(-nw//k) and C["rows"]+2*mu <= 2**mu and C["rows"]+2*(mu-1) > 2**(mu-1) and k >= 2*mu and k+ell+1 <= 1024 and ell <= 27 and mu <= 9 and nN+No*tau <= 2**15 and cols[0] <= 2**17)
    e1, e4 = decs(Dl, k+ell, ell, C["eta"], C["grind"], C["a"], q); errs = [e1, Fr(1, 2**LAM), Fr(1, Kq), Fr(2, Kq), e4]; c_("client round errors", max(errs) <= Fr(1, 2**LAM))
    o["client -lg err (degree, proj, batch, sumcheck, query)"] = " ".join(f"{-lg(x):.1f}" for x in errs); rank = lg(Fr(2*mu-2, Kq)); o["-lg ZK rank, r in {0,1}"] = f"{-rank:.1f} {-lg(Fr(2*mu, Kq)):.1f}"; o["leaf entropy client"] = int(C["rows"]*math.log2(q))
    c_("client limits of the proofs", ell <= 27 and mu <= 9 and ell*(C["log_d"]+1) <= 500 and min(q**C["eta"], q**C["rows"]) >= 2**(64*HW))
    # key proof
    kp, lp, Dp = P["k"], P["ell"], 1 << P["log_d"]; dp = kp+lp; dq = 2*dp+kp-1; ex = -(-(dq-dp)//kp); ne = 2*n*mb+m*mb+tau; nsp = sum(x["spectral"] for x in gs); nbits = sum(x["fb"]+x["nb"]*h for x in gs)
    c_("pk shape", h % kp == 0 and kp & (kp-1) == 0 and P["bit_row"] == -(-(ne*N+nsp*h+P["jg"])//kp) and P["rows"] == P["bit_row"]+-(-nbits//kp) and P["a"] >= dq and ex == 3 and 2 <= lp <= kp+1 and 2*kp <= Dp and dq < 1024 and lp <= 26 and n <= 9)
    e1, e4 = decs(Dp, dp, lp, P["eta"], P["grind"], P["a"], q); errs = [e1, Fr(1, 2**LAM), Fr(1, q**P["rho"]), e4]; c_("pk round errors", max(errs) <= Fr(1, 2**LAM))
    o["pk -lg err (degree, proj, batch, query)"] = " ".join(f"{-lg(x):.1f}" for x in errs)
    c_("key limits of the proofs", lp <= 26 and 9+17*lp <= 500 and min(q**P["eta"], q**P["rows"]) >= 2**(64*HW))
    sg = float(Wg*S0L); best = None
    for a in range(2, 5000):
        z = math.pi*a*(a-1)*P["f2_total"]/sg
        if z >= 1: break
        loss = LAM-(a-1)/a*(LAM+P["jg"]/(2*(a-1))*math.log2(1-z))
        if best is None or loss < best[0]: best = (loss, a)
    o[f"Renyi loss at 2^-{LAM} (bits, order)"] = f"{math.ceil(best[0]*100)/100:.2f} {best[1]}"; c_("guard z range", ne*N*q.bit_length() < 2**40 and bg < 2**62); c_("Renyi loss", best[0] <= 4.2)
    # verifiability
    S, nm_, f, r = s["slots"], s["n_main"], s["fold"], s["reps"]; c_("folding", 2**f < min(lf))
    if s["mode"] == 0: c_("mode", S == 1 and nm_ == 1); o["-lg cheat"] = "-"
    if s["mode"] == 1: c_("mode", nm_ == 1 and S-1 >= 39); o["-lg cheat"] = S-1
    if s["mode"] == 2:
        H = S-nm_; c_("mode", f == 1 and s["n_dummy"] == H-nm_*r and s["n_dummy"] >= r and all(comb(H, r*j) >= comb(H, r) for j in range(1, nm_+1))); o["-lg cheat"] = round(lg(Fr(comb(H, r))/Fr(2**64+H, 2**64)**H), 2); c_("batch bound", comb(H, r)*2**(64*H) >= 2**42*(2**64+H)**H)
    # samplers (calls as in SPEC.md section 9) and totals
    ovf = lambda M: math.log2(comb(M+1, 17))+17*math.log2(549/2**31); calls = [(2*G, n*N*Lr), (G, m*N*Lw), (G*tau, m*N*Lb), (1, s["j1"]*L1), (1, s["j2"]*L2)]
    c_("call size", all(M <= 2**17 for _, M in calls) and P["jg"]*Lg <= 2**17); Mt = sum(a*M for a, M in calls); Sb = float(Wb*S0L)
    samp = lsum(math.log2(Mt)-116, math.log2(D*(math.pi/(4*Sb)+4*(2.0**-64+2.0**(kb-128))/math.sqrt(Sb)+2.0**-150)), *[math.log2(a)+ovf(M) for a, M in calls])
    o["base samples"] = Mt; o["coin bytes"] = 8*(sum(a*(32+-(-M//2)) for a, M in calls)+D); o["lg sampler"] = round(samp, 1)
    att = lsum(o["lg 4 Dm eps1"], lg(m1+m2), 1+samp, 1+rank, 2-LAM); o["lg privacy attempt, session"] = f"{att:.1f} {att+1:.1f}"; c_("privacy per session", att+1 <= -93.9)
    # the success rates that lean/Sylvanite/Proof/Math/Live proves
    al = live.key_rate(s, int((10**6-math.ceil(live_lift.group2(J, s)[0]*10**6))*live_key.key_coins(J, s)["r"]))[2]; bf = live.blind_rate(J, s)[1]; tg = live_lift.tag(J, s)[0]
    c_("success rates", al >= 500 and bf <= 200 and tg >= 120); o["proved: alpha, Blind attempt fails, -lg tag fails"] = f"{al/1000} {bf/1000} {tg}"
    c_("witness of the plain mode", s["mode"] > 0 or live.plain_witness(J, s) is not None)
    # sizes
    sz = lambda fixed, lD, le: (8*(fixed+HW*siblings(1 << lD, le)), 8*(fixed+HW*sib_max(lD, le)))
    D1 = k+ell+1; pa = sz(HW+words(C["eta"]*D1, qb)+words(s["j1"], s["zb1"])+words(s["j2"], s["zb2"])+mu*words(2*e, qb)+words(e*D1, qb)+1+words(ell*(C["rows"]+e), qb), C["log_d"], ell)
    pb = sz(HW+words(P["eta"]*(dp+1), qb)+words(P["jg"], P["zbg"])+words(P["rho"]*(dq+1), qb)+1+words(lp*(P["rows"]+ex*P["rho"]), qb), P["log_d"], lp)
    ct = (nN*du+No*dv)//8; o["ct"] = ct; o["proof mean, max"] = "%.0f %d" % pa; o["request mean"] = round(ct+pa[0]); o["per output"] = round((ct+pa[0])/nm_); o["response"] = nm_*F["p_bytes"]+(8*HW if s["mode"] else 0)
    o["pk (rho, B, U, V)"] = 8*HW+(n*m+n*mb+m*mb)*N*qb//8; o["pi_pk mean, max"] = "%.0f %d" % pb
    z = dict(pk=o["pk (rho, B, U, V)"], pi_pk_mean=round(pb[0]), pi_pk_max=pb[1], ct=ct, proof_mean=round(pa[0]), proof_max=pa[1], request_mean=o["request mean"], request_max=ct+pa[1], response=o["response"])
    c_("messages below 2^20 bytes", 2+z["pk"]+pb[1]+8*HW*lp*P["log_d"] < 2**20 and ct < 2**18 and z["request_max"]+8*HW*ell*C["log_d"] < 2**20 and z["response"] < 2**20)
    if "--emit" in sys.argv: EMIT[nm] = dict(sizes=z, pd=digest(s))
    else: c_("sizes, pd", s["sizes"] == z and s["pd"] == digest(s))
    o["client rows, Keccak calls"] = "%d %d" % (C["rows"]+2*e+C["eta"], Dl*((8+8*words(C["rows"]+2*e+C["eta"], qb))//136+2)); o["pk rows"] = P["rows"]+4*P["rho"]+P["eta"]
    w2 = lambda W_: f"{lg(W_*S0L)/2:.2f}"; o["lg s_r s_w s_y1 s_y2 s_g"] = " ".join(map(w2, (Wr, Ww, W1, W2, Wg))); o["s_beta"] = round(math.sqrt(Sb)/2**kb, 2)
    o["lg sigma1 sigma2 C B W"] = " ".join(f"{x:.2f}" for x in (lg(sg1)/2, lg(sg2), lg(Fr(CL, L)), lg(B), lg(W)))
    o["q"] = "%d*2^%d+1" % ((q-1)//((q-1) & (1-q)), ((q-1) & (1-q)).bit_length()-1); o["N n d m tau G"] = f"{N} {n} {d} {m} {tau} {G}"; o["du dv L J1 J2"] = f"{du} {dv} {L} {s['j1']} {s['j2']}"
    o["client k rows mu l eta e a"] = f"{k} {C['rows']} {mu} {ell} {C['eta']} {e} {C['a']}"; o["pk k rows l eta rho a"] = f"{kp} {P['rows']} {lp} {P['eta']} {P['rho']} {P['a']}"
    if FULL:
        for w, ms in (("(S,E)", n*N), ("(P_r;P_u,P_v)", (n+m)*N)):
            r_ = estimate(n*N, q, ms)
            o["MLWE "+w+": primal beta, core-SVP | best cl, qu, MATZOV"] = "%d %.0f | %.1f %.1f %.1f" % r_; c_("MLWE above the level plus the losses of the forgery bound", r_[2] >= LAM+math.log2(m+mb)+best[0]-math.log2(al/1000))
if EMIT: print(json.dumps(EMIT)); sys.exit(bool(bad))
for s in J["suites"]: rows[s["name"]]["accept keygen, tag, blind (sim.py)"] = " ".join(str(s["accept"][k]) for k in ("keygen", "tag", "blind"))
first = ["q", "N n d m tau G", "du dv L J1 J2", "s_beta", "lg s_r s_w s_y1 s_y2 s_g", "lg sigma1 sigma2 C B W"]; keys = first+[k for k in next(iter(rows.values())) if k not in first]
print("| | "+" | ".join(rows)+" |\n|"+"---|"*(len(rows)+1))
for k in keys: print("| "+k.replace("|", ";")+" | "+" | ".join((f"{r[k]:.3f}" if isinstance(r[k], float) else str(r[k])).replace("|", ";") for r in rows.values())+" |")
if FULL:
    print("ML-KEM-768, same estimator: %d %.0f; %.1f %.1f %.1f" % estimate(768, 3329, 768))
print("ALL CHECKS PASS" if not bad else "FAILED: %s" % bad); sys.exit(bool(bad))
