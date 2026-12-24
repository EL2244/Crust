#!/usr/bin/env python3
"""Fixes integer constants for the chosen shapes; writes suites.json and code/core/src/suites.rs."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys, json, math
from fractions import Fraction as Fr
from sympy import primitive_root, factorint, isprime
from mpmath import iv, mp
from model import *
import sampler
from choice import CHOICE
up = lambda v, sig=4: (lambda k: -(-int(math.ceil(v))//k)*k)(10**max(0, len(str(int(v)))-sig))
def tt_upper(t):
    "rational upper bounds, denominator 2^20, on |t(w)|^2 for the d/2 classes"
    iv.dps = 40; d = len(t); out = []
    for c in range(d//2):
        re = sum(x*iv.cos(iv.pi*j*(2*c+1)/d) for j, x in enumerate(t) if x); im = sum(x*iv.sin(iv.pi*j*(2*c+1)/d) for j, x in enumerate(t) if x)
        out.append(int(mp.ceil((re*re+im*im).b*2**20)))
    return out
def lad(d): return dict(steps=[list(s) for s in d["steps"]], W=str(d["W"]), max_abs=str(d["max_abs"]), log2_s=round(d["log2_s"], 4))
def build(name, c):
    N, n, d, m, tau, G = c["sh"]; q = c["q"]; assert isprime(q); qb = q.bit_length(); lam = LEVEL
    o = model(FIELD, lam, *c["sh"], q, c["du"], c["dv"], c["J1"], c["J2"], fh=c.get("fh"), **c.get("kw", {})); ce = o["cert"]; t = tpoly(FIELD, d); t2 = ce["t2"]; TT = tt_upper(t); s1sq = Fr(max(TT), 2**20)
    e = o["e"]; gen = int(primitive_root(q)); beta = next(b for b in range(2, 99) if all(pow(b, (q-1)//r, q) != 1 for r in factorint(e)))
    g1, g2, g3 = [dict(g) for g in ce["groups"]]; mb = m*tau
    for g, (f, k) in zip((g1, g2, g3), ((0, 2*n*mb), (2*n*mb, m*mb), (2*n*mb+m*mb, tau))): g.update(first=f, count=k); g.pop("sig2", None)
    sig1sq = math.ceil(max(Fr(TT[i]*(g1["bd"][i]+g1["e"]), 2**(20+KAPPA)) for i in range(d//2)))
    rt = lambda x: math.isqrt(math.ceil(x)-1)+1
    sv = rt(max(Fr(TT[i]**2*(g2["bd"][i]+g2["e"]), 2**(40+KAPPA)) for i in range(d//2))) if g2["spectral"] else rt(s1sq**2*(N//2)*g2["f2"])
    sk = rt(s1sq*d/2*g3["f2"]); sig2 = sv+sk; L = o["L"]; Fh = o["Fh"]; D = G*mb*N; No = G*m*N; nN = G*n*N
    sM2 = math.ceil(sig1sq+(1+L*L)*s1sq+((1+d*Fh//2) if tau == 2 else 0)); FM2 = G*N*min(sig1sq, math.ceil(s1sq*g1["f2"]))+D*(1+L*L)*t2+(No*(1+Fh) if tau == 2 else 0)
    FK2 = G*N*(min(sv, rt(s1sq**2*g2["f2"]))+rt(m*s1sq*g3["f2"]))**2
    def exact_u(J, F2, s2):
        u, k = moment_u(J, F2/s2); i = np.arange(k); return up(2**((float(np.sum(np.log2((J+2*i)*(F2+2.0*i*s2)/(2*(1+2*i)))))+100)/(2*k))*1.0002), k
    u1, k1 = exact_u(c["J1"], FM2, sM2); u2, k2 = exact_u(c["J2"], FK2, sig2**2)
    f = o["f"]; et = math.sqrt(o["eta2"]); wid = [et/math.sqrt(f[0]), et*math.sqrt(sig1sq/f[1]), et*sig2/math.sqrt(f[2]), et*u1/math.sqrt(f[3]), et*u2/math.sqrt(f[4])]
    for i, k in enumerate(("beta", "r", "w", "y1", "y2")): wid[i] = c.get("force", {}).get(k, wid[i])
    kb = 52; lb = sampler.coset_ladder(Fr(wid[0]), kb); lr, lw, ly, lyw = [sampler.ladder(Fr(w)) for w in wid[1:]]
    s0 = sampler.S0SQ; v = lambda l: l["W"]*s0/S2P; va = lb["W"]*s0/4**kb/S2P; Du, Dv = q/2**c["du"], q/2**c["dv"]
    _, _, T1, T2, sd1, sd2 = thresholds(FIELD, d, nN, D, No, tau, L, Fh, Du, Dv, c["J1"], c["J2"], va, v(lr), v(lw), v(ly), v(lyw)); T1, T2 = up(T1), up(T2)
    x1, x2 = best_cert(c["J1"], lam)[0], best_cert(c["J2"], lam)[0]; B = up(rt(T1/x1), 5); W = up(rt(T2/x2), 5)
    CL = up(math.sqrt(cl_sq(FIELD, N, n, d, m, tau, L)), 4)
    nw = nN+D+c["J1"]+c["J2"]; As = optA(lam, nw, q, e); A = next(a for a in As if a[1] == c["k"]) if c.get("k") else pickA(lam, nw, q, e)
    Jg = c.get("Jg", 320); xg = best_cert(Jg, lam)[0]; B2 = q-2**max(g["fb"] for g in (g1, g2, g3)); Tg = int(xg*B2); P2 = g1["f2"]+g2["f2"]+g3["f2"]; pg = 2.4
    lg_ = sampler.ladder(Fr(math.sqrt(S2P*(Tg/Jg/(1+pg*math.sqrt(2/Jg))-P2/2))*.998)); ne = 2*n*mb+m*mb+tau; h = N//2
    bits = sum(g["fb"]+g["nb"]*h for g in (g1, g2, g3)); nsp = g1["spectral"]+g2["spectral"]
    rows_of = lambda k: -(-(ne*N+nsp*h+Jg)//k)+-(-bits//k); Bs = optB(lam, rows_of, q, [k for k in (32, 64, 128, 256) if k <= h]); Bp = next(a for a in Bs if a[1] == c["kpk"]) if c.get("kpk") else Bs[0]
    psi = lambda n_: str(pow(gen, (q-1)//(2*n_), q)); S = G*m*N//d
    return dict(name=name, id=c["id"], mode=c["mode"], lam=lam, deg=N, n=n, d=d, s=N//d, m=m, tau=tau, cts=G, slots=S, n_main=c["n_main"], reps=c["reps"], n_dummy=(S-c["n_main"]*(1+c["reps"]) if c["mode"] == 2 else 0), fold=c["fold"],
        q=str(q), qb=qb, gen=gen, e=e, beta=beta, psi={str(1 << j): psi(1 << j) for j in range(5, 17)}, du=c["du"], dv=c["dv"], weight=L,
        j1=c["J1"], j2=c["J2"], t1_sq=str(T1), t2_sq=str(T2), zb1=zbits(sd1, c["J1"]), zb2=zbits(sd2, c["J2"]), x1=[x1.numerator, x1.denominator], x2=[x2.numerator, x2.denominator], c=3,
        B=str(B), W=str(W), CL=str(CL), b_sq=str(B*B), w_sq=str(W*W), lc_sq=str(CL*CL), fh_sq=Fh,
        t_l2sq=t2, t_s1sq=[max(TT), 2**20], sigma1_sq=str(sig1sq), sigma_v=str(sv), sigma_k=str(sk), sigma2=str(sig2), sM_sq=str(sM2), FM_sq=str(FM2), sK_sq=str(sig2**2), FK_sq=str(FK2), u1=str(u1), k1=k1, u2=str(u2), k2=k2, eps_bits=100,
        lad_r=lad(lr), lad_w=lad(lw), lad_y1=lad(ly), lad_y2=lad(lyw), lad_beta=lad(lb), kappa_beta=kb,
        client=dict(log_d=14, k=A[1], rows=A[2], mu=A[3], ell=A[4], eta=A[5], grind=15, a=A[6]),
        pk=dict(log_d=16, k=Bp[1], rows=Bp[2], bit_row=-(-(ne*N+nsp*h+Jg)//Bp[1]), ell=Bp[3], eta=Bp[4], rho=Bp[5], grind=22, a=Bp[6], jg=Jg, tg2=str(Tg), zbg=zbits(math.sqrt(Tg/Jg/(1+pg*math.sqrt(2/Jg))), Jg), xg=[xg.numerator, xg.denominator], B2=str(B2), f2_total=P2, lad_g=lad(lg_), groups=[g1, g2, g3]))
def rust(J):
    L = lambda l: "Ladder { len: %d, steps: [%s] }" % (len(l["steps"]), ", ".join("(%d, %d)" % tuple(s) for s in l["steps"]+[[0, 0]]*(20-len(l["steps"]))))
    def arr(v, n, ind):
        v = list(v)+[0]*(n-len(v)); return "[\n"+"".join(ind+"    "+", ".join(map(str, v[i:i+16]))+",\n" for i in range(0, n, 16))+ind+"]"
    o = "//! Suite constants, written by params/gen.py from params/suites.json.\n\nuse crate::params::*;\n\n/// round(2^9 cos(pi u / 512)), u = 0..=256.\npub const COS_T: [i32; 257] = %s;\n\n" % arr(J["cos_t"], 257, "")
    for d in ("256", "64"): o += "const T%s: [i32; MAX_D] = %s;\n\n" % (d, arr(J["field"]["rings"][d]["t"], 256, ""))
    o += "const NO_BD: [u32; MAX_D / 2] = [0; MAX_D / 2];\n\n"
    for s in J["suites"]:
        for i, g in enumerate(s["pk"]["groups"]):
            if g["spectral"]: o += "const %s_BD%d: [u32; MAX_D / 2] = %s;\n\n" % (s["name"], i+1, arr(g["bd"], 128, ""))
        c, p = s["client"], s["pk"]; o += "pub const %s: Suite = Suite {\n" % s["name"]
        for k in "id mode deg n d s m tau cts slots n_main reps fold q qb gen e beta".split(): o += "    %s: %s,\n" % (k.replace("gen", "prim"), s[k])
        o += "    pd: [%s],\n    t: T%d,\n" % (", ".join("0x%016x" % int.from_bytes(bytes.fromhex(s["pd"])[i:i+8], "little") for i in range(0, len(s["pd"])//2, 8)), s["d"])
        for k in "du dv weight j1 j2 t1_sq t2_sq zb1 zb2 b_sq w_sq lc_sq fh_sq".split(): o += "    %s: %s,\n" % (k, s[k])
        for k in "lad_r lad_w lad_y1 lad_y2 lad_beta".split(): o += "    %s: %s,\n" % (k, L(s[k]))
        o += "    kappa_beta: %d,\n    client: ClientNizk { %s },\n    pk: PkNizk {\n" % (s["kappa_beta"], ", ".join("%s: %d" % (k, c[k]) for k in "log_d k rows mu ell eta grind".split()))
        for k in "log_d k rows ell eta rho grind jg tg2 zbg".split(): o += "        %s: %s,\n" % (k, p[k])
        o += "        lad_g: %s,\n        groups: [\n" % L(p["lad_g"])
        for i, g in enumerate(p["groups"]): o += "            Group { first: %d, count: %d, f2: %d, fb: %d, spectral: %s, nb: %d, bd: %s },\n" % (g["first"], g["count"], g["f2"], g["fb"], str(g["spectral"]).lower(), g["nb"], "%s_BD%d" % (s["name"], i+1) if g["spectral"] else "NO_BD")
        o += "        ],\n    },\n};\n\n"
    o += "pub fn suite(id: u8) -> Option<Suite> {\n    match id {\n"+"".join("        %d => Some(%s),\n" % (s["id"], s["name"]) for s in J["suites"])+"        _ => None,\n    }\n}\n"
    return o
def head(choice):
    "suites.json without sizes, digests and simulated rates"
    c = PR[FIELD]; rings = {}
    for d in ("256", "64"):
        r = c["rings"][d]; t = [int(x) for x in r["t"]]; rings[d] = dict(t=t, t_prime=r["t_prime"], y0=r["y0"], l1=r["l1"], l2sq=r["l2_squared"], tt_upper=tt_upper(t))
    J = dict(digest_words=HW, level=LEVEL, wide_words=WIDE, kappa=KAPPA, cos_t=cos_table(), s0_sq=[[214308, 100], [214310, 100]],
             field=dict(p=c["p"], l=c["l"], g=c["g"], l_factors=c["l_factors"], p_bytes=c["p_bytes"], lift_var=lift_var(tuple(rings["256"]["t"])), rings=rings), suites=[build(k, v) for k, v in choice.items()])
    used = {best_cert(j, LEVEL)[1:] for s in J["suites"] for j in (s["j1"], s["j2"], s["pk"]["jg"])}
    J["projection_certificates"] = [[[t.numerator, t.denominator], [mu.numerator, mu.denominator]] for t, mu in sorted(used)]
    return J
if __name__ == "__main__":
    J = head(CHOICE)
    import re, subprocess
    def dump():
        s = re.sub(r"\[\s+([^\[\]{}]*?)\s+\]", lambda m_: "["+re.sub(r"\s+", " ", m_.group(1))+"]", json.dumps(J, indent=1))
        open(os.path.join(HERE, "suites.json"), "w").write(s+"\n")
    dump(); run = lambda *a: subprocess.run([sys.executable, *a], cwd=HERE, capture_output=True, text=True).stdout
    sizes = json.loads(run("check.py", "--emit").splitlines()[-1]); print(run("sim.py")); acc = json.load(open(os.path.join(HERE, "accept.json"))); os.remove(os.path.join(HERE, "accept.json"))
    for s in J["suites"]: s.update(sizes[s["name"]]); s["accept"] = acc[s["name"]]
    dump(); open(os.path.join(HERE, "../code/core/src/suites.rs"), "w").write(rust(J))
