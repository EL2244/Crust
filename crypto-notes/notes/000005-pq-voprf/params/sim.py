#!/usr/bin/env python3
"""Acceptance rates from suites.json: KeyGen (integer certificate, K2, guard), tag lift, Blind. Fresh randomness, not the optimiser's.
Gaussians are rounded floats and projections use true Bin_1 rows only through their exact variance per row. usage: sim.py [trials]"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys, json, random
from multiprocessing import Pool
from common import *
import model
J = json.load(open(os.path.join(HERE, "suites.json"))); p = int(J["field"]["p"]); S0 = math.pi/math.log(2048/2045)
def run(s):
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 1500; rng = np.random.default_rng(2026); N, n, d, m, tau, G, L = [s[k] for k in "deg n d m tau cts weight".split()]; q = int(s["q"]); P = s["pk"]
    G1, G2, K, a, b = model.keystats(FIELD, N, n, d, m, tau, R, 777); g = P["groups"]
    k1 = [model.passes(g[0], G1, N, d), model.passes(g[1], G2, N, d), K <= g[2]["f2"]]; k2 = (L*L*a+b).max(1) <= int(s["lc_sq"])
    sd = lambda l: math.sqrt(int(l["W"])*S0/(2*math.pi)); proj = lambda n2, l, Jr: rng.normal(0, 1, (len(n2), Jr))*np.sqrt(n2/2+sd(l)**2)[:, None]
    ok = lambda z, T, zb: ((z*z).sum(1) <= int(T)) & (abs(z).max(1) < 2**(zb-1))
    zg = ok(proj(G1[:, 0]+G2[:, 0]+K, P["lad_g"], P["jg"]), P["tg2"], P["zbg"]); allk = k1[0] & k1[1] & k1[2] & k2
    r = J["field"]["rings"][str(d)]; t = np.array(r["t"], float); tp = [int(x) for x in r["t_prime"]]; tw = np.exp(1j*np.pi*np.arange(d)/d); mul = lambda x, y: np.real(np.fft.ifft(np.fft.fft(x*tw, axis=-1)*np.fft.fft(y*tw, axis=-1), axis=-1)/tw)
    random.seed(1); lift = lambda h: np.rint(mul(t, np.array([((h*x % p)+p//2) % p/p-.5 for x in tp]))); hs = [lift(random.randrange(p)) for _ in range(400)]; n2 = np.array([(h*h).sum() for h in hs])
    tag = float((n2 <= s["fh_sq"]).mean()) if tau == 2 else None; good = [h for h in hs if tau == 1 or (h*h).sum() <= s["fh_sq"]]; worst = max(good, key=lambda h: (h*h).sum())
    sb = sd(s["lad_beta"])/2**s["kappa_beta"]; U = lambda D, sh: (rng.random(sh)-.5)*q/2**D; x = []; w = []; T = 4*R if G == 1 else R
    for _ in range(T):
        A = rng.normal(0, sb, (tau, G*m*N//d, d))+rng.random((tau, G*m*N//d, d))-.5; v = (rng.normal(0, sd(s["lad_r"]), G*n*N)**2).sum()+((rng.normal(0, sd(s["lad_r"]), G*n*N)+U(s["du"], G*n*N))**2).sum()+(1+L*L)*(mul(t, A)**2).sum()
        if tau == 2: v += ((A[1]-mul(worst, A[0]))**2).sum()
        x.append(v); w.append(((rng.normal(0, sd(s["lad_w"]), (G*m*N//d, d))+mul(t, U(s["dv"], (G*m*N//d, d))))**2).sum())
    z1 = ok(proj(np.array(x), s["lad_y1"], s["j1"]), s["t1_sq"], s["zb1"]); z2 = ok(proj(np.array(w), s["lad_y2"], s["j2"]), s["t2_sq"], s["zb2"])
    f = lambda v: round(float(np.mean(v)), 3)
    return s["name"], dict(k1=[f(v) for v in k1], k2=f(k2), guard=f(zg), keygen=f(allk & zg), tag=tag, z1=f(z1), z2=f(z2), blind=f(z1 & z2), lift_mean=round(float(n2.mean())), lift_model=round(float(K.mean()/tau)))
if __name__ == "__main__":
    with Pool(5) as pl: out = dict(pl.map(run, J["suites"]))
    for k, v in out.items(): print(k, v)
    json.dump(out, open(os.path.join(HERE, "accept.json"), "w"), indent=1)
