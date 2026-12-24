#!/usr/bin/env python3
"""Chooses q, du, dv and the projection rows for the field, level and digest of choice.py, and rewrites the suites of choice.py.
usage: search.py [SUITE=RANK:K:BITS ...]   K is the largest loss allowed, and q < 2^BITS. Nothing here is trusted: check.py verifies the result.
The suites come from P192T=9:15:31 V192=7:3:48 V192T=7:3:48 B192=7:3:48 (5 minutes on 12 cores)."""
import os
os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
import json, re, subprocess, sys, tempfile
from multiprocessing import Pool
from sympy import isprime
from model import *
import gen, live, live_key, live_lift
from choice import CHOICE
def below(lq):
    "the largest prime below 2^lq of the form that zq.rs and the extension field need"
    step = 7 << 17 if lq <= 32 else 5 << 32; c = (int(2**lq)-1)//step
    while not isprime(c*step+1): c -= 1
    return c*step+1
LQ = dict(P=(30, 30.5, 31, 31.5, 32), V=(46, 46.5, 47, 47.5, 48), B=(47, 47.5, 48))
def job(j):
    nm, sh, q, J1, J2, fh = j
    if best_cert(min(J1, J2), LEVEL)[0] <= 0: return nm, []
    return nm, [(cost(o), q, o["du"], o["dv"], J1, J2) for o in search(FIELD, LEVEL, sh, q, (J1,), (J2,), margin=.985, fh=fh)]
def loss(J, s):
    "K of the claims: the loss of the key's mask over the proved rate of KeyGen"
    P = s["pk"]; x = lambda a: math.pi*a*(a-1)*P["f2_total"]/(int(P["lad_g"]["W"])*2143.08)
    c = min(2**((LEVEL-P["jg"]/2*log2(1-x(a)))/a) for a in range(2, 4000) if x(a) < 1)
    al = live.key_rate(s, int((10**6-ceil(live_lift.group2(J, s)[0]*10**6))*live_key.key_coins(J, s)["r"]))[2]
    return ceil((ceil(c*1000+1e-6)+1e-6)/max(al, 1))
def test(j):
    "the least Jg that meets K, if check.py then passes"
    nm, c, K = j
    for Jg in range(320, 641, 8):
        J = gen.head({nm: dict(c, Jg=Jg)})
        if loss(J, J["suites"][0]) <= K: break
    else: return None
    with tempfile.NamedTemporaryFile("w") as f:
        json.dump(J, f); f.flush()
        out = subprocess.run([sys.executable, "check.py", "--emit"], cwd=HERE, env=dict(os.environ, SUITES=f.name), capture_output=True, text=True).stdout
    return None if "FAIL "+nm in out else (dict(c, Jg=Jg), json.loads(out.splitlines()[-1])[nm]["sizes"])
if __name__ == "__main__":
    want = {a: tuple(map(int, b.split(":"))) for a, b in (x.split("=") for x in sys.argv[1:])}; F = gen.head({})
    fh = next(f for f in range(int(live_lift.mean(F)), 9999) if live_lift.tag(F, dict(tau=2, d=256, fh_sq=f))[0] >= 121)
    sh = {n: CHOICE[n]["sh"][:1]+(r,)+CHOICE[n]["sh"][2:] for n, (r, _, _) in want.items()}; R = {n: [] for n in want}; seen = set()
    with Pool() as p:
        def run(js):
            js = [j for j in dict.fromkeys(js) if j not in seen]; seen.update(js)
            for n, r in p.imap_unordered(job, js): R[n] += r
            for r in R.values(): r.sort()
        run((n, sh[n], below(lq), a, b, fh) for n in want for lq in LQ[n[0]] if lq <= want[n][2] for a in (range(384, 705, 32) if n[0] == "B" else range(232, 521, 16)) for b in (range(264, 425, 32) if n[0] == "B" else range(216, 297, 16)))
        for step in (16, 8, 8): run((n, sh[n], x[1], x[4]+i*step, x[5]+k*step, fh) for n in want for x in R[n][:4] for i in (-1, 0, 1) for k in (-1, 0, 1))
        s = open(os.path.join(HERE, "choice.py")).read()
        for n, (_, K, _) in want.items():
            keep = {k: v for k, v in CHOICE[n].items() if k in "id mode n_main reps fold".split()}
            cs = [(n, dict(keep, sh=sh[n], q=q, du=du, dv=dv, J1=a, J2=b, **(dict(fh=fh) if sh[n][2:5:2] == (256, 2) else {})), K) for _, q, du, dv, a, b in R[n][:96]]
            c, z = next(x for x in p.imap(test, cs) if x); print(n, c, z, flush=True)
            s = re.sub(r'(?m)^ "%s":.*$' % n, ' "%s": dict(%s),' % (n, ", ".join("%s=%r" % kv for kv in c.items())), s)
        open(os.path.join(HERE, "choice.py"), "w").write(s)
