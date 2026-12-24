#!/usr/bin/env python3
"""Mean request size by the model of ../../model.py with the t of short_t.py (t64.json, t256.json), beside that of the suite. For each modulus the rank is the least
whose classical core-SVP cost (ranks.out) is not below that of the weakest suite. Nothing here is checked by check.py or implemented.
usage: unstructured.py > unstructured.out"""
import os, sys
os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../..")
from multiprocessing import get_context
from sympy import isprime
from model import *
from choice import CHOICE
PR["other"] = {"rings": {str(d): json.load(open(f"{H}/t{d}.json")) for d in (64, 256)}}
for d, r in PR["other"]["rings"].items():  # t lies in the ideal above p
    p, l, y = (int(r[k]) for k in "ply")
    assert isprime(p) and isprime(l) and (p-1) % (512*l) == 0 and isprime((p-1)//(512*l)) and pow(y, int(d), p) == p-1 and sum(x*pow(y, i, p) for i, x in enumerate(r["t"])) % p == 0
def start(cat, c): d = c["sh"][2]; return round(2*(log2(c["q"])+log2(tnum(cat, d)[2]/tnum(FIELD, d)[2])))/2
JOBS = [(cat, k, start(cat, c)+a/2) for k, c in CHOICE.items() for cat in ("other",) for a in range(-3, 4)]
def below(lq):
    step = (5 if 5*(lq-.02) >= LEVEL+1 else 7) << 17; c = (int(2**lq)-1)//step
    while not isprime(c*step+1): c -= 1
    return c*step+1
def run(job):
    cat, name, lq = job; c = CHOICE[name]; N, _, d, m, tau, G = c["sh"]; q = below(lq)
    n = next(n for n in range(4, 20) if svp[N, n, m, q] >= floor_)
    fh = c.get("fh") and ceil(c["fh"]*tnum(cat, d)[1]/tnum(FIELD, d)[1])  # the bound on the lift of a tag grows with |t|^2
    r = search(cat, LEVEL, (N, n, d, m, tau, G), q, (c["J1"]-32, c["J1"], c["J1"]+32), (c["J2"], c["J2"]+24), margin=.985, fh=fh)
    return min(((cost(o), round(o["total"]), n, lq, o["du"], o["dv"], o["J1"], o["J2"]) for o in r), default=None)
if __name__ == "__main__":
    svp = {tuple(map(int, k.split())): float(v) for k, v in (x.split(" | ") for x in open(H + "/ranks.out").read().splitlines()[1:])}
    floor_ = math.floor(min(svp[c["sh"][0], c["sh"][1], c["sh"][3], c["q"]] for c in CHOICE.values()))
    with get_context("fork").Pool(maxtasksperchild=1) as P: out = dict(zip(JOBS, P.map(run, JOBS, 1)))
    print("suite | bytes, n, log2 q, du, dv, J1, J2 | the same with an unstructured p | block size that gave t | per cent more")
    for s in json.load(open(H + "/../../suites.json"))["suites"]:
        a, b = s["sizes"]["request_mean"], min(v for j, v in out.items() if v and j[1] == s["name"])[1:]
        print(s["name"], "|", a, s["n"], "%.1f" % log2(int(s["q"])), s["du"], s["dv"], s["j1"], s["j2"], "|", *b, "|", PR["other"]["rings"][str(s["d"])]["beta"], "| %.2f" % (100*(b[0]/a-1)))
