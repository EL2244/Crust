#!/usr/bin/env python3
"""The lattice estimator's classical core-SVP cost, the least of the primal attack and the dual hybrid, for the moduli of unstructured.py
at each rank up to the first that is not below the weakest suite.
usage: PYTHONPATH=ESTIMATOR sage -python ranks.py > ranks.out"""
import math
from multiprocessing import Pool
from sage.all import log
from estimator import LWE, ND, RC
from unstructured import CHOICE, JOBS, below
def cost(job):
    N, n, m, q = job; D = ND.CenteredBinomial(2); p = LWE.Parameters(n=n*N, q=q, Xs=D, Xe=D, m=(n+m)*N)
    return float(min(log(c["rop"], 2) for c in (LWE.primal_usvp(p, red_cost_model=RC.ADPS16, red_shape_model="gsa"), LWE.dual_hybrid(p, red_cost_model=RC.ADPS16))))
if __name__ == "__main__":
    with Pool() as P:
        own = [(c["sh"][0], c["sh"][1], c["sh"][3], c["q"]) for c in CHOICE.values()]
        out = dict(zip(own, P.map(cost, own, 1))); floor_ = math.floor(min(out.values()))
        todo = sorted({(CHOICE[k]["sh"][0], CHOICE[k]["sh"][3], below(lq)) for _, k, lq in JOBS})
        for n in range(4, 20):
            jobs = [(N, n, m, q) for N, m, q in todo]
            out |= dict(zip(jobs, P.map(cost, jobs, 1)))
            todo = [(N, m, q) for N, m, q in todo if out[N, n, m, q] < floor_]
    print("degree, rank, m, modulus | log2 cost")
    for k in sorted(out): print("%d %d %d %d | %.3f" % (*k, out[k]))
