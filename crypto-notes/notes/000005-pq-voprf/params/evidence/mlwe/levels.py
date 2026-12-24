#!/usr/bin/env python3
"""The lattice estimator on the instances that ../../check.py tabulates: each suite with n and with n + m ring samples, and ML-KEM-768.
The two core-SVP models take the lattice attacks of its rough setting, the gate model those of its default setting that reduce a lattice.
usage: PYTHONPATH=ESTIMATOR sage -python levels.py > levels.out"""
from multiprocessing import Pool
from sage.all import log, oo
from estimator import LWE, ND
from run_estimator import ATTACKS, GATES, J, model
ROUGH = ("usvp", "dual_hybrid")
ROWS = [(m, a) for m in ("ADPS16:classical", "ADPS16:quantum") for a in ROUGH] + [(GATES, a) for a in ROUGH + ("bdd", "dual", "bdd_hybrid", "mitm_hybrid")]
def run(job):
    n, q, m, cost, attack = job; D = ND.CenteredBinomial(2)
    c = ATTACKS[attack](LWE.Parameters(n=n, q=q, Xs=D, Xe=D, m=m), model(cost), "gsa")
    return "%d %d %d | %s | %s | %s" % (n, q, m, cost, attack, "inf | 0" if c["rop"] == oo else "%.3f | %d" % (log(c["rop"], 2), c["beta"]))
if __name__ == "__main__":
    sets = sorted({(s["deg"]*s["n"], int(s["q"]), s["deg"]*k) for s in J["suites"] for k in (s["n"], s["n"] + s["m"])} | {(768, 3329, 768)})
    print("unknowns, modulus, samples | model | attack | log2 cost | block size")
    with Pool() as P: print("\n".join(P.map(run, [(*s, *r) for s in sets for r in ROWS], 1)))
