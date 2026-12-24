#!/usr/bin/env python3
"""Runs the lattice estimator (malb/lattice-estimator, commit 53da598, under Sage) on the Module-LWE instances of the suites, as
unstructured LWE, and on ML-KEM and ML-DSA. Prints log2 of the cost and the block size.
usage: PYTHONPATH=ESTIMATOR sage -python run_estimator.py [JOBS] > estimator.out"""
import json, os, signal, sys
from multiprocessing import Pool
from sage.all import oo, log
from estimator import LWE, ND
from estimator import reduction as R
from estimator.lwe_dual import dual_hybrid as guessing
from estimator.lwe_guess import guess_composition
J = json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/../../suites.json"))
CB, U = ND.CenteredBinomial, ND.Uniform
# name: degree, rank, modulus, distribution of secret and error, samples in ring elements
SETS = {s["name"]: (s["deg"], s["n"], int(s["q"]), CB(2), s["n"] + s["m"]) for s in J["suites"]} | {
    "ML-KEM-768": (256, 3, 3329, CB(2), 3), "ML-KEM-1024": (256, 4, 3329, CB(2), 4),
    "ML-DSA-65": (256, 5, 8380417, U(-4, 4), 6), "ML-DSA-87": (256, 7, 8380417, U(-2, 2), 8)}
def params(name): N, n, q, D, m = SETS[name]; return LWE.Parameters(n=N*n, q=q, Xs=D, Xe=D, m=m*N)
def model(s):
    a, _, b = s.partition(":")
    return R.ADPS16(mode=b) if a == "ADPS16" else getattr(R, a)(nn=b) if b else getattr(R, a)()
GATES = "MATZOV:list_decoding-classical"
MODELS = ["ADPS16:classical", "ADPS16:quantum", "ADPS16:paranoid", "ChaLoy21", "BDGL16", "LaaMosPol14", "ABLR21", "ABFKSW20", "CheNgu12",
    *("MATZOV:list_decoding-" + x for x in ("classical", "naive_classical", "g", "dw", "t_count", "naive_quantum", "ge19")),
    *(f"{a}-{x}" for a in ("MATZOV:random_buckets", "MATZOV:all_pairs", "GJ21:list_decoding") for x in ("classical", "dw"))]
ATTACKS = dict(
    usvp=lambda p, c, s: LWE.primal_usvp(p, red_cost_model=c, red_shape_model=s),
    bdd=lambda p, c, s: LWE.primal_bdd(p, red_cost_model=c, red_shape_model=s),
    dual=lambda p, c, s: LWE.dual(p, red_cost_model=c),
    dual_hybrid=lambda p, c, s: LWE.dual_hybrid(p, red_cost_model=c),
    dual_guess=lambda p, c, s: guessing(p, red_cost_model=c),
    dual_guess_fft=lambda p, c, s: guessing(p, red_cost_model=c, fft=True),
    bdd_hybrid=lambda p, c, s: LWE.primal_hybrid(p, mitm=False, babai=False, red_cost_model=c, red_shape_model=s),
    babai_hybrid=lambda p, c, s: LWE.primal_hybrid(p, mitm=False, babai=True, red_cost_model=c, red_shape_model=s),
    mitm_hybrid=lambda p, c, s: LWE.primal_hybrid(p, mitm=True, babai=True, red_cost_model=c, red_shape_model=s),
    bkw=lambda p, c, s: LWE.coded_bkw(p),
    arora_gb=lambda p, c, s: guess_composition(LWE.arora_gb)(p))
ROWS = [(GATES, "gsa", a) for a in list(ATTACKS)[4:]] + [(GATES, s, a) for s in ("zgsa", "lgsa") for a in ("usvp", "bdd")] + \
    [(m, "gsa", a) for m in MODELS for a in list(ATTACKS)[:4]]
def late(*_): raise TimeoutError
def run(job):
    (m, s, a), name = job; signal.signal(signal.SIGALRM, late); signal.alarm(1800)
    try: c = ATTACKS[a](params(name), model(m), s); return "inf" if c["rop"] == oo else "%.1f b%d" % (float(log(c["rop"], 2)), c.get("beta", 0))
    except Exception: return "-"  # no result in 30 minutes, or the estimator fails
    finally: signal.alarm(0)
if __name__ == "__main__":
    jobs = [(r, n) for r in ROWS for n in SETS]
    with Pool(int(sys.argv[1]) if sys.argv[1:] else None) as P: out = dict(zip(jobs, P.map(run, jobs, 1)))
    print("model shape attack | " + " | ".join("%s (N %d, n %d, q %d, samples %d)" % (k, *v[:3], v[4]) for k, v in SETS.items()))
    for r in sorted(ROWS): print(" ".join(r) + " | " + " | ".join(out[r, n] for n in SETS))
