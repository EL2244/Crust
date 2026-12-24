"""PYTHONPATH=ESTIMATOR sage -python _generator_estimator.py : runs the lattice estimator (commit 53da5982597709ba0fdf94ea37a84d822310fd84) as a black box on
the instances named in _generator_runs.json and writes [bits, block size] for each attack with a finite cost.
A name is a standard, or n, q and the noise: the ramp (a Gaussian of deviation 3.87) or the width of uniform noise."""
import json
import os
from multiprocessing import Pool

from estimator import LWE, ND, schemes
from sage.all import ZZ, log

HERE = os.path.dirname(os.path.abspath(__file__))
PATH = os.path.join(HERE, "_generator_runs.json")


def instance(name):
    if name == "ML-KEM-768":
        return schemes.Kyber768
    if name == "ML-DSA-65":
        return LWE.Parameters(n=1280, q=8380417, Xs=ND.Uniform(-4, 4), Xe=ND.Uniform(-4, 4), m=1536)
    n, q, noise = name.split()
    w = 0 if noise == "ramp" else int(noise)
    error = ND.Uniform(-(w // 2), w - 1 - w // 2) if w else ND.DiscreteGaussian(3.87)
    return LWE.Parameters(n=int(n), q=ZZ(q), Xs=ND.UniformMod(ZZ(q)), Xe=error, m=ZZ(2) ** 75)


def plain(results):
    return {a: [round(float(log(c["rop"], 2)), 1), int(c.get("beta", 0) or 0)] for a, c in results.items() if float(log(c["rop"], 2)) < float("inf")}


def run(job):
    name, kind = job
    p, skip = instance(name), ("arora-gb",) if name.endswith(("ramp", " 769")) else ()
    return plain(LWE.estimate.rough(p, quiet=True) if kind == "rough" else LWE.estimate(p, quiet=True, deny_list=skip))


out = {name: {} for name in json.load(open(PATH))}
jobs = [(name, kind) for name in out for kind in ("rough", "default")]
with Pool() as pool:
    for (name, kind), result in zip(jobs, pool.map(run, jobs, 1)):
        out[name][kind] = result
open(PATH, "w").write("{\n" + ",\n".join(" %s: %s" % (json.dumps(k), json.dumps(v)) for k, v in out.items()) + "\n}\n")
