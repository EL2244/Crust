"""sage -python _price_estimator.py FILE.json ... : prices by the lattice estimator, cached in prices/estimator/.

The estimator (https://github.com/malb/lattice-estimator) must be on PYTHONPATH. It is used as a black box, in three
settings: its rough and default estimates, and the default with quantum sieving.
"""
import json
import os
import signal
import sys
from math import log2, sqrt
from multiprocessing import get_context

from estimator import LWE, ND, RC, SIS
from estimator.lwe_guess import guess_composition
from estimator.reduction import MATZOV
from sage.all import ZZ, oo

import _model as model

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prices", "estimator")
SECONDS = int(os.environ.get("SECONDS_PER_ATTACK", 900))
COST = {"rough": RC.ADPS16, "default": RC.MATZOV, "default-q": MATZOV(nn="quantum")}


def distribution(d, n):
    t = d["type"]
    if t == "uniform":
        return ND.Uniform(-d["eta"], d["eta"]) if "eta" in d else ND.Uniform(d["lo"], d["hi"])
    if t == "cbd":
        return ND.CenteredBinomial(d["eta"])
    if t == "binary":
        return ND.Uniform(0, 1)
    if t == "ternary":
        p = model.variance(d)
        if abs(p - 0.5) < 1e-9 and "h" not in d:
            return ND.CenteredBinomial(1)
        if abs(p - 2 / 3) < 1e-9 and "h" not in d:
            return ND.Uniform(-1, 1)
        half = round(p * n / 2)
        return ND.SparseTernary(half, half, n)
    return ND.DiscreteGaussian(sqrt(model.variance(d)))


def modulus(inst):
    q = inst["q"]
    return ZZ(q) if not isinstance(q, dict) else ZZ(round(2 ** (q["log2"] % 1 + 30))) * ZZ(2) ** (int(q["log2"]) - 30) if q["log2"] > 30 else ZZ(round(2 ** q["log2"]))


def lwe_forms(inst):
    """The instance as given. If the error is the narrower part and samples are few, also the forms in which n error
    coordinates act as the secret; the other coordinates, rescaled, act as errors of their geometric mean width.
    Blocks of unequal width inside secret or error are all given the narrowest width, which can only lower the price."""
    n, m, _, secret, error = model.as_lwe(inst)
    narrow = lambda parts: min((d for d, _ in parts), key=model.variance)
    s, e, q = narrow(secret), narrow(error), modulus(inst)
    m = min(m, 8 * n) if model.log_q(inst) > 16 else m
    m = oo if m >= 2 ** 399 else ZZ(m)
    forms = [LWE.Parameters(n=n, q=q, Xs=distribution(s, n), Xe=distribution(e, n), m=m).normalize()]
    if model.variance(e) < model.variance(s) and n < m < 2 * n:
        for used in (n, (n + m) // 2, m):
            share = float(m - n) / float(used)  # of the samples used, this share keeps the narrow width
            mean = model.variance(e) ** (share / 2) * model.variance(s) ** ((1 - share) / 2)
            forms.append(LWE.Parameters(n=n, q=q, Xs=distribution(e, n), Xe=ND.DiscreteGaussian(mean), m=used))
    return forms


def lwe_attacks(setting, p, standard=False):
    c = COST[setting]
    a = {"usvp": lambda: LWE.primal_usvp(p, red_cost_model=c, red_shape_model="gsa"),
         "dual_hybrid": lambda: LWE.dual_hybrid(p, red_cost_model=c)}
    if setting.startswith("default"):
        a["bdd"] = lambda: LWE.primal_bdd(p, red_cost_model=c)
        a["dual"] = lambda: LWE.dual(p, red_cost_model=c)
    if p.Xs.stddev < 1.1 or standard and setting != "rough":  # guessing part of the secret pays only when the secret is narrow
        a["bdd_hybrid"] = lambda: LWE.primal_hybrid(p, mitm=False, babai=False, red_cost_model=c)
        a["bdd_mitm_hybrid"] = lambda: LWE.primal_hybrid(p, mitm=True, babai=True, red_cost_model=c)
    if setting == "default" and p.m > 64 * p.n:  # with few samples these two are far from the lattice attacks
        a["bkw"] = lambda: LWE.coded_bkw(p)
        a["arora-gb"] = lambda: guess_composition(LWE.arora_gb)(p)
    return a


class Late(Exception):
    pass


def timed(f):
    def ring(*_):
        raise Late()
    signal.signal(signal.SIGALRM, ring)
    signal.alarm(SECONDS)
    try:
        r = f()
        bits = lambda x: round(float(x.log(2) if hasattr(x, "log") else log2(x)), 2)
        if r["rop"] == oo:
            return None
        return {"bits": bits(r["rop"]), "beta": int(r["beta"]) if "beta" in r else None}
    except Late:
        return "time limit"
    except Exception as e:  # the estimator refuses some instances, for example above its largest block size
        return repr(e)[:80]
    finally:
        signal.alarm(0)


def attacks(inst, setting):
    """{name: call of the estimator} for an instance in one setting."""
    if inst["kind"] in ("MSIS", "SIS"):
        rows, cols, _, bound, norm = model.as_sis(inst)
        p = SIS.Parameters(n=rows, q=modulus(inst), length_bound=bound, m=min(cols, 8 * rows), norm=oo if norm == "linf" else 2)
        return {"lattice": lambda: SIS.lattice(p, red_cost_model=COST[setting], red_shape_model="lgsa" if setting == "rough" else "gsa")}
    return {name + ("/exchanged-%d" % p.m if i else ""): f for i, p in enumerate(lwe_forms(inst)) for name, f in lwe_attacks(setting, p, model.is_standard(inst)).items()}


def job(item):
    folder, key, inst, setting, name = item
    path = os.path.join(folder, "%s.%s.%s.json" % (key, setting, name.replace("/", ".")))
    if not os.path.exists(path):
        result = timed(attacks(inst, setting)[name])
        with open(path + ".part", "w") as f:
            json.dump({name: result}, f)
        os.replace(path + ".part", path)
    return item, json.load(open(path))[name]


def run(todo, folder=OUT):
    """Prices [(key, instance, setting)], one process for each attack, the largest instances first; yields (key, setting,
    attack, result). PART=i/n in the environment takes every n-th attack, to share the work among n machines."""
    os.makedirs(folder, exist_ok=True)
    size = lambda i: model.as_sis(i)[0] if i["kind"] in ("MSIS", "SIS") else model.as_lwe(i)[0]
    jobs = [(folder, k, i, s, a) for k, i, s in sorted(todo, key=lambda j: (-size(j[1]), j[0], j[2])) for a in attacks(i, s)]
    part, parts = map(int, os.environ.get("PART", "0/1").split("/"))
    server = get_context("forkserver")  # PARI fails in a process forked from a thread
    server.set_forkserver_preload(["sage.all", "estimator"])
    with server.Pool(int(os.environ.get("JOBS", os.cpu_count())), maxtasksperchild=1) as pool:
        for (_, k, _, s, a), r in pool.imap_unordered(job, jobs[part::parts]):
            yield k, s, a, r


if __name__ == "__main__":
    todo, names = {}, {}
    for f in sys.argv[1:]:
        for name, inst in model.lattice_instances(json.load(open(f)).get("instances", {})).items():
            try:
                model.as_sis(inst) if inst["kind"] in ("MSIS", "SIS") else model.as_lwe(inst)
            except (KeyError, TypeError, ValueError):
                print(name, "NOT PRICED")
                continue
            todo[model.estimator_key(inst)], names[model.estimator_key(inst)] = inst, name
    settings = os.environ.get("SETTINGS", ",".join(COST)).split(",")
    for k, s, a, r in run([(k, i, s) for s in settings for k, i in todo.items()]):
        print(names[k], s, a, r["bits"] if isinstance(r, dict) else r, flush=True)
