"""python3 _price_spec.py FILE.json ... : core-SVP prices of all lattice instances, cached in prices/spec/."""
import json
import os
import sys
from multiprocessing import Pool

import _algebraic as algebraic
import _coresvp as coresvp
import _model as model

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prices", "spec")


def arora_ge(n, m, secret, error):
    """On the instance as given, and in normal form (the secret follows the error distribution)."""
    bounded = lambda d: len(model.pmf(d)) if d["type"] != "gaussian" and model.pmf(d) else None
    tail = model.tails(error)
    tail = tail[:: max(1, len(tail) // 12)] + tail[-1:]
    runs = [algebraic.best_arora_ge(n, m, tail, bounded(secret)), algebraic.best_arora_ge(n, m - n, tail, bounded(error))]
    r = min(runs, key=lambda x: x["bits"])
    return {"bits": min(r["bits"], 9999.0), "beta": None, "d": r["degree"]}


def price(inst):
    out = {}
    for m in ("classical", "quantum"):
        if inst["kind"] in ("MSIS", "SIS"):
            out[m] = coresvp.sis(*model.as_sis(inst), m)
        else:
            n, samples, lq, secret, error = model.as_lwe(inst)
            out[m] = coresvp.lwe(n, lq, model.widths(secret, error), m)
            if samples > 64 * n and len(secret) == len(error) == 1:
                out[m]["arora-ge"] = out.get("classical", out[m]).get("arora-ge") or arora_ge(n, samples, secret[0][0], error[0][0])
    return out


def job(item):
    name, inst = item
    try:
        path = os.path.join(OUT, model.key(inst) + ".json")
        r = None if os.path.exists(path) else price(inst)
    except (KeyError, TypeError, ValueError) as e:
        return name, repr(e)
    if r:
        json.dump(r, open(path, "w"))
    return name, json.load(open(path))


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    todo = {}
    for f in sys.argv[1:]:
        todo.update(model.lattice_instances(json.load(open(f)).get("instances", {})))
    with Pool() as pool:
        for name, r in pool.imap(job, todo.items()):
            if isinstance(r, str):
                print(name, "NOT PRICED:", r)
                continue
            print(name, " ".join("%s/%s %.1f (b %s)" % (m[0], a, v["bits"], v["beta"]) for m in r for a, v in r[m].items()))
