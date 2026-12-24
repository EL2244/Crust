"""python3 _collect.py FILE.json ... : joins the caches under prices/ into _data/prices.json,
{model: {instance key: {attack: bits}}}, for the instances in the files. The further keys partial, block-size
and blocks hold failed attacks and block sizes."""
import glob
import json
import os
import sys

import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))


def read(*path):
    f = os.path.join(HERE, "prices", *path)
    return json.load(open(f)) if os.path.exists(f) else None


def run_of(inst, setting):
    """{attack: result} of the estimator, or None if it was not run."""
    names = glob.glob(os.path.join(HERE, "prices", "estimator", "%s.%s.*.json" % (model.estimator_key(inst), setting)))
    return {a: v for f in sorted(names) for a, v in json.load(open(f)).items()} or None


out = {}
for f in sys.argv[1:]:
    for inst in model.lattice_instances(json.load(open(f)).get("instances", {})).values():
        key = model.key(inst)
        spec = read("spec", key + ".json") or {}
        if inst.get("yardstick"):
            spec.pop("quantum", None)
        for m, attacks in spec.items():
            out.setdefault("core-" + m, {})[key] = {a: round(v["bits"], 2) for a, v in attacks.items()}
        for setting in ("rough", "default", "default-q"):
            run = run_of(inst, setting)
            failed = ["all"] if run is None else sorted({a.split("/")[0] for a, v in run.items() if isinstance(v, str)})
            if failed:  # the estimator was not run, or an attack ended with an error or at the time limit
                out.setdefault("partial", {}).setdefault(setting, {})[key] = failed
            if run is not None:
                row = {a: v["bits"] for a, v in run.items() if isinstance(v, dict)}
                if setting == "default" and row:
                    out.setdefault("block-size", {})[key] = run[min(row, key=row.get)]["beta"]
                if "arora-ge" in spec.get("classical", {}):
                    row["arora-ge (formula)"] = round(spec["classical"]["arora-ge"]["bits"], 2)
                out.setdefault("estimator-" + setting, {})[key] = row
                if "cited" in inst:  # the text quotes block sizes of single attacks
                    out.setdefault("blocks", {}).setdefault(setting, {})[key] = {a: v["beta"] for a, v in run.items() if isinstance(v, dict)}
json.dump(out, open(os.path.join(HERE, "_data", "prices.json"), "w"), indent=0, sort_keys=True)
print({m: len(v) for m, v in out.items()})
