"""Runs the lattice estimator on the instances of lattice_prices.py and writes lattice_prices.json.

usage: PYTHONPATH=ESTIMATOR sage -python lattice_prices_estimator.py, or with python where passagemath is installed
ESTIMATOR is a checkout of https://github.com/malb/lattice-estimator at commit 53da5982597709ba0fdf94ea37a84d822310fd84.
The attacks and settings are those of note 000001 (code/calc/margins/_price_estimator.py). A result is the cost in bits
with its block size, null if the cost is infinite, or the reason why the estimator gave none. On wide secrets the
estimator's search for the dual hybrid can end a few bits apart from run to run, or with an error, so such an attack
is tried again. That attack does not set the least price there."""

import json
import os
import tempfile

from lattice_prices import HERE, SETS, _model, instance
import _price_estimator

if __name__ == '__main__':
    todo = {_model.estimator_key(instance(s)): instance(s) for s in SETS}
    out = {key: {'rough': {}, 'default': {}} for key in todo}
    jobs = [(key, inst, setting) for key, inst in todo.items() for setting in out[key]]
    for _ in range(5):
        with tempfile.TemporaryDirectory() as cache:
            for key, setting, attack, result in _price_estimator.run(jobs, cache):
                if isinstance(out[key][setting].get(attack, ''), str):
                    out[key][setting][attack] = result
        jobs = [j for j in jobs if any(isinstance(v, str) for v in out[j[0]][j[2]].values())]
    lines = (' %s: %s' % (json.dumps(key), json.dumps(runs, sort_keys=True)) for key, runs in out.items())
    with open(os.path.join(HERE, 'lattice_prices.json'), 'w') as f:
        f.write('{\n' + ',\n'.join(lines) + '\n}\n')
