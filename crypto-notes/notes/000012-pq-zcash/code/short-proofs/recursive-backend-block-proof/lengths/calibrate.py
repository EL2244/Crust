#!/usr/bin/env python3
# calibrate.py: fits the unit costs of model.py to timed runs on one core, and prints costs.txt.
#
# usage: calibrate.py shape log [shape log ..]
# A log is the output of "terminal p" with LG=1 and OMP_NUM_THREADS=1, which lists the time of each phase.
import re
import sys
from collections import defaultdict

import numpy as np
from scipy.optimize import nnls

import model

# For each side, the phases of a layer that belong together and the counts of work that explain their time.
GROUPS = {
    'P': [(r'tree|enc', ['P.keccak', 'P.leaf', 'P.node', 'P.ground', 'P.sort', 'P.encode']),
          (r'gkr\..*|lin|top|ring.*|setup', ['P.gates', 'P.units']),
          (r'pin.*|rows.*|h|psi|wk|good|index|fold', ['P.sample']),
          (r'f\..*|fo\..*', ['P.grid', 'P.program'])],
    'V': [(r'gkr\..*|lin|top|ring.*|setup', ['V.gates', 'V.calls', 'V.symbols']),
          (r'pin.*|rows.*|h|psi|wk|index|fold', ['V.sample', 'V.pin']),
          (r'f\..*|fo\..*', ['V.program'])],
}
rows = defaultdict(list)
for shape, log in zip(sys.argv[1::2], sys.argv[2::2]):
    g, layers = model.run(open(shape).read())
    scale = lambda k: int(g['R']) / 24 if k in ('P.keccak', 'P.kgrind') else 1
    lines = open(log).read().splitlines()
    for head, phases in zip(lines, lines[1:]):
        m = re.match(r'\s+([PV]) ok ([\d.]+) s, grinding ([\d.]+) s 2\^([\d.]+)', head)
        if not m:
            continue
        side, t = m[1], dict(zip(phases.split()[::2], map(float, phases.split()[1::2])))
        if side == 'P':
            rows['P.grind', 'P.kgrind'].append(
                (float(m[3]), [2 ** float(m[4]), sum(y.work['P.kgrind'] for y in layers) * scale('P.kgrind')]))
        else:
            rows['V.grind',].append((float(m[3]), [2 ** float(m[4])]))
        for i, y in enumerate(layers):
            for pattern, keys in GROUPS[side]:
                own = lambda k: k.startswith(f'L{i}.') and re.fullmatch(pattern, k[3:]) or \
                    i == 0 and '.' not in k and re.fullmatch(pattern, k)
                x = [y.work[k] * scale(k) for k in keys]
                if any(x):
                    rows[tuple(keys)].append((sum(v for k, v in t.items() if own(k)) / 1e3, x))
print('# seconds on one core for each count of work in model.py, fitted by calibrate.py')
for keys, data in rows.items():
    y, A = np.array([d[0] for d in data]), np.array([d[1] for d in data], float)
    unit, w = np.maximum(A.max(axis=0), 1e-9), 1 / (y + .1 * y.mean() + 1e-9)
    c = nnls(A / unit * w[:, None], y * w)[0] / unit
    print(f'# mean relative error {np.mean(abs(A @ c - y) * w):.2f} over {len(y)} phases')
    for k, v in zip(keys, c):
        print(k, f'{v:.3g}')
