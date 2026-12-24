#!/usr/bin/env python3
"""What Theorem M's extractor costs in the second stage, at the free parameters that table.py finds.

n_c is the mean number of reruns that read a slot over a content. A query of round 2 survives grinding with probability
2^-b2, and each of its four slots is read once for every column that Fill gathers (v), compares (t + 2, weighted by w-hat)
or digest that is opened (r + 1), for the group and the approval proof below it. The leaves' own reruns are added."""

import merging_bound as mb
from merging_bound import SH, best, lg, mk, read, wf

for name, wb, k in (('ideal, capped', 60, dict(om=60)), ('bridged, full', 64, dict(ct=4))):
    mb.W = wf(wb)
    P = mk(**k)
    for goal, (x, a, io) in zip(('1/2', '2^-20'), best(P)):
        T, n = P['ct'] * 2.0**x, P['nodes'][0]
        # the reading that err() picks
        A, B = min(mb.prep(P, 2.0**a, io)[1][0][2][0], key=lambda c: c[0] + c[1] * T)
        nc = next(
            nn
            for nn, z in (read(64, n['k2'], 2.0**a, u, s, 2.0**128) for u, s in SH)
            if abs((1 + 2.0**a) * 2 ** -n['e'][1] + z - A) <= 1e-9 * A
        )
        uses = own = 0
        for L in P['L']:
            v, wh = L['opt'][min(io, len(L['opt']) - 1)]
            uses += L['r'] + 1 + (L['t'] + 2) * wh + v
            own = max(own, (8 if L['head'] else 1) * max(2.0 ** -L['b'][0] * wh * L['l'], 2.0 ** -L['b'][-1] * (v + 1)))
        v = P['L'][0]['opt'][io][0]
        print(
            '%s, at %s: lg T %.1f, lg n_c %.1f, v %d; lg of time over QT: witnesses %.1f, with the comparisons %.1f'
            % (
                name,
                goal,
                x,
                lg(nc),
                v,
                lg(2.0 ** -n['b'][1] * 4 * nc * (v + 1) + 8 * 2.0**-20 * (v + 1)),
                lg(max(2.0 ** -n['b'][1] * 4 * nc * uses, own)),
            )
        )
