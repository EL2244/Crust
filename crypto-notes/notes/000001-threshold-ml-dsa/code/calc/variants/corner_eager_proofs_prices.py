#!/usr/bin/env python3
"""Figures of proofs/glaze-samples-eager.md: the joint test on samples with proofs beside scores, for a set that signs often.
Run: python3 corner_eager_proofs_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Control: a play by lot meets the count of a stage and misses it with 15 eager attempts less.
"""
import mpmath as mp

import lasting_samples_relation as rel
from _corner_eager import *

by = {r.no: r for r in sized.ROWS + PRICED + SENT}


def lot(r, j, n, way, runs=200000):
    """A stage by lot, round by round: the chance to sign, rounds after Score, answers on eager attempts, answers on others, and proofs of others."""
    rng, each, f, out = np.random.default_rng(7), 1 / mean_block(r.level), classes(r, r.k, RULE)[2], np.zeros(5)
    hit, rank = rng.random((runs, j, r.k)) < each, rng.integers(0, 4, (runs, j, r.k))
    first_ = (np.arange(j * r.k) < n).reshape(j, r.k)
    a, b = np.where(hit & first_, rank, 9).min(2), np.where(hit & ~first_, rank, 9).min(2)
    for x, y in zip(a, np.where(a < 9, 9, b)):
        queue = [[g, True, 2] for g in groups(sorted(x[x < 9])[:5], f, way[0])] + [[g, False, 3] for g in groups(sorted(y[y < 9])[:5], f, way[0])]
        for at, (now, proved, kind) in enumerate(queue):
            if not queue[at][1]:
                out[1], out[4] = out[1] + 1, out[4] + len(now)
            if at + 1 < len(queue) and not queue[at + 1][1] and math.prod(1 - f[c] for c in now) >= way[1]:
                queue[at + 1][1], out[4] = True, out[4] + len(queue[at + 1][0])
            out[1], out[kind] = out[1] + 1, out[kind] + len(now)
            if any(rng.random() < f[c] for c in now):
                out[0] += 1
                break
    return out / runs


if __name__ == "__main__":
    r = by[68]
    y, z, less = stage_of(by[44], 14, 95, (0.1, 0)), lot(by[44], 14, 95, (0.1, 0)), lot(by[44], 14, 80, (0.1, 0))
    ok = max(abs(y - z)) < 0.008 < abs(y[3] - less[3])
    print("control: a stage of row 44 %s, by lot %s, with 15 eager attempts less %s: %s" % (np.round(y, 3), np.round(z, 3), np.round(less, 3), "holds" if ok else "MISSED"))
    whole = lambda p: p[0] + p[1] + 16 * (p[2] + p[3])
    print("1. A proof on row 68 at four attempts a link, bytes listed ahead, listed after, handed ahead, handed after; sent in all to 16 verifiers; after the message; received from one prover")
    for name, o in (("as on checked coins", dict(once=False, chosen=False)), ("kappa once", dict(chosen=False)), ("chosen masks", dict(once=False)), ("both", {}), ("both, hash of 48 and tag of 24 bytes", dict(short=24))):
        p = proof(r, 4, **o)
        print("   %s: %s; %.0f; %.0f; %.0f" % (name, ", ".join("%.0f" % x for x in p), whole(p), p[1] + 16 * p[3], sum(p)))
    print("   Key, once a pool: %s B; counters: %.3f and %.3f bits a value at the own and at the full margin" % ("; ".join("%.0f" % x for x in key_step(r)), chunks(28, FIT[0]) * 8 / 28, chunks(28, FIT[1]) * 8 / 28))
    mp.mp.dps = 80
    test_, draws = rel.test(rel.ROWS_G, rel.S_G, rel.G_G, rel.BIG, rel.DMAX, rel.REACH, rel.RX, 0.7 * sqrt(rel.P), 391), lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7
    values, trial = 271 + 8 + 66 + 21 + 70, 2 * rel.BIG / test_["kept"] * (2.0 ** test_["clip"] / (rel.BIG - test_["kept"]) + 2.0 ** -87.3)
    one = draws(16, values) + draws(1, 20 * 16)
    most = max(x.units for x in by.values())
    rest = 2.0 ** 64 * (draws(31, 48 + 128) + draws(1, 31 * 648)) + 2 ** 10 * 32 * (2 ** -24.3 + draws(31, 8207))
    marks = -64.7 + log2(20 * (values + 20) * 25 * 16), -64.7 + log2(20 * (747 * 25 * 24 + 133 * 25 * 16))
    fine = most * trial < 2.0 ** -37 and most * one < 2.0 ** -35 and 2.0 ** 72 * one + rest < 0.005 and max(marks) < -41
    print("2. log2 nats at 2^44 attempts, worst row: trials %.1f, samples of proofs %.1f; at 2^72 in all: trials %.1f, iota %.4f; log2 of a false mark in a call %.1f and in a session %.2f; finite draws %.0f: %s" % (
        log2(most * trial), log2(most * one), log2(2.0 ** 72 * trial), 2.0 ** 72 * one + rest, *marks, log2(most) - 299, "hold" if fine else "MISSED"))
    print("all controls hold" if ok and fine else "A CONTROL FAILS")
    sys.exit(0 if ok and fine else 1)
