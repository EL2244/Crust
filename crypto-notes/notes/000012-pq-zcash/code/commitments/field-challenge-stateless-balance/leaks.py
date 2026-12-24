#!/usr/bin/env python3
"""Two tests on single proofs: the rejection constant on an oversized roster, and the estimate of the secret by
regression when the prover uses u / D in the place of t-hat / q."""
from multiprocessing import Pool

import numpy as np

from attacks_on_hiding import coefficients, places
from core import vectors
from proof import Statement, apply
from scheme import Scheme
from sets import Q


def witness(p, k, r):
    types, s = p.types_of(p.mode(k)), p.secret(r)
    a = np.concatenate([p.A, vectors(len(types) - p.M, p.n, p.d, 'row', r)])
    return s, p.rows(s, types, a, [[r, j] for j in range(len(types))])


def answers(job):
    """For each proof: the least-squares multiplier of u / D - t-hat / q in f on the key's rows, z_0 and z_1."""
    name, off, first, last = job
    p = Scheme(name, off)
    s, rows = witness(p, 2, 0)
    L = [[(p.M, 1)]]
    st = Statement(rows.types, rows.a, rows.u, L, apply(L, rows.words), 0)
    D, m, _ = p.columns(st.types)
    gap, out = places(p, (rows.u / D - rows.that / Q)[:p.M]), []
    for i in range(first, last):
        proof, _ = p.prove(i, st, s, rows, i)
        assert p.verify(i, st, proof)
        f = (p.estimate(st, *proof[:2])[2] / (Q * D) + proof[2]) / m
        multiplier = (places(p, f[:p.M]) * gap.conj()).sum(0) / (abs(gap) ** 2).sum(0)
        out.append(np.concatenate([[multiplier], [places(p, proof[0])], places(p, proof[1])]))
    return out


def regress(pool, name, off, n):
    p = Scheme(name)
    s = witness(p, 2, 0)[0].ravel()
    y = np.array(sum(pool.map(answers, [(name, off, i, i + 10) for i in range(0, n, 10)]), []))
    fit = np.array([np.linalg.lstsq(y[:, 1:, i], y[:, 0, i], rcond=None)[0] for i in range(p.d)]).T
    estimate = coefficients(p, fit[1:].conj()).ravel()
    return np.corrcoef(estimate, s)[0, 1], (np.sign(estimate) == np.sign(s))[s != 0].mean()


if __name__ == '__main__':
    p, found = Scheme('5'), []
    for r in range(10):
        s, rows = witness(p, 65, r)
        found.append(float(p.kernel(rows.types, p.witness(s, rows))[0].rejection_constant()))
    print('M(S) at k = 65 in class 5, ten witnesses: %.0f to %.0f' % (min(found), max(found)), flush=True)
    with Pool() as pool:
        for name in '235':
            print('class %s, 400 answers, estimate of s: correlation %.2f, signs %.2f with u; '
                  'correlation %.2f, signs %.2f with t-hat'
                  % (name, *regress(pool, name, {'posted u'}, 400), *regress(pool, name, (), 400)), flush=True)
