# quantum_table.py: lg queries on four ideal values (R Y M D) at 1/2 | 2^-10 | 2^-20 | lg floor; '-' is void.
# keys: A lg approvals, n actions a request, real approvals run (not simulated), fresh the value of Lemma 5, mix the
# values of Lemma 6, ck clock, U lg scanning accounts, ts lg steps a trial, mu lg unmined work, rel lg whole payments;
# mode p Theorem S9.6, t timed, otherwise in calls
import os
from quantum import run

K = (('a', dict(real=1)), ('b', dict(fresh=1)), ('r', dict(fresh=1, real=1)))
N = dict(A=64, n=16, mix=2)
t = dict(mode='t')
X = dict(A=64, n=16)
R = [(th, dict(mode='p', real=1, A=A)) for A in (44, 60, 60.7) for th in 'abr']
R += [
    (th, dict(k, **v))
    for v in (
        N | t,
        N | t | dict(ck=1),
        N,
        N | dict(U=30, mu=4),
        N | dict(n=2, rel=64),
        N | t | dict(n=2, rel=64),
        N | dict(n=2140),
        N | t | dict(n=2140),
        N | t | dict(U=30, ts=10.8),
    )
    for th, k in K
]
R += [('b', dict(fresh=1, mix=2, A=A)) for A in (79, 80, 81)]
# without Lemma 6
R += [
    (th, dict(k, **v))
    for v in (X, X | dict(U=30, mu=4), X | dict(n=2, rel=64), X | t, X | t | dict(ck=1))
    for th, k in K
]
if __name__ == '__main__':
    run(R, int(os.environ.get('JOBS', 1)))
