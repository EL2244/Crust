#!/usr/bin/env python3
"""The measurements of messages in the proof of Theorem 1 can all be made before the first fork.

A model of the extractor with R = 3 rounds and k = 2 columns, in which every register has two values. The forks are
random unitaries that use the oracle H and the copy of the point only as controls, as Lemma 7(a) says. Each line
prints two weights that steps (i), (ii), (iv) and (vi) treat as equal, summed over the outcomes of all measurements.
"""

import numpy as np
from numpy.linalg import eigh

rng = np.random.default_rng(7)
OUT = ['y', 'M1', 'M2', 'M3', 'z']  # the prover's outputs; y is the last point
ANC = ['c' + r for r in OUT]  # their copies
AXES = OUT + ['work', 'a1', 'a2', 'H'] + ANC
GRID = dict(zip(AXES, np.indices([2] * len(AXES))))


def hermitian(n):
    g = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return eigh((g + g.conj().T) / np.sqrt(8 * n))


def apply(op, on, controls, v):
    """Apply op[values of the controls] to the registers 'on'."""
    order = [AXES.index(r) for r in controls + on]
    w = np.moveaxis(v, order, range(len(order))).reshape(2 ** len(controls), 2 ** len(on), -1)
    return np.moveaxis((op @ w).reshape(v.shape), range(len(order)), order)


def table(regs, density):
    """A random predicate of the given registers."""
    return (rng.random([2] * len(regs)) < density)[tuple(GRID[r] for r in regs)]


def measure(value, branches):
    """Split each branch (record, vector) by a function of the registers, and append its value to the record."""
    return [(rec + (b,), v * (value == b)) for rec, v in branches for b in (0, 1)]


def weight(branches):
    return sum(np.vdot(v, v).real for _, v in branches)


class Model:
    def __init__(s, copied=OUT, strength=1.0):
        s.copied = copied
        s.accept = table(OUT + ['H'], 0.8)  # Pi
        s.v = (rng.normal(size=GRID['y'].shape) + 1j * rng.normal(size=GRID['y'].shape)) * s.accept
        for r in ANC + ['a1', 'a2']:
            s.v = s.v * (GRID[r] == 0)
        s.v /= np.linalg.norm(s.v)
        s.amp = [
            np.array([u * np.exp(1j * strength * l) @ u.conj().T for l, u in (hermitian(128) for _ in range(4))])
            for _ in range(2)
        ]
        s.forked = [table(OUT + [a, 'H'], 0.9) & (GRID['y'] == GRID['cy']) for a in ('a1', 'a2')]  # E'_j
        s.eq = (GRID['M1'] == GRID['cM1']) & (GRID['M3'] == GRID['cM3'])
        s.view = [table(['z', 'cz', 'H', a], 0.5).astype(int) for a in ('a1', 'a2')]
        s.fin = s.accept & np.all([GRID[r] == GRID['c' + r] for r in copied], axis=0)
        # block diagonal in y
        s.test = np.array([u * (l > 0) @ u.conj().T for l, u in (hermitian(64) for _ in range(2))])
        # (M_1, W_1, W_2) is not a witness
        s.event = rng.permutation([1, 1, 1, 1, 1, 0, 0, 0]).reshape(2, 2, 2)

    def copy(s, v):
        """Add the outputs into anc; with two values per register, this also subtracts them."""
        for r in s.copied:
            v = apply(np.array([np.eye(2), np.eye(2)[::-1]]), ['c' + r], [r], v)
        return v

    def fork(s, j, v, keep, back=True):
        on = OUT + ['work', 'a%d' % (j + 1)]
        v = apply(s.amp[j], on, ['cy', 'H'], v) * keep
        return apply(s.amp[j].conj().transpose(0, 2, 1), on, ['cy', 'H'], v) if back else v

    def forks(s, branches, eq):
        for j in (0, 1):
            branches = [(rec, s.fork(j, v, s.forked[j] & eq)) for rec, v in branches]
        return branches

    def finish(s, branches):
        """Step 3 of the extractor."""
        return [(rec, s.copy(s.fork(0, v, s.forked[0] & s.eq) * s.fin)) for rec, v in branches]

    def fresh(s, branches):
        return weight([(rec, apply(s.test, ['M1', 'M2', 'M3', 'z', 'work', 'H'], ['y'], v)) for rec, v in branches])

    def start(s, *regs):
        branches = [((), s.v)]
        for r in regs:
            branches = measure(GRID[r], branches)
        return branches

    def step_i(s):
        """Passing every Pi_j^0: after writing anc, and after measuring the outputs and H instead of copying them."""
        left = s.forks([((), s.copy(s.v))], True)
        only_y = [
            (rec, apply(np.array([np.eye(2), np.eye(2)[::-1]]), ['cy'], ['y'], v)) for rec, v in s.start(*OUT, 'H')
        ]
        return weight(left), weight(s.forks(only_y, True))

    def step_ii(s):
        """The outcomes C_j: on v_1, and with the point and the two preimages measured first."""

        def collide(branches):
            total = 0
            for j in (0, 1):
                total += weight([(rec, s.fork(j, v, s.forked[j] & ~s.eq, back=False)) for rec, v in branches])
                branches = [(rec, s.fork(j, v, s.forked[j] & s.eq)) for rec, v in branches]
            return total

        return collide([((), s.copy(s.v))]), collide([(rec, s.copy(v)) for rec, v in s.start('y', 'M1', 'M3')])

    def step_iv(s):
        """The last test: with M_1 measured after step 3, and before anc is written."""
        run = lambda branches: s.finish(s.forks([(rec, s.copy(v)) for rec, v in branches], s.eq))
        return s.fresh(measure(GRID['M1'], run(s.start()))), s.fresh(run(s.start('M1')))

    def extractor(s, branches):
        """Steps 2 and 3, kept on the event. The first entry of a record is M_1, and the views are appended."""
        branches = [(rec, s.copy(v)) for rec, v in branches]
        for j in (0, 1):
            branches = [
                (rec + (b,), s.fork(j, v, s.forked[j] & s.eq & (s.view[j] == b))) for rec, v in branches for b in (0, 1)
            ]
        return [(rec, v) for rec, v in s.finish(branches) if s.event[rec[0], rec[-2], rec[-1]]]

    def step_vi(s):
        """The last test on the event: with y and M_2 measured at the end, and on v; and with M_2 never measured."""
        late = measure(GRID['M2'], measure(GRID['y'], s.extractor(s.start('M1'))))
        return s.fresh(late), s.fresh(s.extractor(s.start('M1', 'y', 'M2'))), s.fresh(s.extractor(s.start('M1')))


worst = 0
for trial in range(3):
    m = Model(strength=(0.5, 1.0, 2.0)[trial])
    for name, step in (('(i)', m.step_i), ('(ii)', m.step_ii), ('(iv)', m.step_iv), ('(vi)', m.step_vi)):
        a, b, *rest = step()
        worst = max(worst, abs(a - b) / a)
        print(
            'model %d, step %-4s %.6f %.6f' % (trial + 1, name, a, b)
            + ''.join('; M_2 not measured %.6f' % x for x in rest)
        )
assert worst < 1e-10
print('all pairs agree within a relative 1e-10')

a, b, _ = Model(copied=['y', 'M1', 'M3', 'z']).step_vi()
assert abs(a - b) / a > 1e-3
print('control, anc without M_2, step (vi): %.6f %.6f FAILS (wanted)' % (a, b))
