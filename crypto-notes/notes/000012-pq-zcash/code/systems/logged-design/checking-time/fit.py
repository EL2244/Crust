# fit.py FILE..: fits the charges of Appendix A to the times of measure.py, by least squares on relative errors with
# coefficients of at least 0, and compares each block's time with its charge. Then the charges of four blocks.
# Several counts move together (groups and stacked items, block proofs and epochs), so only their sums are well determined.
import sys
import numpy as np
from scipy.optimize import nnls
from math import ceil

TABLE = dict(group=350, approval=150, stacked=300, slow=8500, slow_full_subroots=1 / 17, seal=5000, stacked_kind=8000, epoch=500,
             epoch_subroots=1 / 32, kind_epoch_subroots=1 / 40, merge=400, capacity=300, merge_epoch_subroots=1 / 110)
rows = [l.split() for f in sys.argv[1:] for l in open(f) if l[0] != '#']
X = np.array([r[3:-2] for r in rows], float)
charge, time = (np.array([r[i] for r in rows], float) for i in (-2, -1))
fit = nnls(X / time[:, None], np.ones(len(rows)))[0]
print('blocks', len(rows), '; the fit is off by %.0f%% (root mean square)' % (100 * np.sqrt(np.mean((X @ fit / time - 1)**2))))
for (k, v), f in zip(TABLE.items(), fit):
    print('%-22s table %8s  fit %8s' % ((k, v, round(f)) if v > 1 else (k, '1/%d' % round(1 / v), '1/%d' % round(1 / f) if f else 0)))
ratio = time / charge
print('time over charge: least %.2f, median %.2f, most %.2f (%s)' % (ratio.min(), np.median(ratio), ratio.max(), ' '.join(rows[ratio.argmax()][:3])))
for r, q in zip(rows, ratio):
    print(*r[:3], 'charge', r[-2], 'time', r[-1], 'ratio %.2f' % q)


def stacked(groups, approvals, subroots, per_list):
    """Charge of a first-stage block of stacked items on one epoch; approvals are 0 or one for each group."""
    lists = ceil(groups / per_list)
    return groups * 650 + approvals * 150 + lists * (5000 + 8000 + 500 + ceil(subroots / 32) + ceil(subroots / 40))


close = lambda names, ns: ceil(names * ns / (1000 * 512))
print('910 reference payments at K = 256, 38 subroots an epoch: %.2f s' % (stacked(910, 910, 38 * 256, 1129) / 1e6))
print('the same under one tree of 304 merge proofs, 228 of them over groups: %.2f s' % (
    (910 * 500 + 304 * 400 + 228 * (300 + ceil(38 * 256 / 110)) + 8500 + 5000) / 1e6))
print('close of an epoch, s a block: at 910 payments a block %.2f (first stage), %.2f (second); with all room used %.2f' % (
    close(1820 * 2**15, 650) / 1e6, close(1820 * 2**15, 400) / 1e6, close((2**14 - 1) * 2**15, 650) / 1e6))
print('2^13 stacked groups with approvals at K = 512, 342 subroots an epoch, beside the largest close: %.1f s' % (
    (stacked(2**13, 2**13, 342 * 512, 910) + close((2**14 - 1) * 2**15, 650)) / 1e6))
