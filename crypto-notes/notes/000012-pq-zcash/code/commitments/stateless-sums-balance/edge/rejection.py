"""The rejection constant M_r of the gadget sampler in each set: the bound of Lemma C3(3), and four sampled keys."""
from edge import *

for row in ROWS:
    pp, m = Params(row), []
    k, l, d = pp.k, pp.l, pp.d
    for seed in range(4):
        T = centred_gaussian(pp.sT, unit(2 * k * l * k * d, 'T', seed, row)).reshape(2 * k, l * k, d)
        m.append(np.log2(theta(1 / np.diag(gram_factor(pp, pp.fft(T))[0]))).sum())
    print('%s: log2 M_r bound %.1f, sampled keys' % (row, pp.mr()), ' '.join('%.1f' % x for x in m), flush=True)
