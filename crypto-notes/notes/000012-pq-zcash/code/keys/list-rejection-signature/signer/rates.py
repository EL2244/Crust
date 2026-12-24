#!/usr/bin/env python3
"""Rates of the scheme, from the device code compiled for the host. usage: rates.py [processes]"""
from math import comb, sqrt, log2
from multiprocessing.pool import ThreadPool
from device import *
SIGS, RANDS, EACH = 5000, 1000, 1000
run = lambda *a: [l.split() for l in sp.run(list(map(str, a)), capture_output=True, text=True, check=True).stdout.splitlines()]
ms = lambda x, f='%.3f %.3f': f % (np.mean(x), np.std(x) / sqrt(len(x)))
x = {i: host(i, 'blake3') for i in range(1, 7)}
with ThreadPool(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as p:
    sign = p.starmap_async(run, [(x[i], 'sign', 500 * j, 500) for i in x for j in range(SIGS // 500)], 1)
    bottom = p.starmap_async(run, [(x[i], 'bottom', RANDS, EACH) for i in x], 1)
    along = p.starmap_async(run, [(x[i], 'along', j, 25000) for i in x for j in range(16)], 1)
    sign, bottom, along = sign.get(), bottom.get(), np.array(along.get(), float).reshape(6, 16, 2).mean(1)
more = []
print('set, stopping rate of Rand, standard error, tries | loops per signature of the output signer, standard error, signatures |')
print('mean over r of (1 - pass)^8 | bytes by which the coder stays below the fixed length: mean, standard deviation')
for i in x:
    b, rows = build(i, 'blake3'), sum(sign[(i - 1) * SIGS // 500:i * SIGS // 500], [])
    s, o = (np.array([r[1:] for r in rows if r[0] == k], float) for k in ('spend', 'output'))
    stop, n, B = 2 * SIGS, s[:, 1].sum() + o[:, 0].sum(), np.array(bottom[i - 1], int)
    bot = np.mean([comb(int(m - a), 8) / comb(int(m), 8) for a, m in B[:, :2]])
    mean = B[:, 3].sum() / B[:, 2].sum()
    print(i, '%.5f %.5f %d |' % (stop / n, sqrt(stop) / n, n), ms(o[:, 2]), len(o), '| 2^%.1f | %.1f %.1f' % (log2(bot), mean, sqrt(B[:, 4].sum() / B[:, 2].sum() - mean ** 2)))
    done = s[s[:, 8] > 0]
    t, l, a = s[:, 2].sum() - len(done), s[:, 3].sum() - len(done), s[:, 4].sum() - len(done)
    rate = lambda k, n, c: '%.4f %.4f' % (c * k / n, c * sqrt(k * (1 - k / n)) / n)
    more.append('%d %d %d %d | %s | %s | %s | %s | %s | %s | %.4f %.4f' % (
        i, s[:, 9].sum(), len(s) - len(done), o[:, 4].sum(), ms(s[:, 0], '%.2f %.2f'), ms(np.append(s[:, 1], o[:, 0]), '%.1f %.1f'), ms(s[:, 4] - (s[:, 8] > 0)),
        rate(l, t, b.M0 / 256), rate(a, t, b.M0 / 256 * b.R / b.L / 2 ** UNIT), '%.4f %.4f' % tuple(along[i - 1]), 1 - B[:, 2].sum() / B[:, 1].sum(), (B[:, 2] - B[:, 0]).sum() / B[:, 1].sum()))
print('\nset, spends that verify, spends that end without a signature, outputs that verify, of %d each | keys tried | tries of Rand | loops per spend |' % SIGS)
print('pass rate of the weight test times M_0 | acceptance rate times M_0 M | part of z along c s in 400,000 responses, in standard deviations: mean, mean square | responses too long in norm, in bytes')
print(*more, sep='\n')
