# Core-seconds at the first parameter set: the times of bench/times.out, scaled to full blocks and a window of two full
# epochs; also the hints of the second set against 252 full epochs.
# The price of a proved hash call is read from ../../short-proofs/blake3-leaf-proof/rates/rates.out (128 bits, one core,
# proofs of 2^15 calls); the rate of BinarySpartan, 872,000 calls a second on 12 cores at 100 bits, is quoted beside it
# from ePrint 2026/1656, and so is that of the wide batch prover, about 5 us a call with its witness
# (../../recursion/verifier-trace-batch-prover/tree.out).
import os, re
from math import log2, sqrt, ceil, exp, log1p

os.chdir(os.path.dirname(os.path.abspath(__file__)))
runs = {}
for l in open('bench/times.out'):
    if l.startswith('== '):
        k = l[3:].strip()
        runs.setdefault(k, '')
    elif runs:
        runs[k] += l


def least(cmd, pat):
    return min(float(x) for x in re.findall(pat, runs[cmd]))


rates = open('../../short-proofs/blake3-leaf-proof/rates/rates.out').read()
own = float(re.search(r'2\^15 calls, rate 1/4: ([\d.]+) us a call', rates)[1]) * 1e-6
L = 4096
table = float(re.search(r'epoch 1:.* (\d+) ns mean', runs['hash_table 28 67500'])[1])
for nm, n, lh, l0, l1, bu, val, hold, join in (
    ('low', 67500, 14, 21, 19, 24, '40', '14 21 132 135000 4', '14 21 21 132 24'),
    ('high', 33750000, 20, 27, 24, 22, '1', '20 18 1030 200000 4', '20 27 18 1030 22'),
):
    N = n * L
    col = N / 2**l0
    v = 'validator %d %d %d %d %s' % (lh, l0, l1, n, val)
    pr, ins, rhs = least(v, r'probes (\d+)'), least(v, r'insert (\d+)'), least(v, r'right side ([\d.]+)')
    bl = least('release/block %d %d %d %d %d' % (n, lh, l0, l1, bu), r'total (\d+)')
    tot = pr + ins + bl + rhs * 1e6 / n
    print(
        '==',
        nm,
        'validator ns/value: probes and insertion %.0f, rest of the block %.0f, total %.0f; right side ms %.2f; core-s per block %.3f'
        % (pr + ins, bl, tot, rhs, tot * n * 1e-9),
    )
    if nm == 'low':
        print(' hash tables ns/value %.0f; pole check over hash tables %.1f' % (table, tot / table))
    h = 'release/pole holder ' + hold
    t1 = least(h, r'([\d.]+) ns/pair') * 1e-9
    t0 = least(h, r'mode 0: ([\d.]+)') * 1e-9
    a, b = n * 2 * col * t1, n * 2 * col * t0
    print(
        ' holder ns/pair: best order %.1f, probe by probe %.1f; hint core-s %.3g-%.3g, cores busy %.2g-%.2g'
        % (t1 * 1e9, t0 * 1e9, a, b, a / 75, b / 75)
    )
    # second set, builders stopped: each of n2 values probes 252 full epochs of 2^c2 level-0 columns, at the same rates
    n2, c2 = (15000, 20) if nm == 'low' else (7500000, 25)
    pairs = n2 * 252 * n2 * L / 2**c2
    print(' second set, 252 epochs probed: pairs %.3g, hint core-s %.3g-%.3g' % (pairs, pairs * t1, pairs * t0))
    j = 'release/join ' + join
    for w in ('shared pass', 'additions', 'additions and trees'):
        t = least(j, w + r' ([\d.]+)')
        print(' join, %s: %.1f ns/occupant, core-s %.0f' % (w, t, 2 * N * t * 1e-9))
    # each of two blocks fills a share d of c columns, all in distinct cells: a column takes -ln(1-2d)*h draws, and this
    # d makes the factor 1
    t2 = least('convolution %d' % lh, r'([\d.]+) s by')
    d = (1 - exp(-1)) / 2
    c = n / (d * 2**lh)
    print(
        ' convolution s %.4f; two blocks ground into %.0f columns: trials 2^%.1f, pairs 2^%.1f n, core-s by pairs %.3g, by convolution %.3g'
        % (t2, c, log2(-log1p(-2 * d) * 2 ** (lh + l0)), log2(d * 2**lh), n * d * 2**lh * t1, c * t2)
    )
    print(
        ' crowding bound per sqrt(groups*blocks), core-s %.3g-%.3g; reached with %.0f columns, trials 2^%.1f'
        % (n * sqrt(t1 * t2), n * sqrt(t0 * t2), n / sqrt(t2 / t1), 1 + log2(2**l0 * sqrt(t2 / t1)))
    )
    # proved tree: three path computations and five more calls per value; shared, a path costs the distinct inner nodes
    # above n random leaves of N
    dO = ceil(log2(N + 1))
    sh = (
        sum(m * (1 - exp(n * log1p(-1 / m))) if m > 1 else 1 for m in (ceil((N + 1) / 2**i) for i in range(1, dO + 1)))
        / n
    )
    print(
        ' proved tree: depth %d, shared nodes per path %.1f, calls per value %.0f shared, %d apart'
        % (dO, sh, 3 * sh + 5, 3 * dO + 5)
    )
    for pv, t in (('BinarySpartan', 12 / 872e3), ('ours', own), ('wide batch', 5e-6)):
        for c in (3 * sh + 5, 3 * dO + 5):
            print(
                '  %s %.1f us, %.0f calls: core-s %.0f, over the hint %.0f-%.0f; sketch validators that use up the saving %.0f-%.0f'
                % (
                    pv,
                    t * 1e6,
                    c,
                    n * c * t,
                    n * c * t / b,
                    n * c * t / a,
                    (n * c * t - b) / (tot * n * 1e-9),
                    (n * c * t - a) / (tot * n * 1e-9),
                )
            )
