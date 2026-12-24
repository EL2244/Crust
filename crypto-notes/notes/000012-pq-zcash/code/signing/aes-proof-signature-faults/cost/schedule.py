# python3 schedule.py > schedule.out : the cost of schedule S, from the emulated time of each stage.
import os
import sys
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE + '/../../aes-proof-signature-flat-design/device')   # the two bare signers
sys.path.insert(0, HERE + '/../../../shared/aes-signer/device')
from bench import Signer, em

REFUSE, RERUN = Signer('signer.c', 'c'), Signer('signer_rerun.c', 'c')
RUNS = 24
# bytes up to the last nonce; grinding bits of the first challenge; for the last search, the probability that a nonce
# is good (aes-proof-signature/counts/nonces.out) and the limit on tries
SETS = (('short', 1802, 10, 2**-12.24, 135001), ('fast', 2079, 0, 2**-10.28, 36001))
SHORT_SEARCHES = [(1 / 8, 208)] * 2 + [(1 / 2, 40)] * 8   # inside M: probability of a good nonce, fixed number of tries


def stages(image, request):
    """Millions of cycles between the marks of one run, and the run."""
    o = em.run(image, request)
    return [(p[0], (q[1] - p[1]) / 1e6) for p, q in zip(o['marks'], o['marks'][1:])], o


def span(d, first, stop):
    """The time from the first mark `first` up to the next mark in `stop`."""
    i = [k for k, _ in d].index(first)
    j = next(j for j in range(i + 1, len(d)) if d[j][0] in stop)
    return sum(t for _, t in d[i:j])


def slope(xs, ys):
    n, sx, sy = len(xs), sum(xs), sum(ys)
    return (n * sum(x * y for x, y in zip(xs, ys)) - sx * sy) / (n * sum(x * x for x in xs) - sx * sx)


def measure(fast):
    """Marks of signer_rerun.c: 30 + k starts stage k (build name, tree, G, M, tests, J, O, Out), 11 and 13 start lane B,
    16 starts K. In signer.c, 22 starts a tree and 8 the last search."""
    name, end, g, p, cut = SETS[fast]
    V = RERUN.vectors(fast, RUNS)
    first = [int.from_bytes(s[32:35], 'little') + 1 if g else 0 for _, s in V]
    last = [int.from_bytes(s[end - 3:end], 'little') + 1 for _, s in V]
    image, R = RERUN.image(fast, '-DVEC'), []
    for x, s in V:
        d, o = stages(image, x)
        assert o['out'][:len(s)] == s   # the reference signature
        R.append(d)
    ram = o['ram']
    mean = lambda f: sum(map(f, R)) / RUNS
    t = dict(lane=mean(lambda d: span(d, 31, [11])), M=mean(lambda d: span(d, 33, [13])),
             O=mean(lambda d: span(d, 36, [16])), Omax=max(span(d, 36, [16]) for d in R),
             ram_test=mean(lambda d: span(d, 34, [35])),
             checks=mean(lambda d: sum(c for k, c in d if k in (1, 16, 37, 14, 15))))
    # a search is run twice; its time is linear in the tries
    per_first = slope(first, [span(d, 32, [33]) / 2 for d in R]) if g else 0
    per_last = slope(last, [span(d, 35, [36]) / 2 for d in R])
    t.update(G=per_first * 2**g, J=per_last / p, Glimit=per_first * (28 << g), Jlimit=per_last * cut)
    x = V[0][0]
    d, o = stages(REFUSE.image(fast, '-DVEC'), x)
    t.update(tree=span(d, 22, [3]), ram=ram - o['ram'],
             refuse=sum(c for k, c in d if k != 8) - 2 * per_first * first[0])
    t['tape'] = t['lane'] - t['tree']
    t['hash'] = span(stages(RERUN.image(fast, ''), x)[0], 30, [31]) / 2
    known = RERUN.image(fast, '-DVEC -DKAT=512')
    x = x[:256] + em.run(known, x)['out'][0x11000:0x11010] + x[272:]
    t['known'] = span(stages(known, x)[0], 34, [35]) - t['ram_test']
    fails = [(1 - q)**k for q, k in SHORT_SEARCHES] + [(1 - p)**cut] + [(1 - 2.**-g)**(28 << g)] * (g > 0)
    t['fail'], t['searches'] = log2(sum(fails)), len(fails)
    return t


def report(fast, n, n3):
    t = measure(fast)
    part = lambda k: t['tree'] / k + t['tape']
    work = lambda k: 2 * k * part(k) + 2 * t['M'] + 2 * (t['G'] + t['J']) + t['O'] + t['checks'] + 2 * t['hash']
    rerun = max(2 * part(n), 2 * t['M'], t['Omax'])
    tests = t['known'] + 2 * (t['hash'] + t['ram_test'])
    reply = work(n) - t['O'] + t['Omax'] + rerun
    print('%s set, n = %d, millions of cycles' % (SETS[fast][0], n))
    print('  stages: tree %.1f, tape %.1f, messages %.1f, long searches %.1f + %.1f, opening %.1f (most seen %.1f), checks %.1f, hash of the firmware %.1f'
          % tuple(t[k] for k in ('tree', 'tape', 'M', 'G', 'J', 'O', 'Omax', 'checks', 'hash')))
    print('  self-tests: known answer %.1f, RAM test %.1f; all, with two hashes and two RAM tests, %.1f' % (t['known'], t['ram_test'], tests))
    print('  work in S-, second order  %.0f' % (t['refuse'] + 2 * (t['G'] + t['J']) + 2 * t['hash']))
    print('  work in S                 %.0f' % work(n))
    print('  time until S replies      %.0f (longest rerun %.1f)' % (reply, rerun))
    print('  with the self-tests       %.0f' % (reply + tests))
    print('  time until S refuses      %.0f' % (reply + tests + 2 * (t['Glimit'] + t['Jlimit'] - t['G'] - t['J'])))
    print('  the last search twice, at its limit %.0f; a rerun of M %.0f' % (2 * t['Jlimit'], 2 * t['M']))
    print('  with a third lane, n = %d  %.0f' % (n3, work(n3) + part(n3) + t['M'] + t['O']))
    print('  more RAM than S-: %d bytes' % t['ram'])
    print('  one of the %d searches fails with probability 2^%.1f' % (t['searches'], t['fail']), flush=True)


report(0, 3, 4)
report(1, 1, 2)
