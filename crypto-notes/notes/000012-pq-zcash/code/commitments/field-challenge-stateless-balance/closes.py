#!/usr/bin/env python3
"""Honest and altered closes for the seven sets. Usage: closes.py, or closes.py time [SET]."""
import copy
import sys
import time
from multiprocessing import Pool

import numpy as np

from party import balance, others, roster, session
from scheme import Scheme
from sets import SETS

RUNS = {'2': 40, '3': 40, '5': 40, '8': 20, '16': 10, '2 assets': 40, '5 assets': 40}


def alterations(p, close, r):
    """Copies of a close with one field changed: the balance, the message, and each kind of row, word and proof."""
    k = len(close['R'])
    i = r % k

    def changed(edit):
        c = copy.deepcopy(close)
        edit(c, c['parts'][i])
        return c

    def bump_row(rows, row, y):
        rows[row, r % p.d] = (rows[row, r % p.d] + 1) % p.types[y].D

    def bump(words, at):
        words[at] = words[at] + 1

    def flip(part):
        code = bytearray(part['proof'])
        code[(97 * r) % (len(code) - 64)] ^= 1
        part['proof'] = bytes(code)

    V, mode, part = close['V'], p.mode(k), close['parts'][i]
    if p.assets:
        yield changed(lambda c, y: c.update(V=[(a, x + (a == V[0][0])) for a, x in V]))
        yield changed(lambda c, y: c.update(V=[(a + 7 * (a == V[-1][0]), x) for a, x in V]))
    else:
        yield changed(lambda c, y: c.update(V=V + 1))
    yield changed(lambda c, y: c.update(msg='other'))
    yield changed(lambda c, y: flip(y))
    yield changed(lambda c, y: bump(c['tags'], i))
    for at in range(mode.pair, 3):
        yield changed(lambda c, y: bump(c['edges'][0, 1], at))
    yield changed(lambda c, y: bump_row(y['rows'][0], 0, p.layout(mode, i)[0][0]))
    for name in 'ties', 'Z', 'sent':
        for at in range(len(part[name])):
            yield changed(lambda c, y: bump(y[name], at))
    if mode.ties:
        yield changed(lambda c, y: bump_row(y['rows'][0], -1, 'pad'))
    if len(part['late']):
        yield changed(lambda c, y: bump_row(y['late'], -1, 'pad'))
        yield changed(lambda c, y: y.update(nonce='other'))


def run(job):
    name, k, r = job
    p = Scheme(name)
    log = dict(M=[], passes=0, kept=0, clips=0)
    parties = roster(p, k, r)
    close = session(p, parties, balance(parties), 'message', log=log).close
    altered = [p.ver(c) for c in alterations(p, close, r)]
    return dict(log, honest=p.ver(close), altered=sum(altered), tried=len(altered), M=max(log['M']),
                variable=p.size(close, False) / k, fixed=p.size(close, True) / k,
                codes=[len(y['proof'].rstrip(b'\0')) for y in close['parts']])


def report(pool, name):
    K, n = SETS[name]['K'], RUNS[name]
    full = pool.map(run, [(name, K, r) for r in range(n)], 1)
    small = pool.map(run, [(name, k, k) for k in range(2, K)], 1)
    total = lambda key, runs=full: sum(y[key] for y in runs)
    print('set %s, k = %d: honest %d of %d, altered %d of %d' % (name, K, total('honest'), n, total('altered'),
                                                                total('tried')))
    print('  passes %d (%.1f a proof), kept %.4f, pass rate of the norm and length tests %.2f, clips %d, max M(S) %.2f'
          % (total('passes'), total('passes') / (n * K), total('kept') / total('passes'), n * K / total('kept'),
             total('clips'), max(y['M'] for y in full)))
    print('  bytes a party %.0f variable (deviation %.0f), %.0f fixed' % (
        total('variable') / n, np.std(sum((y['codes'] for y in full), [])), full[0]['fixed']))
    if small:
        print('  one close at each smaller k: honest %d of %d, altered %d of %d, passes %d, clips %d, fixed bytes %s'
              % (total('honest', small), K - 2, total('altered', small), total('tried', small),
                 total('passes', small), total('clips', small), ' '.join('%.0f' % y['fixed'] for y in small)))
    sys.stdout.flush()
    return full + small


def timed(name, answers=320):
    """Processor time of an answer, and of decoding and verifying a close, per party."""
    p = Scheme(name)
    k, spent, log = p.K, 0, dict(M=[], passes=0, kept=0, clips=0)
    rosters = -(-answers // k)
    for r in range(rosters):
        parties = roster(p, k, ['time', r])
        V, R, pks = balance(parties), [a.adv for a in parties], [a.pk for a in parties]
        posts = [a.posts(R, pks, V) for a in parties]
        start = time.process_time()
        for i, a in enumerate(parties):
            a.resp(R, pks, V, 'message', {j: posts[j][i] for j in others(k, i)}, log=log)
        spent += time.process_time() - start
    close = session(p, parties, V, 'message').close
    start = time.process_time()
    assert all(p.ver(close) for _ in range(20))
    print('set %s: answer %.0f ms (%.1f passes, %.1f ms a pass), decode and verify %.1f ms a party' % (
        name, 1e3 * spent / (rosters * k), log['passes'] / (rosters * k), 1e3 * spent / log['passes'],
        50 * (time.process_time() - start) / k), flush=True)


if __name__ == '__main__':
    if sys.argv[1:]:
        for name in sys.argv[2:] or SETS:
            timed(name)
    else:
        with Pool() as pool:
            runs = sum((report(pool, name) for name in SETS), [])
        print('all: honest %d of %d, altered %d of %d, passes %d, clips %d' % (
            sum(y['honest'] for y in runs), len(runs), *(sum(y[key] for y in runs)
                                                         for key in ('altered', 'tried', 'passes', 'clips'))))
