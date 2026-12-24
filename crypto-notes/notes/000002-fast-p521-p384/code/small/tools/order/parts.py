#!/usr/bin/env python3
"""parts.py DIR ROUNDS SECONDS PIECE PACE PARTS: as climb.py, but each worker takes a part of the order, and the parts are joined."""
import os, random, subprocess as sp, sys
D, turns, span, piece, pace, parts = sys.argv[1:]
sys.argv = ['', D, '0', '0']
exec(open(os.path.dirname(__file__) + '/climb.py').read())
rounds, seconds, parts, best = int(turns), span, int(parts), '%s/%s.best' % (D, piece)
def read(f): return [y for x in map(int, open(f).read().split()[1:]) for y in ([x] if x >= 0 else [-1] * (-x // 8))]
def write(f, o):
    out = []
    for x in o:
        if x < 0 and out and out[-1] < 0: out[-1] -= 8
        else: out.append(x if x >= 0 else -8)
    open(f, 'w').write(piece + ' ' + ' '.join(map(str, out)) + '\n')
for r in range(rounds):
    o, cores = read(best), idle()
    shift = random.random() - .5
    cut = [0] + [int(len(o) * (k + shift) / parts) for k in range(1, parts)] + [len(o)]
    ws = [sp.Popen(['taskset', '-c', cores[k], D + '/search', D, piece, pace, seconds, '%s/%s.p%d' % (D, piece, k), best],
                   env=dict(os.environ, HEAD=str(cut[k]), TAIL=str(len(o) - cut[k + 1]))) for k in range(parts)]
    [w.wait() for w in ws]
    joined = []
    for k in range(parts):
        x = read('%s/%s.p%d' % (D, piece, k))
        joined += x[cut[k]:len(x) - len(o) + cut[k + 1]]
    write('%s/%s.pj' % (D, piece), joined)
    files = ['%s/%s.p%s' % (D, piece, k) for k in list(range(parts)) + ['j']] + [best]
    t, f = min(search(idle()[0], piece, pace, '0', '-', *files).communicate()[0].split('\n')[:-1]).split()
    if f != best: shutil.copy(f, best)
    print(r, piece, t, f[-2:], flush=True)
