#!/usr/bin/env python3
"""climb.py DIR ROUNDS SECONDS PIECE:PACE:WORKERS...: runs search on idle cores, and keeps the best order of each round
in DIR/PIECE.best, from which the next round starts."""
import glob, os, shutil, subprocess as sp, sys, time
D, rounds, seconds, jobs = sys.argv[1], int(sys.argv[2]), sys.argv[3], [a.split(':') for a in sys.argv[4:]]

def idle():
    def busy():
        return {l.split()[0][3:]: sum(map(int, l.split()[1:4] + l.split()[6:8])) for l in open('/proc/stat') if l[:3] == 'cpu'}
    a = busy()
    time.sleep(1)
    b = busy()
    files = glob.glob('/sys/devices/system/cpu/cpu[0-9]*/topology/thread_siblings_list')
    cores = {tuple(open(f).read().strip().replace('-', ',').split(',')) for f in files}
    return [c[0] for c in sorted(cores, key=lambda c: sum(b[x] - a[x] for x in c))]

def search(core, *words):
    return sp.Popen(['taskset', '-c', core, D + '/search', D, *words], stdout=sp.PIPE, text=True)

for r in range(rounds):
    cores, found = idle(), {}
    workers = [search(cores.pop(0), piece, pace, seconds, '%s/%s.%d' % (D, piece, k), '%s/%s.best' % (D, piece))
               for piece, pace, n in jobs for k in range(int(n))]
    for w in workers:
        w.wait()
    cores = idle()
    for piece, pace, n in jobs:
        found[piece] = search(cores.pop(0), piece, pace, '0', '-', *glob.glob('%s/%s.[0-9b]*' % (D, piece)))
    for piece, w in found.items():
        time_, best = min(w.communicate()[0].split('\n')[:-1]).split()
        if not best.endswith('.best'):
            shutil.copy(best, '%s/%s.best' % (D, piece))
        print(r, piece, time_, flush=True)
