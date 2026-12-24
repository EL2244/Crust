# The signer on the Cortex-M4 emulator: replies against the reference code, millions of cycles, memory, and single bit
# flips against two passes.
# emulate.py [flips]   (the reference's vectors and matrices are written to build/ first)
import os, sys, random, collections, subprocess as sp, numpy as np
from multiprocessing import Pool

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '../../../shared/device-kit')
from kit import *
from faults import *

PROCS = int(os.environ.get('PROCS', 4))
N = 400


def ref(out, *a):
    if not os.path.exists(out):
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'wb').write(
            sp.check_output(
                ['cargo', 'run', '-q', '--release', '--manifest-path', '../reference/Cargo.toml', '--', *map(str, a)]
            )
        )
    return out


V = [l.split() for l in open(ref('build/v/vectors.txt', 'vectors', N))]


def image(s, o, more=''):
    d = os.path.dirname(ref('build/m%d-%d/matrix.h' % (s, o[0]), 'matrix', s, o[0]))
    return link(
        'build/%d-%s.elf' % (s, ''.join(map(str, o))),
        ['m4.c', KIT + '/shake.c', KIT + '/ntt_asm.s'],
        '-O2 -I%s -DAHDR=\\"matrix.h\\" -DSET=%d -DSH=1 -DAFL=%d -DWB=%d -DROW=%d -DSR=%d -DPASSES=%d -DACHK=%d %s'
        % (d, s, *o, more),
    )


request = lambda v: bytes.fromhex(v[1]).ljust(96, b'\0') + bytes.fromhex(v[2])


def one(j):
    e, v = j
    u = em.run(e, request(v))
    w = bytes.fromhex(v[4])
    return u['out'][: len(w)] == w, u['marks'][-1][1] / 1e6, int(v[3]), u['flash'], u['ram'] + u['stack']


def cycles():
    P = Pool(PROCS)
    print(
        'set AFL WB ROW SR PASSES ACHK: equal, cycles at the mean number of trials (5.85 or 8.3) and at the 99th percentile, flash, RAM'
    )
    for s, mean in ((87, 5.85), (65, 8.3)):
        for o in (
            (3, 4, 0, 0, 1, 0),
            (4, 4, 1, 0, 1, 0),
            (3, 3, 0, 1, 1, 0),
            (3, 4, 0, 0, 2, 1),
            (3, 3, 0, 1, 2, 1),
            (0, 3, 0, 1, 2, 0),
        ):
            e = image(s, o)
            R = P.map(one, [(e, v) for v in V if int(v[0]) == s][:60])
            b, a = np.polyfit([x[2] for x in R], [x[1] for x in R], 1)
            p = np.ceil(np.log(0.01) / np.log(1 - 1 / mean))
            print(
                s,
                *o,
                ': %d/%d, %.1f, %.1f, %d, %d'
                % (sum(x[0] for x in R), len(R), a + b * mean, a + b * p, R[0][3], max(x[4] for x in R)),
                flush=True,
            )


def flips(n=2000):
    """One bit of a register, or of the RAM in use, is flipped at a uniform instant of the run."""
    for s in (87, 65):
        for o in ((3, 3, 0, 1, 1, 0), (3, 3, 0, 1, 2, 1)):
            e = image(s, o, '-mllvm -ifcvt-limit=0')
            v = next(v for v in V if int(v[0]) == s and int(v[3]) == 4)
            u = em.run(e, request(v))
            w = bytes.fromhex(v[4])
            t = Target(e, request(v), slack=6, procs=PROCS)
            R = random.Random(s)
            S = [x for x in t.sites if x[0] == 1]
            W = [x[2] for x in S]
            when = lambda: (lambda x: (x[0], x[1], R.randrange(1, x[2] + 1)))(R.choices(S, W)[0])
            cell = lambda: (lambda a: 0x20000000 + a if a < u['ram'] else 0x20040000 - u['stack'] + a - u['ram'])(
                R.randrange(u['ram'] + u['stack'])
            )
            # by the bytes sent
            kind = lambda r: (
                'same'
                if r['out'] == w
                else (
                    'wrong reply'
                    if not w.startswith(r['out'])
                    else 'trap or hang' if r['status'] else 'cut short' if r['out'] else 'refused'
                )
            )
            for name, J in (
                ('register', [job(reg(*when(), R.randrange(13), 1 << R.randrange(32))) for _ in range(n)]),
                ('RAM', [job(mem(*when(), cell(), 1 << R.randrange(8))) for _ in range(n)]),
            ):
                K = list(map(kind, t.run(J)))
                where = collections.Counter(
                    'session' if f[4] < 0x20010000 else 'stack'
                    for f in (j['f'][0] for j, k in zip(J, K) if k == 'wrong reply')
                    if f[0] == 3
                )
                print(
                    'set',
                    s,
                    'passes',
                    o[4],
                    n,
                    name,
                    'flips:',
                    dict(sorted(collections.Counter(K).items())),
                    dict(where) or '',
                    flush=True,
                )
            t.close()


if __name__ == '__main__':
    flips() if sys.argv[1:] else cycles()
