#!/usr/bin/env python3
"""options.py DIR [runs]: sizes and times of the cover, the history proof and three variants of the block proof.

DIR holds small.kf, large.kf, their verifier program and small.batch. Each variant is compiled in a folder of its own.
Times are medians of processor milliseconds in warm provers."""
import os, statistics, sys
import registry, shapes
from close import Provers, close, processor
from history import HERE, History, cover, read_cover, setup, statement
HISTORY = '(1,128,21,13)(4,7,21,13)'
PINNED = '(1,256,24,15)(5,10,22,215)'
WRAPS = '(1,256,24,15)(4,8,22,15)', '(1,256,24,15)(5,10,22,215)', '(1,1024,27,17)(5,10,22,215)', '(1,2048,26,17)(5,12,24,217)'
TOP = os.getcwd()


def variant(name, conf, extra=4):
    """compiles a registry in the folder name, beside links to the batches' files, and moves there"""
    global TOP
    TOP = TOP if os.path.basename(os.getcwd()) in made else os.getcwd()
    made.add(name)
    os.makedirs(f'{TOP}/{name}', exist_ok=True)
    os.chdir(f'{TOP}/{name}')
    prog = open(TOP + '/small.kf', 'rb').read()
    for f in os.listdir(TOP):
        if not os.path.lexists(f) and (f.endswith(('.kf', '.batch')) or f.split('.')[0].encode() + b'\0' in prog):
            os.symlink(f'{TOP}/{f}', f)
    shapes.EXTRA = extra
    return registry.build(conf, quiet=True)


made = set()


def blocks(n, P=None):
    """n block proofs over one batch, for lists of 1 to n items"""
    Q = P or Provers()
    s = open('small.batch', 'rb').read()
    out = [(s[:32 * k], close(Q, [('small', [s])], s[:32 * k])) for k in range(1, n + 1)]
    P or Q.stop()
    return out


def timed(P, f, runs):
    """the result of f, and the median time of each format over the runs after the first"""
    t = []
    for _ in range(runs + 1):
        P.ms = {}
        r = f()
        t.append(dict(P.ms, all=sum(P.ms.values())))
    return r, {k: statistics.median(x[k] for x in t[1:]) for k in t[0]}


def closes(name, runs):
    P, s = Provers(), open('small.batch', 'rb').read()
    items = s[:32 * P.slots['small']] * 4
    b, t = timed(P, lambda: close(P, [('small', [s] * 4)], items), runs)
    c = [P.validate(items, b) for _ in range(9)]
    print(f'{name}: block proof {len(b)} bytes, accepted {c[0][0]}; close over 4 small batches {t["all"]:.0f} ms, '
          f'its block proof {t["block"]:.0f} ms, validation {statistics.median(x[1] for x in c):.1f} ms', flush=True)
    return P


if __name__ == '__main__':
    os.chdir(sys.argv[1])
    os.environ['OMP_NUM_THREADS'] = '1'
    runs = int(sys.argv[2]) if sys.argv[2:] else 3
    conf = registry.read(HERE + '/shapes.txt')
    variant('base', conf)
    P = closes('as chosen', runs)
    bl = blocks(8, P)
    P.stop()
    c, t = timed(P, lambda: cover(P, bl), runs)
    r = [read_cover(P, [(i, b[:160]) for i, b in bl], c) for _ in range(9)]
    print(f'cover of {1 << P.g["cover"]}: {len(c)} bytes, accepted {r[0][0]}; {t["all"]:.0f} ms, check {statistics.median(x[1] for x in r):.1f} ms; '
          f'with 160 bytes for each of 455 proofs, {(len(c) + 160 * 455) / 448:.0f} bytes a block over 448 blocks', flush=True)
    P.stop()
    setup(HISTORY)
    H, d = History(P), bytes(32)
    st = [(i, H.stub(i, b)) for i, b in bl[:4]]
    a, t = timed(P, lambda: H.link(d, bl[:2]), runs)
    b = H.link(H.extend(H.extend(d, *st[0]), *st[1]), bl[2:4])
    m, u = timed(P, lambda: H.merge(a, b), runs)
    r = [H.read(d, st, m) for _ in range(9)]
    print(f'history proof: {len(m[1]) - 128} bytes with its depth and middle digest, accepted {r[0][0]}; link over two blocks '
          f'{t["all"]:.0f} ms, merge {u["all"]:.0f} ms, check {statistics.median(x[1] for x in r):.1f} ms', flush=True)
    H.stop(), P.stop()
    for w in WRAPS:
        variant('wrap', {**conf, 'cover': (0, 1, w)})
        P = Provers()
        bl = blocks(1, P)
        c, t = timed(P, lambda: cover(P, bl), runs)
        r = [read_cover(P, [(i, b[:160]) for i, b in bl], c) for _ in range(9)]
        print(f'unmasked wrap, {w}: {len(c) + 160} bytes with the 160 of the statement, accepted {r[0][0]}; {t["all"]:.0f} ms, '
              f'check {statistics.median(x[1] for x in r):.1f} ms', flush=True)
        P.stop()
    variant('pinned', {**conf, 'block': (0, 1, PINNED)})
    closes('pinned last level', runs).stop()
    variant('errors136', registry.read(HERE + '/shapes136.txt'), 8)
    closes('round errors of 2^-136 in the steps', runs).stop()
    print('one core of', processor())
