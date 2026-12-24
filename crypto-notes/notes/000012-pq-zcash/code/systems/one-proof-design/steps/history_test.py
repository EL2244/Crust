#!/usr/bin/env python3
"""history_test.py DIR: tests covers and history proofs on the registry in DIR (with small.batch), in DIR/history-test."""
import os, subprocess, sys
from history import *
from close import close
from options import HISTORY, blocks, variant
import registry

os.chdir(sys.argv[1])
conf = {**registry.read(HERE + '/shapes.txt'), 'cover': (3, 0, '10')}
variant('history-test', conf)
bl = blocks(5)
zero, junk = bytes(32), os.urandom(32)


def tried(f):
    try:
        return f()[0]
    except Refused:
        return 'refused by the prover'


P = Provers()
c, heads = cover(P, bl), [(i, b[:160]) for i, b in bl]
print('cover of 5 blocks in 8 runs: accepted, flips accepted of 50:', *read_cover(P, heads, c, 50)[::3])
print('cover read with an item added:', read_cover(P, [(bl[0][0] + junk, heads[0][1])] + heads[1:], c)[0])
print('cover read with two blocks swapped:', read_cover(P, [heads[1], heads[0]] + heads[2:], c)[0])
print('cover over a block proof for another list:', tried(lambda: read_cover(P, heads, cover(P, [(bl[1][0], bl[0][1])] + bl[1:]))))
P.stop()


def run(name, n, f):
    """f on the true programs, then with check n deleted"""
    out = []
    for d in (None, n):
        if d:
            os.environ['DEL'] = '99'   # admits programs with a deleted check
        setup(HISTORY, '-hooks' * bool(d), {k: {'DEL': str(d)} for k in ('link', 'history') if d})
        P = Provers('-hooks' * bool(d))
        H = History(P)
        st = [(i, H.stub(i, b)) for i, b in bl]
        ds = [zero]
        for i, t in st:
            ds.append(H.extend(ds[-1], i, t))
        out.append(tried(lambda: f(P, H, st, ds, d)))
        H.stop(), P.stop()
        os.environ.pop('DEL', 0)
        if not n:
            break
    print(f'{name}: {out[0]}' + (f'; with the check deleted: {out[1]}' if n else ''), flush=True)
    assert out == [True] or out[0] is not True and out[1] is True


def honest(P, H, st, ds, d):
    a, b, c = H.link(ds[0], bl[:2]), H.link(ds[2], bl[2:4]), H.link(ds[4], bl[4:])
    m = H.merge(H.merge(a, b), c)
    print('history of 5 blocks: accepted, flips accepted of 50:', *H.read(zero, st, m, 50)[::3])
    print('the other order of merges:', H.read(zero, st, H.merge(a, H.merge(b, c)))[0])
    print('read with a block left out:', H.read(zero, st[:2] + st[3:], m)[0])
    print('read with an item added:', H.read(zero, [(st[0][0] + junk, st[0][1])] + st[1:], m)[0])
    print('read with another transcript state:', H.read(zero, [(st[0][0], st[0][1][:160] + junk)] + st[1:], m)[0])
    print('ranges that do not meet:', H.read(zero, st, H.merge(a, c))[0])
    print('depth above the number of blocks:', H.read(zero, st, H.merge(H.merge(a, b), c, 6))[0])
    assert H.read(zero, st, m)[0] and not H.read(zero, st[:2] + st[3:], m)[0]
    print('a link given as a history proof:', tried(lambda: H.read(zero, st[:4], H.merge(('history', a[1]), b))))
    return H.read(zero, st[:2], a)


def raw_link(P, H, runs):   # runs: (start, block, words that a deleted check leaves free)
    one = (1).to_bytes(16, 'little')
    return 'link', P.prove('link', [H.fd + bytes(16) + d + one + statement(*b) + b[1][160:] + x for d, b, x in runs])


def gap(P, H, st, ds, d):   # block 1 is never proved
    return H.read(zero, st, H.merge(raw_link(P, H, [(ds[0], bl[0], b''), (ds[2], bl[2], b'')]), H.link(ds[3], bl[3:])))


def level(P, H, st, ds, d):
    a, b = H.link(ds[0], bl[:2]), H.link(ds[2], bl[2:4])
    return H.read(zero, st, H.merge(H.merge(a, b, 3), ('link', H.link(ds[4], bl[4:])[1]), 3))


def other_list(P, H, st, ds, d):   # the digest names a list that the block proof does not prove
    fake = (bl[0][0] + junk, st[0][1])
    free = [dig(statement(*x), TREE['block'][1]) * bool(d) for x in (fake, st[1])]
    return H.read(zero, [fake, st[1]], raw_link(P, H, [(zero, bl[0], free[0]), (H.extend(zero, *fake), bl[1], free[1])]))


def other_state(P, H, st, ds, d):
    fake = (st[0][0], st[0][1][:160] + junk)
    free = [x[1][160:] * bool(d) for x in (fake, st[1])]
    return H.read(zero, [fake, st[1]], raw_link(P, H, [(zero, bl[0], free[0]), (H.extend(zero, *fake), bl[1], free[1])]))


word = lambda x: x.to_bytes(16, 'little')


def raw_merge(P, H, depth, runs):   # runs: selectors and child, less the digest that the statements share
    return 'history', P.prove('history', [H.fd + word(depth) + x for x in runs])


def no_format(P, H, st, ds, d):   # both selectors are zero, and the children prove nothing
    open('i', 'wb').write(b''.join(H.fd + word(0) + ds[k] + ds[k + 1] for k in (0, 1)))
    subprocess.run([HERE + '/bin/step-hooks', 'link.fm'], input='p i o\n', text=True, capture_output=True,
                   env={**os.environ, 'EMPTY': 'history.pg'}, check=True)
    b = H.link(ds[2], bl[2:4])
    return H.read(zero, st[:4], raw_merge(P, H, 1, [word(0) + word(0) + open('o', 'rb').read()[32:], word(1) + word(0) + b[1][32:]]))


def long_depth(P, H, st, ds, d):
    a = P.prove('link', [H.fd + word(1 << 32) + ds[k] + word(1) + statement(*bl[k]) + bl[k][1][160:] for k in (0, 1)])
    return H.read(zero, st[:4], H.merge(('link', a), H.link(ds[2], bl[2:4]), 1))


def other_digest(P, H, st, ds, d):   # the children name another format for the proofs below them
    fd, H.fd = H.fd, junk
    a, b = H.link(ds[0], bl[:2]), H.link(ds[2], bl[2:4])
    H.fd = fd
    return H.read(zero, st[:4], raw_merge(P, H, 1, [word(1) + word(0) + x[1][32 * (not d):] for x in (a, b)]))


run('a link read alone', 0, honest)
run('a gap inside a child', 75, gap)
run('a depth that does not fall', 71, level)
run('a link to another list', 72, other_list)
run('a link to another transcript state', 73, other_state)
run('a child of no format', 68, no_format)
run('a depth of 33 bits', 70, long_depth)
run('children that name another format', 74, other_digest)
