#!/usr/bin/env python3
"""controls.py RELEASE EMIT DIR : alters the circuit files in DIR, one fault at a time, and runs the part of Cfg.relY that should refuse it.
RELEASE is the compiled Release.lean, and EMIT the compiler of ../../../shared/wallet-proof, which writes fresh advice where a program changes."""
import os, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import build
from files import *
release, emit, base = map(os.path.abspath, sys.argv[1:4])
read = lambda d, n: open(d + '/' + n, 'rb').read()


def make(d):
    extra = {a + '.' + b: read(d, a + '.' + c) for a in 'VS' for b, c in (('circuit', 'circ'), ('expanded', 'exp'))}
    return build.image(read(d, 'V.prog'), read(d, 'S.prog'), extra, [list(map(int, read(d, a + '.shape').split(b','))) for a in 'VS'])


def put(m, i, b):                        # the image with section i replaced
    h, sec = sections(m)
    sec[i], h[24 + i] = b, len(b)
    return np.array(h, '<u8').tobytes() + b''.join(s + bytes(-len(s) % 64) for s in sec)


def number(i, j):                        # lowers number j of format i by one
    def f(d, m):
        u = np.frombuffer(sections(m)[1][0], '<u4').copy()
        u[60 * i + j] -= 1
        return put(m, 0, u.tobytes())
    return f


def constraints(change):                 # changes the slot program's zero tests, and makes the schedule afresh
    def f(d, m):
        U = Program(sections(m)[1][4])
        U.az = change(U.az)
        return put(put(m, 4, U.bytes()), 5, build.schedule(U))
    return f


def unopened(d, m):                      # the first factor of stage 3 loses its first product
    head, order, st = read_schedule(sections(m)[1][5])
    st[3][2:] = [[0] + [x - 1 for x in st[3][2][1:]], st[3][3][1:], st[3][4][1:]]
    return put(m, 5, np.array(head + sum(([len(a)] + a for a in [order] + sum(st, [])), []), '<u4').tobytes())


def emitted(x, skip=None, word=None):    # compiles a verifier afresh, with a check left out or a coefficient of the circuit changed
    def f(d, m):
        if word:
            c = np.frombuffer(read(d, x + '.circ'), '<u8').copy()
            c[word(c)] ^= 2
            os.remove(d + '/' + x + '.circ'), open(d + '/' + x + '.circ', 'wb').write(c.tobytes())
        out = [x + '.prog', x + '.exp', 'adv.%s.leaf' % x]
        [os.remove(d + '/' + n) for n in out]
        sp.run([emit, x + '.circ', read(d, x + '.shape').decode().strip()] + out + [skip] * bool(skip), cwd=d, check=True, stdout=sp.DEVNULL, env=dict(os.environ, HINTS='761'))
        return make(d)
    return f


def untied(d, m):                        # P_V loses the lane constraint that fixes the capacity of its last call
    V = Program(read(d, 'V.prog'))
    V.fx = V.fx[:-1]
    os.remove(d + '/V.prog'), open(d + '/V.prog', 'wb').write(V.bytes())
    return make(d)


def margin(d, m):
    return m[:400] + (7).to_bytes(8, 'little') + m[408:]


CONTROLS = [('no fault', 'lift format1 format9 disjSeal margins V.c3 checkS', lambda d, m: m),
            ('32 slots: one grinding bit less at the first points', 'format1', number(1, 15)),
            ('32 slots: one grinding bit less at the first folds', 'format1', number(1, 16)),
            ('1,024 slots: one column less at level 0', 'format9', number(9, 14)),
            ('1,024 slots: one column less at the last level', 'format9', number(9, 38)),
            ('1,024 slots: one pair of seeds less', 'format9', number(9, 42)),
            ('a product is never opened', 'format1', unopened),
            ('the bound is not tied to its public word', 'lift', constraints(lambda a: np.delete(a, -3))),
            ('the last borrow is not tested', 'lift', constraints(lambda a: np.delete(a, -4))),
            ('half of the anchor is not looked up', 'lift', constraints(lambda a: a[:-1])),
            ('the slot program lacks a constraint of P_S', 'format1', constraints(lambda a: np.delete(a, -20))),
            ('the slot program has one constraint more', 'disjSeal', constraints(lambda a: np.append(a, a[-1] - 1))),
            ('P_V lacks a lane constraint', 'V.c3', untied),
            ('P_V does not test grinding', 'V.c2', emitted('V', skip='grinding')),
            ('the circuit of S has another coefficient', 'checkS', emitted('S', word=lambda c: 11 + int(c[8]))),
            ('wallet proofs with a margin of 7 bits', 'margins', margin)]


def run(c):
    with tempfile.TemporaryDirectory() as d:
        for n in os.listdir(base):
            if n != 'image':
                os.symlink(base + '/' + n, d + '/' + n)
        open(d + '/image', 'wb').write(c[2](d, read(base, 'image')))
        out = sp.run([release, 'image', '.'] + c[1].split(), cwd=d, capture_output=True, text=True).stdout
        return '%s -- %s' % (c[0], ', '.join(out.split('\n')[:-1]))


with ThreadPoolExecutor(4) as pool:
    print('\n'.join(pool.map(run, CONTROLS)))
