# One frame, three kinds of child: honest slots, edits, and controls in which one equation is left out.
# A line is marked UNSOUND if all equations hold and the matrix is not valid. Only the controls should be.
import copy
from multiprocessing import Pool
from frame import *

KINDS = {
    'two slots': dict(type=1, c=2, J=27, k=1621, ell=20480, t=32, r=135, sub=40, depth=(9,) * 8, logn=6, loglist=6),
    'one slot, salted': dict(
        type=2,
        c=1,
        J=16,
        k=1640,
        ell=65280,
        t=21,
        r=199,
        sub=32,
        depth=(9, 8, 8, 7, 9, 6, 5, 9),
        logn=5,
        loglist=4,
        salted=True,
    ),
    'empty': dict(type=0),
}
flip = lambda b, i: b[:i] + bytes([b[i] ^ 1]) + b[i + 1 :]
base = {}
for name, p in KINDS.items():
    s = Row(**p)
    b = None if s.empty else make(s)
    z, loc, bits = local(s, b)
    F, n = forms(s)
    assert n <= POOL
    base[name] = s, b, z, loc, bits, F, lay(s, b, z, loc, bits, mask=R.getrandbits(256))
    print(
        name,
        ': calls of Check',
        getattr(s, 'check_calls', 0),
        ', calls used',
        s.used,
        'of',
        64 * J,
        ', equations F5 used',
        n,
        'of',
        POOL,
        ', terms',
        sum(map(len, F.values())),
        flush=True,
    )


def run(case):
    name, kind, *a = case
    s, b, z, loc, bits, F, (calls, wide) = base[name]
    R.seed(repr(case))
    drop = ()
    calls, wide = [list(c) for c in calls], [list(w) for w in wide]
    # one bit of one row
    if kind == 'bit':
        calls[a[0] if isinstance(a[0], int) else s.at[a[0]]][a[1]] ^= 1 << a[2]
    if kind == 'wide':
        wide[a[0]][a[1]] ^= 32
    if kind == 'port':
        z = list(z)
        z[a[0]] ^= 1
        calls, wide = lay(s, b, z, loc, bits)
    if kind == 'local':
        loc = list(loc)
        loc[a[0]] = flip(loc[a[0]], a[1])
        z = ints(H(loc[0], PHI)) + z[4:] if s.empty else z
        calls, wide = lay(s, b, z, loc, bits)
    # rooted: the roots are made anew, so only the checks of the proof can object
    if kind in ('message', 'rooted'):
        b = copy.deepcopy(b)
        b['ms'][a[0]] = flip(b['ms'][a[0]], a[1])
        if kind == 'rooted':
            s = copy.copy(s)
            reroot(s, b)
            F = forms(s)[0]
        calls, wide = lay(s, b, z, loc, bits)
    # a false table value under a root made for it; with a[0], the tie of that value is left out
    if kind == 'value':
        true = b['nv'][0]
        b = copy.deepcopy(b)
        b['nv'][0] ^= 1
        s = copy.copy(s)
        reroot(s, b)
        F = forms(s)[0]
        calls, wide = lay(s, b, z, loc, bits)
        wide[1][0] = true
        drop = (('F4', 1, 0),) * a[0]
    # a post at another place, a table value at another position; with a[1], the index is not tested
    if kind in ('move', 'point'):
        s = copy.copy(s)
        b = make(s, **{kind: a[0]})
        z, loc, bits = local(s, b)
        F = forms(s, drop=('place %d' % (a[0] + 1) if kind == 'move' else 'pointer %d' % (a[0] + 1),) * a[1])[0]
        calls, wide = lay(s, b, z, loc, bits)
    if kind == 'foreign':
        F = base[a[0]][5]
        s = base[a[0]][0]  # the forms of another entry of the list
    bad, why = broken(F, calls, wide, z, drop), invalid(s, calls, z)
    return case, bad, why, 'UNSOUND' if why and not bad else ''


T = []
for name, (s, *_) in base.items():
    T += [(name, 'none')] + [(name, 'foreign', o) for o in base if o != name]
    T += [(name, 'bit', n, i, e) for n in (0, 1, 2, 1727) for i, e in ((0, 5), (0, 300), (0, 1620), (2, 1601), (3, 77))]
    # fmt: off
    T += [(name, 'wide', i, e) for i, e in (
        (0, 0), (0, 1602), (0, 1604), (0, 1620), (1, 0), (1, 2), (1, 64), (1, 66), (1, 130), (1, 900),
    )]
    # fmt: on
    T += [(name, 'port', e) for e in (0, 4, 5, 9)] + [
        (name, 'local', 0, 0),
        (name, 'local', 0, 4),
        (name, 'local', 0, 70),
    ]
    if s.empty:
        continue
    # fmt: off
    keys = [
        ('m', 0), ('m', 6), ('col', 1), ('rt', (1, 0)), ('tr', (0, 0)), ('tr', (7, 8)), ('wr', 0), ('wr', 4),
        ('nr', (0, 0)), ('nr', (0, 3)), ('phi', 15),
    ]
    # fmt: on
    T += [(name, 'bit', k, 0, e) for k in keys + [('salt', 2)] * s.salted for e in (7, 1620)]
    T += [(name, 'message', i, 3) for i in range(8)] + [
        (name, 'rooted', i, o) for i in range(8) for o in (70, s.len[i] - 1) if o < s.len[i]
    ]
    T += [
        (name, 'rooted', 0, 16 * s.np),
        (name, 'rooted', 0, 16 * s.np + 1),
        (name, 'rooted', 2, 16 * 320),
        (name, 'rooted', 2, 16 * 390),
        (name, 'rooted', 2, 16 * 445),
        (name, 'rooted', 4, 16 * (s.m - 1)),
        (name, 'rooted', 6, 16 * 1610),
        (name, 'rooted', 6, 16 * 1620),
    ]
    T += [(name, k, i, d) for k, i in (('move', 2), ('point', 0)) for d in (0, 1)] + [
        (name, 'value', 0),
        (name, 'value', 1),
    ]
if __name__ == '__main__':
    with Pool(3) as p:
        out = p.map(run, T, 1)
    for r in out:
        print(r)
    print(
        'cases',
        len(out),
        ', all equations hold',
        sum(not r[1] for r in out),
        ', of these not valid',
        sum(bool(r[3]) for r in out),
    )
