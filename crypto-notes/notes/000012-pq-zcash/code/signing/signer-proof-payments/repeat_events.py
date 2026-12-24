# Product of a single device and a second kind of account under the same moves; finds the shortest move list whose shown
# patterns differ.
# Usage: repeat_events.py [KIND OPTION FORMS [CAP]]; KIND list, drawS, drawT, drawP (drawn at the proof); OPTION x (disk
# rollback), ram (memory images), upd (update).
import collections


# s = disk (reply, draw, side, last (fee, obj)), cache, held ; g = (fee, bh, fresh)
def step(kind, s, mv, g):
    (sg, dw, sd, lo), ca, h = s
    fee, bh, n = g
    ca = dict(ca)
    out = None
    # drawS: draw saved with the last reply
    if mv == 'reply' and sg is None:
        sg = n
        dw = n if kind == 'drawS' else dw
    if mv == 'make' and sg is not None and h is None:
        # drawT: draw saved before the proof
        if kind == 'drawT' and dw is None:
            dw = n + 2
        ob = lo[1] if lo and lo[0] == fee else ca.setdefault(fee, n + 1)
        h = (
            fee,
            ob,
            (
                sd
                if sd is not None
                else (
                    ('r', sg)
                    if kind == 'single'
                    else ('d', sg, bh) if kind == 'list' else ('d', n + 2 if kind == 'drawP' else dw, bh)
                )
            ),
        )
    if mv == 'fire' and h and h[0] == fee:
        out = h
        sd, lo, h = h[2], h[:2], None
    return ((sg, dw, sd, lo), tuple(sorted(ca.items())), h), out


def early(kind, s, fee, n):
    return (s[0], tuple(sorted({fee: n, **dict(s[1])}.items())), s[2]) if kind == 'single' else s


pat = lambda r: tuple((x[0], [y[1] for y in r].index(x[1]), [y[2] for y in r].index(x[2])) for x in r)


def run(kb, opt, nf=3):
    z = ((None,) * 4, (), None)
    s0 = (early('single', z, 0, 0), z, (), (), (), 0, 0)
    q = collections.deque([(s0, ())])
    seen, cut = set(), False
    while q:
        (a, b, sn, ra, rb, fee, bh), tr = q.popleft()
        n = 10 + 4 * len(tr)
        o = []
        for mv in ('reply', 'make', 'fire'):
            (x, p), (y, r) = step('single', a, mv, (fee, bh, n)), step(kb, b, mv, (fee, bh, n))
            if len(ra) < nf or not p:
                o.append((mv, (x, y, sn, ra + (p,) * bool(p), rb + (r,) * bool(r), fee, bh)))
        if len(sn) < nf - 1:
            o.append(('snap', (a, b, sn + ((a, b, fee),), ra, rb, fee, bh)))
        for i, (x, y, f) in enumerate(sn + ((a, b, fee),)):
            for live in (0, 1):
                o.append(
                    (
                        'load%d%s' % (i, '+prover' * live),
                        (
                            early('single', (x[0], a[1] * live, None), f, n),
                            (y[0], b[1] * live, None),
                            sn,
                            ra,
                            rb,
                            f,
                            bh,
                        ),
                    )
                )
            if 'ram' in opt and i < len(sn):
                o.append(('image%d' % i, (x, y, sn, ra, rb, f, bh)))
        if fee < 1 and a[0][3]:
            o.append(('bump', ((a[0], a[1], None), (b[0], b[1], None), sn, ra, rb, 1, bh)))
        if 'upd' in opt and bh < 1:
            o.append(('update', (a, b, sn, ra, rb, fee, 1)))
        for mv, x in o:
            if pat(x[3]) != pat(x[4]):
                return 'DIFFER', tr + (mv,), pat(x[3]), pat(x[4])
            m = {}
            f = lambda v: (
                tuple(map(f, v))
                if type(v) == tuple
                else m.setdefault(v, 10 + len(m)) if type(v) == int and v >= 10 else v
            )
            k = f(x)
            if k not in seen and len(seen) >= CAP:
                cut = True
            elif k not in seen:
                seen.add(k)
                q.append((x, tr + (mv,)))
    return 'cut, equal so far' if cut else 'equal by move', len(seen)


import sys

CAP = int(sys.argv[4]) if len(sys.argv) > 4 else 250000
for k, o, n in (
    [sys.argv[1:4]]
    if len(sys.argv) > 3
    else [x.split() for x in ('list x 2', 'drawS x 2', 'list ram 2', 'list upd 2', 'drawP x 2', 'drawT x 2')]
):
    print(k, o, n, *run(k, o, int(n)), flush=True)
