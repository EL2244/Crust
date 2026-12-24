#!/usr/bin/env python3
"""loading.py SEAL IMAGE LIST : alters the circuit files, one fault at a time, and shows whether each verifier loads them. SEAL is the compiled verifier."""
import os, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here + '/../circuit')
from files import *
seal, image, groups = sys.argv[1:4]
h0, sec0 = sections(open(image, 'rb').read())
P0 = Program(sec0[4])
head0, order0, st0 = read_schedule(sec0[5])
nc, nh, w0, terms, listed = P0.ncall, P0.nhint, P0.w, P0.lists(), set(order0)
first = lambda f: next(i for i in order0 if f(w0[i]))
view, pub = first(lambda w: w['t'] == 0), first(lambda w: w['t'] == 2)
sx, sl, sp_ = (first(lambda w: w['t'] == 1 and w[k] > 0) for k in ('nx', 'nl', 'np'))
idle = next(i for i in range(len(w0)) if i not in listed and w0[i]['t'] == 0)


def build(f):
    h, sec, P = list(h0), list(sec0), Program(sec0[4])
    head, order, st = read_schedule(sec0[5])
    fm, ad = np.frombuffer(sec[0], '<u4').copy(), np.frombuffer(sec[9], '<u8').copy()
    f(dict(h=h, P=P, head=head, order=order, st=st, fm=fm, ad=ad))
    sec[0], sec[9], sec[4] = fm.tobytes(), ad.tobytes(), P.bytes()
    sec[5] = np.array(head + sum(([len(a)] + a for a in [order] + sum(st, [])), []), '<u4').tobytes()
    h[24:43] = map(len, sec)
    return np.array(h, '<u8').tobytes() + b''.join(s + bytes(-len(s) % 64) for s in sec)


def put(where, i, x):                    # entry i of a part becomes x, or x(old)
    def f(d):
        a = where(d)
        a[i] = x(a[i]) if callable(x) else x
    return f


wire = lambda k: lambda d: d['P'].w[k]
part = lambda k: lambda d: getattr(d['P'], k)
less, more = (lambda x: x - 1), (lambda x: x + 1)
fmt = lambda j, x=less: put(lambda d: d['fm'], j, x)
adv = lambda j, x=less: put(lambda d: d['ad'], j, x)


plain = lambda s: P0.X[w0[s]['x0']:][:w0[s]['nx']].tolist()
multiples = lambda s: P0.L[w0[s]['l0']:][:w0[s]['nl'], 0].tolist()
only = lambda a, *b: min(t for t in set(a) & listed - set().union(*b) if w0[t]['t'] == 0)
uses = np.bincount(np.concatenate([P0.X, P0.L[:, 0], P0.P.flat]))
first_factors, second_factors = (sum((s[k] for s in st0), []) for k in (1, 3))
last_view = max(i for i in order0 if w0[i]['t'] == 0)


def late(named):                         # a sum is expanded just before the one sum that names it
    def f(d):
        a, s, t = next((a, s, t) for a, *_ in d['st'] for s in a for t in named(s) if uses[t] == 1 and t in a)
        a.remove(t), a.insert(a.index(s), t)
    return f


def early_factor(k):                     # a factor is expanded before its product is opened
    def f(d):
        for l in range(5, 0, -1):
            hi, lo = d['st'][l], d['st'][l - 1]
            named = {t for s in lo[0] for t in terms[s][0]} | set(hi[4 - k])
            for u in set(hi[k]) & set(lo[0]) - named:
                if all(u not in s[1] + s[3] for s in d['st'][:l]):
                    return lo[0].remove(u), hi[0].append(u)
    return f


def early_product(d):                    # a product is opened before its sum is expanded
    lo, hi = d['st'][1], d['st'][2]
    e = next(e for e in range(len(lo[1])) if lo[2][e + 1] == lo[2][e] + 1 and lo[4][lo[2][e]] in lo[0])
    j = lo[2][e]
    hi[1].append(lo[1].pop(e)), hi[3].append(lo[3].pop(j)), hi[4].append(lo[4].pop(j)), hi[2].append(len(hi[3]))
    lo[2][:] = lo[2][:e + 1] + [x - 1 for x in lo[2][e + 2:]]


def unopened(d):
    s = d['st'][3]
    s[2][1:], s[3][:], s[4][:] = [x - 1 for x in s[2][1:]], s[3][1:], s[4][1:]


def twice(d):                            # in stage 1, the product that the first verifier sorts last
    key = lambda s, u, w: np.array([s, min(u, w), max(u, w)], '<u4').tobytes()
    s, u, w = max(((t[4][j], u, t[3][j]) for t in st0[1:] for e, u in enumerate(t[1]) for j in range(t[2][e], t[2][e + 1])), key=lambda x: key(*x))
    t = next(t for t in d['st'] if s in t[4])
    t[1].append(u), t[3].append(w), t[4].append(s), t[2].append(len(t[3]))


def past(start, count, a):               # the sum whose terms end the array claims one term more
    return put(wire(count), first(lambda w: w['t'] == 1 and w[count] > 0 and w[start] + w[count] == len(a)), more)


def one_level(d):                        # with seeds enough to pass the test of a last level
    d['fm'][5], d['fm'][18] = 1, 401


def repeat(d):
    d['fm'][60:120], d['ad'][30:60] = d['fm'][:60], d['ad'][:30]


def pads(d):                             # idle factors and a larger cube
    for s in d['st'][1:]:
        s[1] += [view] * 20000
        s[2] += s[2][-1:] * 20000
    d['head'][1] = 6


FAULTS = [
    ('no fault', lambda d: None),
    ('another first word', put(lambda d: d['h'], 0, more)),
    ('18 sections', put(lambda d: d['h'], 3, less)),
    ('map 0 is not the identity', put(lambda d: d['P'].mp[3], 0, 1)),
    ('a wire of no known type', put(wire('t'), view, 4)),
    ('a constant out of range', put(wire('k'), sx, len(P0.kc))),
    ('a map out of range', put(wire('map'), view, len(P0.mp) // 128)),
    ('a public word out of range', put(wire('k'), pub, 12)),
    ('a coefficient out of range', put(lambda d: d['P'].L[int(w0[sl]['l0'])], 1, len(P0.kc))),
    ('a sum names a later wire', put(part('X'), int(w0[sx]['x0']), last_view)),
    ('a multiple names a later wire', put(lambda d: d['P'].L[int(w0[sl]['l0'])], 0, last_view)),
    ('a product names a later wire', put(lambda d: d['P'].P[int(w0[sp_]['p0'])], 0, sp_ + 1)),
    ('a sum reads past the wires', past('x0', 'nx', P0.X)),
    ('a sum reads past the multiples', past('l0', 'nl', P0.L)),
    ('a sum reads past the products', past('p0', 'np', P0.P)),
    ('the maps end in a part of a map', lambda d: setattr(d['P'], 'mp', np.concatenate([d['P'].mp, d['P'].mp[:1]]))),
    ('a view reads Out at a site of hints', put(lambda d: d['P'].w['ln'][view], 0, 50 * nc + 1)),
    ('a view reads the last lane of a site of hints', put(lambda d: d['P'].w['ln'][view], 0, 50 * nc + 48)),
    ('a view reads past the last hint', put(lambda d: d['P'].w['ln'][view], 0, 50 * (nc + nh // 12) + nh % 12 * 4)),
    ('a lane constraint reads Out at a site of hints', put(lambda d: d['P'].fx['ln'][-1], 5, 50 * nc + 1)),
    ('a constraint names no wire', put(part('az'), 0, len(w0))),
    ('a constraint names a wire that is not listed', lambda d: setattr(d['P'], 'az', np.append(d['P'].az, idle).astype('<u4'))),
    ('a term of a sum is not listed', lambda d: d['order'].remove(only(P0.X.tolist(), P0.az, P0.L[:, 0], P0.P.flat))),
    ('a multiple in a sum is not listed', lambda d: d['order'].remove(only(P0.L[:, 0].tolist(), P0.az, P0.X, P0.P.flat))),
    ('a first factor is not listed', lambda d: d['order'].remove(only(first_factors, P0.az, P0.X, P0.L[:, 0], second_factors))),
    ('a second factor is not listed', lambda d: d['order'].remove(only(second_factors, P0.az, P0.X, P0.L[:, 0], first_factors))),
    ('a wire is listed twice', lambda d: d['order'].insert(0, d['order'][0])),
    ('too little room for constraints', put(lambda d: d['head'], 2, 9)),
    ('too little room for sites', put(lambda d: d['head'], 1, 4)),
    ('a sum is expanded twice', lambda d: d['st'][0][0].append(d['st'][0][0][-1])),
    ('a sum is never expanded', lambda d: d['st'][0][0].pop()),
    ('a view is expanded', lambda d: d['st'][0][0].append(view)),
    ('a sum is expanded before a sum that adds it', late(plain)),
    ('a sum is expanded before a sum that multiplies it', late(multiples)),
    ('a first factor is expanded before its opening', early_factor(1)),
    ('a second factor is expanded before its opening', early_factor(3)),
    ('a product is opened before its sum', early_product),
    ('a product is never opened', unopened),
    ('a product is opened twice', twice),
    ('a product is opened with another factor', put(lambda d: d['st'][3][3], 0, view)),
    ('too many pads', pads),
    ('a margin of 3 bits', fmt(2)),
    ('129 constant words', fmt(6)),
    ('another number of positions', fmt(7)),
    ('48 slots', fmt(123, 48)),
    ('a format twice', repeat),
    ('a format more than the head counts', put(lambda d: d['h'], 12, less)),
    ('one level', one_level),
    ('seeds at a sampled level', fmt(18, 1)),
    ("another number of bits in p'", fmt(4, 8)),
    ('seven folds at level 0', fmt(12)),
    ('another last number at level 0', fmt(19, 11)),
    ('three folds at level 1', fmt(20)),
    ('one point fewer', fmt(14)),
    ('one grinding bit fewer at the points', fmt(15)),
    ('one grinding bit fewer at the folds', fmt(16)),
    ('one sample fewer', fmt(17)),
    ('one pair of seeds fewer', fmt(34)),
    ('no seeds', fmt(34, 0)),
    ('one point fewer at the last level', fmt(30)),
    ('advice L too small', adv(3)),
    ('advice u too small', adv(4)),
    ('advice D of 0', adv(2, 0)),
    ('advice A too small', adv(10, lambda x: x - 8)),
]


def run(c):
    with tempfile.NamedTemporaryFile() as f:
        f.write(build(c[1])), f.flush()
        args = [f.name, groups, os.devnull]
        a = sp.run([seal, 'verify'] + args, capture_output=True, text=True)
        b = sp.run([sys.executable, here + '/../second-verifier/verify.py'] + args, capture_output=True, text=True)
        a = 'refused' if 'test fails' in a.stderr else 'loaded' if a.stdout == 'refused\n' else 'crashed'
        b = 'loaded' if 'seal length' in b.stdout else 'refused' if b.stdout.startswith('refused') else 'crashed'
        return '%-52s %-8s %s' % (c[0], a, b)


with ThreadPoolExecutor(4) as pool:
    out = list(pool.map(run, FAULTS))
print('%-52s %-8s %s' % ('fault', 'first', 'second'), *out, sep='\n')
sys.exit(out[0].split()[-2:] != ['loaded'] * 2 or any(x.split()[-2:] != ['refused'] * 2 for x in out[1:]))
