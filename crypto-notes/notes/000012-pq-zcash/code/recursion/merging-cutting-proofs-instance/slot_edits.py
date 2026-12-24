# Two honest slots, 144 edits and one control (a tie left out, the only line marked UNSOUND). Optional arguments FIRST
# LAST select a range of cases.
import slot as I
from slot import *
from multiprocessing import Pool

# positions with distinct subroots
rec['pos'][:] = [
    640 * i + (200 if i % 4 == 0 else 420 if i % 4 == 1 else 300 if i % 4 == 2 else 200) + R.randrange(60)
    for i in range(32)
]
I.ZP[:] = [pows(p, 1756) for p in rec['pos']]
ms, cols, sib, port = make()
print('Check native:', Check(ms, cols, sib), flush=True)
r = R.getrandbits(1621)
assert gatesK([r >> i & 1 for i in range(1621)]) == gates(r) and len(gates(r)) == 196
# degree of each gate along a random line of K^1621; which entries gates read
u = [rk() for _ in range(1621)]
w = [rk() for _ in range(1621)]
vals = [gatesK([a ^ sB(t, b) for a, b in zip(u, w)]) for t in range(7)]


def deg(ys):
    d = list(ys)
    top = [d[0]]
    for k in range(1, 7):
        d = [mul(d[i] ^ d[i + 1], inv(i ^ (i + k))) for i in range(len(d) - 1)]
        top.append(d[0])
    return max([i for i, x in enumerate(top) if x] or [-1])


print('degrees', [deg([v[j] for v in vals]) for j in (0, 1, 68, 69, 72, 73, 140, 144, 145, 190, 191, 194, 195)])
u2 = list(u)
u2[1604:1620] = [rk() for _ in range(16)]
print('entries 1604-1619 unread', gatesK(u2) == vals[0], flush=True)
L = {m: local(port, m) for m in (0, 1)}
base = {m: lay(ms, cols, sib, L[m][0], L[m][1]) for m in (0, 1)}
fl = lambda b, i: b[:i] + bytes([b[i] ^ 1]) + b[i + 1 :]


def run(t):
    kind = t[0]
    mv = t[1]
    ss, bits, y = L[mv]
    calls, W = base[mv]
    calls = [list(c) for c in calls]
    W = [list(x) for x in W]
    skip = ()
    if kind == 'bit':
        calls[t[2]][t[3]] ^= 1 << t[4]
    if kind == 'wide':
        W[t[2]][t[3]] ^= 1 << 5
    if kind in ('msg', 'msgd'):
        m = list(ms)
        m[t[2]] = fl(m[t[2]], t[3])
        calls, W = lay(m, cols, sib, ss, bits)
        if kind == 'msgd':
            rec['d'] = digests(m)  # digests re-made: only the IOP equations can object
    if kind == 'raw':
        calls, W = lay(
            ms,
            cols,
            sib,
            ss,
            bits,
            raw=lambda s: [(fl(b, t[3]), x) if i == t[2] else (b, x) for i, (b, x) in enumerate(s)],
        )
    if kind == 'y':
        y = fl(y, t[2])
    if kind == 'untie':  # false nv, solve E9 for the untied selector entry
        rec['nv'] = [rec['nv'][0] ^ 1, rec['nv'][1]]
        J = dot(P4w, K_(ms[4])[:391])
        v = W[0]
        v[1620] = 0
        g0 = dot(P4w, gatesK(v))
        v[1620] = 1
        g1 = dot(P4w, gatesK(v))
        v[1620] = mul(mul(J, inv(rec['nv'][0])) ^ g0, inv(g0 ^ g1))
        skip = ((0, 1620),) if t[2] else ()
    b = eqs(calls, W, y, skip)
    v = valid(calls, y)
    ok = v[0] is None and v[1]
    return t, b, v, ('UNSOUND' if (not b and not ok) else '')


T = [('none', 0), ('none', 1)]
for n in (0, 11, 12, 20, M0, M0 + 20, M0 + 500, 1508, F0, F0 + 13, F0 + 14, F0 + 15, 1530):
    for i, e in ((0, 5), (0, 1300), (3, 77), (2, 1601), (0, 1610), (0, 1620), (3, 1620)):
        T.append(('bit', 1, n, i, e))
T += [('bit', 0, F0 + 15, 0, 1620)]
for c in (0, 1):
    for e in (0, 1599, 1602, 1604, 1619, 1620):
        T.append(('wide', 1, c, e))
for i in range(6):
    T += [('msg', 1, i, 3), ('msgd', 1, i, 3), ('msgd', 1, i, LEN[i] - 1)]
T += [
    ('msgd', 1, 2, 316 * 16 + 70),
    ('msgd', 1, 4, 195 * 16),
    ('msgd', 1, 4, (391 + 1610) * 16),
    ('msgd', 1, 4, (2012 + 391 + 1610) * 16),
    ('msgd', 1, 0, 64 * 39 + 1),
    ('msgd', 1, 5, 3497),
]
# fmt: off
T += [
    ('raw', 1, 0, 1610), ('raw', 1, 0, 1625), ('raw', 1, 3, 129), ('raw', 1, 3, 5), ('raw', 1, 3, 70),
    ('raw', 1, 320, 130), ('raw', 1, 320, 20 * 136 + 70), ('raw', 1, 321, 3), ('raw', 1, 321, 70), ('raw', 1, 335, 3),
    ('raw', 0, 335, 3), ('raw', 1, 336, 70), ('raw', 1, 340, 9), ('y', 0, 3), ('y', 1, 63), ('untie', 1, 0),
    ('untie', 1, 1),
]
# fmt: on
if len(sys.argv) > 2:
    T = T[int(sys.argv[1]) : int(sys.argv[2])]
with Pool(maxtasksperchild=1) as p:
    for r in p.imap(run, T):
        print(r, flush=True)
