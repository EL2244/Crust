#!/usr/bin/env python3
"""Faults in our signer, as in the page's section on leakage and faults. The random source is dead: every run repeats one request and one rnd."""
import collections
from device import *
from faults import *
SET, PROCS = 4, int(os.environ.get('PROCS', 4))
S, x = Scheme(SET, 'blake3'), host(SET, 'blake3')
b, e = S.b, firmware(SET, 'blake3', flags='-mllvm -ifcvt-limit=0', name='_faults')
HEAD, KEY = -256, 4 * (1280 + b.n + b.d) + 2 * (2 * b.m1 + 2 * b.n + 64)     # places in signer_work, from its end and from its start


def opened(a, pub, reply):
    seen = {}
    return S.verify(*pub, unseal(S, a, reply), seen) and seen


def solve(a, p, q):
    """Two responses on one nonce differ by (c - c')(s + r). The host knows r."""
    s, t = S.keygen(a['seed'], a['id'])[:2]
    r = S.rand_try(t, a['rs'], a['n'])[0][:b.m1]
    got = np.rint(np.linalg.solve(matrix(p['c'] - q['c']), S.rows(p['z'] - q['z']).T).T.ravel()) - r
    return (got == s[:b.m1]).all()


def target(n):
    a, inp, pub = case(S, n, x)
    t = Target(e, inp, slack=6, procs=PROCS)
    work = t.sym['signer_work']
    end = work + int(sp.check_output('llvm-nm -S %s | grep signer_work$' % e, shell=True).split()[1], 16)
    return a, pub, t, work, end + HEAD + 4 * 52, opened(a, pub, t.clean['out'])


print('set %d. One bit of the point of the pick stuck, from the start: requests, faults, outcomes' % SET)
C, keys = collections.Counter(), 0
for n in range(40):
    a, pub, t, work, top, good = target(n)
    won = False
    for r in t.run([job(stuck(1, top + 3, 1 << i, op)) for i in range(4, 8) for op in (CLEAR, SET)]):
        o = r['out'] and opened(a, pub, r['out'])
        k = 'no signature in six times the clean run' if not o else 'same' if r['out'] == t.clean['out'] else 'same nonce, other challenge' if (o['w'] == good['w']).all() else 'other nonce'
        C[k] += 1
        won |= k.startswith('same nonce') and solve(a, o, good)
    keys += won
    t.close()
print(40, 320, sorted(C.items()), '| keys found', keys)

print('The top word of the point stuck at zero: requests, valid signatures, those with query 0')
ok = first = 0
for n in range(40):
    a, pub, t, work, top, good = target(n)
    o = opened(a, pub, t.run([job(*(stuck(1, top + i, 255, CLEAR) for i in range(4)))])[0]['out'])
    ok, first = ok + bool(o), first + bool(o and o['j'] == 0)
    t.close()
print(40, ok, first)
print('The same fault on the host build of set 3: signatures, root mean square error of the estimate of the first block, wrong coefficients')
print(sp.check_output([host(3, 'blake3'), 'first', '175000'], text=True), end='')

a, pub, t, work, top, good = target(1)
marks = [m[0] for m in t.clean['marks']]
lo, hi, R = marks.index(10) + 1, marks.index(40) + 1, random.Random(1)
sites = [s for s in t.sites if lo <= s[0] < hi]
empty = lambda o: not any(unseal(S, a, o)) or not any(S.seal(a['id'], a['rs'], a['salt'], o[:32], bytes(2 * b.lam), o[32:]))   # also after a runaway loop has cleared the RAM
kind = lambda r: ('trap or hang' if r['status'] else 'refused') if len(r['out']) < 32 + b.siglen else 'same' if r['out'] == t.clean['out'] else \
    'empty reply' if empty(r['out']) else 'not valid' if not (o := opened(a, pub, r['out'])) else 'same nonce, other challenge' if (o['w'] == good['w']).all() else 'other nonce'
print('One transient fault in the loops, at a uniform moment and at a uniform instruction address: kind, outcomes')
for name, w in ('moment', [s[2] for s in sites]), ('address', None):
    for what, f in ('skip', lambda p, c, n: skip(p, c, n)), ('register bit', lambda p, c, n: reg(p, c, n, R.randrange(13), 1 << R.randrange(32))):
        J = [job(f(p, c, R.randint(1, k))) for p, c, k in R.choices(sites, w, k=1500)]
        print(name, what, sorted(collections.Counter(kind(r) for r in t.run(J) if r['hits'] or r['status']).items()))

print('One bit of the key cleared before the rerun; a refusal shows that it was set: coefficients read, correct')
s = np.delete(S.keygen(a['seed'], a['id'])[0], range(b.lk * b.d, b.m1))
pc = next(c for p, c, k in t.sites if p == hi)
r = t.run([job(mem(hi, pc, 1, work + KEY + i, 1 << j, CLEAR)) for i in range(128) for j in range(3)])
got = [sum((not r[3 * i + j]['out']) << j for j in range(3)) for i in range(128)]
print(128, sum(g == v % 8 for g, v in zip(got, s)))
t.close()
