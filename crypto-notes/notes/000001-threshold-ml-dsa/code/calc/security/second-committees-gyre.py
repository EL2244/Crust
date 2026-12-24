#!/usr/bin/env python3
# python3 code/calc/security/second-committees-gyre.py
# Majority Gyre beside committees that the adversary holds, on one coefficient, at (f, T, N) = (1, 3, 4) and (2, 5, 7).
# Each value is a linear form in the coins of honest parties, and the key shows if it lies in the span of the forms
# that the adversary sees. The adversary signs for each identity key that it holds, and for no other. The steps keep
# the tests of B.1 on stored shares. Products, checks and approvals are ideal, and one count of T members stands for
# those of B.2 on the list, the dealers and the echoes. A batch deals random values, a signing opens psi, and a move
# sends gifts. A newcomer takes forged gifts by a count alone: 2f + 1 keys of the old record, and a seed with no name.
# A line names the rules that it drops. In each play f parties of each fit record are corrupt from the start.
# second-committees-gyre-kept.py plays case C on messages, at ML-DSA-65's sizes.
import random
Q = 8380417

class World:
    def __init__(s, f, T, N, **rule):
        s.f, s.T = f, T
        s.R, s.R1, s.R2, s.S = (tuple(c + str(i) for i in range(1, N + 1)) for c in 'abcx')
        s.rule = dict(pair=True, seed=True, gate=True, erase_master=True); s.rule.update(rule)
        s.vars, s.seen, s.stolen, s.gone, s.disk, s.seed = 1, [], set(), set(), {}, {}  # variable 0 is s1
    def fresh(s): s.vars += 1; return {s.vars - 1: 1}
    def see(s, form): s.seen.append(form)
    def can_sign(s, key): return key in s.stolen
    def corrupt(s, *keys):  # a fall shows the disk, and the identity key unless it was erased
        for key in keys:
            if key not in s.gone: s.stolen.add(key)
            for form in s.disk.get(key, {}).values(): s.see(form)
    def store(s, key, name, record, form):  # a share lies under the link seed of its record
        s.disk.setdefault(key, {})[(name, record)] = form; s.seed[(key, record)] = name
        if key in s.stolen: s.see(form)
    def find(s, key, name, record):
        held = [(r, v) for (n, r), v in s.disk.get(key, {}).items() if n == name and (r == record or not s.rule['pair'])]
        if not held or s.rule['seed'] and held[-1][0] != record: return None  # B.1: it holds the seed behind the entry
        return held[-1][1]  # by name alone, the last store
    def erase(s, key, name, record):
        s.disk[key].pop((name, record)); s.seed.pop((key, record))
        if s.rule['erase_master'] and not s.disk[key]: s.gone.add(key)
    def shows(s):
        rows = [[f.get(k, 0) % Q for k in range(1, s.vars)] + [f.get(0, 0) % Q] for f in s.seen]
        for c in range(s.vars - 1):
            p = next((r for r in rows if r[c]), None)
            if p is None: continue
            rows.remove(p); inv = pow(p[c], -1, Q)
            rows = [[(a - r[c] * inv * b) % Q for a, b in zip(r, p)] if r[c] else r for r in rows]
        return any(r[-1] for r in rows)

def add(*terms):
    out = {}
    for c, f in terms:
        for k, v in f.items(): out[k] = (out.get(k, 0) + c * v) % Q
    return out
def poly(w, zero): return [zero] + [w.fresh() for _ in range(w.f)]
def at(p, x): return add(*[(x ** k, c) for k, c in enumerate(p)])

def batch(w, record, name, honest, need, count):
    """A list of members under (name, record). The adversary plays each key that it can sign for: it greets, objects
    and so receives points. Returns the honest members and the polynomials of count dealt values, less the part that
    the adversary deals, or None if no list forms."""
    played = [k for k in record if w.can_sign(k)]
    joined = [k for k in honest if k not in played and w.find(k, name, record) is not None and (k, record) in w.seed]
    if not joined or len(joined) + len(played) < need: return None
    joined = joined[:max(1, w.T + w.f - len(played))]
    dealt = [[poly(w, w.fresh()) for k in joined] for _ in range(count)]
    for p in sum(dealt, []):
        for k in played[:w.T + w.f - len(joined)]: w.see(at(p, record.index(k) + 1))
    return joined, [[add(*[(1, p[d]) for p in ps]) for d in range(w.f + 1)] for ps in dealt]

def sign(w, record, name, honest):
    b = batch(w, record, name, honest, w.T, 1)
    if b:
        c = random.randrange(1, Q)
        for k in b[0]: w.see(add((1, at(b[1][0], record.index(k) + 1)), (8 * c, w.find(k, name, record))))  # psi = xi + 8 c s1
    return bool(b)

def reshare(w, old, name, honest, new, new_name, takers):
    b = batch(w, old, name, honest, w.T if w.rule['gate'] else w.f + 1, w.f)
    if not b: return False
    gift = lambda j, x, share: add((1, share), *[(j ** (d + 1), at(v, x)) for d, v in enumerate(b[1])])
    for j, k in enumerate(new, 1):
        if w.can_sign(k):
            for g in b[0]: w.see(gift(j, old.index(g) + 1, w.find(g, name, old)))
        if k in takers: w.store(k, new_name, new, gift(j, 0, {0: 1}))
    return True

def plant(w, old, new, key, name):
    """2f + 1 signed gifts on the adversary's own polynomial. The newcomer cannot test the name."""
    if sum(w.can_sign(k) for k in old) >= 2 * w.f + 1 and w.seed.get((key, new)) == '':
        w.store(key, name, new, {})

def born(w):
    p = poly(w, {0: 1})
    for i, k in enumerate(w.R, 1): w.store(k, 'X', w.R, at(p, i))
    w.corrupt(*w.R[:w.f], *w.R1[:w.f], *w.R2[:w.f], *w.S)

def impostor(w, plants=True):  # strangers hand a holder a worthless share under the live name, on a record that they fill
    born(w); k = w.R[-1]; C = (k,) + w.S[1:]
    w.seed[(k, C)] = ''
    if plants: plant(w, w.S, C, k, 'X')
    return sign(w, w.R, 'X', w.R[::-1])  # then the live record signs
def unagreed(w):  # T - f - 1 honest holders approve a move to strangers
    born(w); return reshare(w, w.R, 'X', w.R[w.f:w.T - 1], w.S, 'Y', [])
def late_holders(w, more=0):  # the key moves, and one member falls after it has erased; T - f - 1 have not seen the proof
    born(w); reshare(w, w.R, 'X', w.R, w.R2, 'Z', w.R2)
    late = w.R[w.f:w.T - 1 + more]
    for k in w.R[w.f:]:
        if k not in late: w.erase(k, 'X', w.R)
    w.corrupt(w.R[-1]); return sign(w, w.R, 'X', late)
def late_newcomer(w, keys=1, closed=False):  # one newcomer stays silent, the key moves on without it, and all of R erase
    born(w); h = w.R1[-1]; w.seed[(h, w.R1)] = ''
    reshare(w, w.R, 'X', w.R, w.R1, 'Y', w.R1[:-1]); reshare(w, w.R, 'X', w.R, w.R2, 'Z', w.R2)
    if closed: w.seed.pop((h, w.R1))  # the purpose is given up
    for k in w.R[w.f:]: w.erase(k, 'X', w.R)
    w.corrupt(*w.R[w.f:2 * w.f + keys])  # with the f corrupt ones, 2f + keys hosts of R have fallen
    plant(w, w.R, w.R1, h, 'Y'); return sign(w, w.R1, 'Y', w.R1)

kept = dict(erase_master=False)
rows = [('A, impostor', impostor, {}, False),
        ('  a share is found by its name alone', impostor, dict(pair=False), False),
        ('  the link seed in a share is not tested', impostor, dict(seed=False), False),
        ('  both', impostor, dict(pair=False, seed=False), True),
        ('  control: both, and no worthless share', lambda w: impostor(w, False), dict(pair=False, seed=False), False),
        ('B, unagreed target', unagreed, {}, False), ('  f + 1 serve for the list, dealers and echoes', unagreed, dict(gate=False), True),
        ('C, T - f - 1 late holders, master seed kept', late_holders, kept, True),
        ('  control: master seed erased with the share', late_holders, {}, False),
        ('C, T - f late holders, master seed kept', lambda w: late_holders(w, 1), kept, True),
        ('  control: master seed erased with the share', lambda w: late_holders(w, 1), {}, False),
        ('C, late newcomer, 2f + 1 keys, master seed kept', late_newcomer, kept, True),
        ('  control: master seed erased with the share', late_newcomer, {}, False),
        ('  control: master seed kept, 2f keys', lambda w: late_newcomer(w, 0), kept, False),
        ('  control: master seed kept, old record closed first', lambda w: late_newcomer(w, closed=True), kept, False)]
random.seed(1)
for size in ((1, 3, 4), (2, 5, 7)):
    print('f = %d, T = %d, N = %d' % size)
    for text, play, rule, want in rows:
        got, ran = [], []
        for _ in range(20):
            w = World(*size, **rule); ran.append(play(w)); got.append(w.shows())
        print(f'{text:54s} last batch ran in {sum(ran):2d}, key shown in {sum(got):2d} of 20')
        assert all(g == want for g in got), text
print('all as stated')
