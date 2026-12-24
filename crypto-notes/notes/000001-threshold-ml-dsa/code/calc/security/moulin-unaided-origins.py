"""Unaided Moulin: the search over cloned pairwise keys, and the two rules that stop it (proofs/moulin-unaided-origins.md).

Run: python3 moulin-unaided-origins.py

Part 1 evaluates the terms of the theorems under the specified form, named inputs (N) and long keys (L).
Part 2 plays the search on keys cut to 20 bits (40 under L): in a key generation at 2 of 3, and in a move to 3 of 5.
Part 3 plays the search on the seeds of ciphertexts, cut to 20 bits, which neither rule stops.
Part 4 runs random schedules of clones, changed ciphertexts and one corruption on symbolic keys, and counts stored keys by class.
Controls drop a part of a rule, and then the attack or the count returns. The KEM is ideal in all plays.
"""
import hashlib
import random
from math import cosh, log, log2, pi, sinh, sqrt


# Part 1: the terms. All arguments and results are log2. The formulas are those of resets-lift-moulin-unaided.py and of
# adaptive-quantum-moulin-unaided.py (clones False), but for the terms on pairwise keys.
def lsum(*xs):
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def pair_terms(rule, Q, d, n, nk):
    """The root for pairwise keys, and the added term for honest calls and equal keys."""
    if rule == 'N':
        return 2 + (d + Q - 256) / 2, 1 + n - 256
    bits = 512 if rule == 'L' else 256
    return 2 + (nk + d + Q - bits) / 2, lsum(1 + n + nk - bits, 15 + 2 * nk - bits)


def terms(rule, Q, d, n, run, steps, ct, nk, clones, kem=None):
    s, u = lsum(Q, n), d + Q - 256
    one = 0 if kem is None else lsum(0, kem)
    xtoss = 1 + (s + run - 512) / 2
    if clones:
        com, n64 = lsum(2 + run, steps), lsum(1 + ct, log2(7) + run, steps)
        e64 = lsum(2 * lsum(1 + (d + Q + com) / 2, (n + com) / 2) - 512, 1 + lsum(n, n64) + n64 - 512, 2 * xtoss, -900)
    else:
        n64 = lsum(1 + ct, log2(9) + run)
        e64 = lsum(2 * lsum(1 + (log2(6) + d + Q + run) / 2, (log2(6) + n + run) / 2) - 512, log2(3) + lsum(n, n64) + n64 - 512, 2 * xtoss, -900)
    xpair, epair = pair_terms(rule, Q, d, n, nk)
    e32 = lsum(epair, 1 + 2 * ct - 256, log2(255) + steps - 256)
    x64, xct = 2 + (d + Q + n64 - 512) / 2, (s + ct - 256) / 2
    xpad = log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + Q) / 2, n)
    col = 2 + 2 * lsum(1 + (1 + d + Q) / 2, n / 2) + s - 512
    inner = [log2(5.8) + (one + u) / 2, xpair, xpad, xtoss]
    eK = [one + 2 * lsum(log2(2.9) + u / 2, log2(1.5) + (n - 256) / 2), 2 * xct]
    if kem is not None:
        inner.append(log2(weak(d)) + kem / 2)
        eK.append(kem)
    y = 2 * lsum(lsum(e32, e64, col * 0.99798) / 2, *inner)
    return {'xpair2': 2 * xpair, 'e32': e32, 'query': 2 * lsum(lsum(y, *eK) / 2, x64, xct)}


def void(rule, d, priced, **kw):
    t = 10 * max(d, 64)
    while 10 * d + t <= 2480 and terms(rule, t / 10, d, kem=kw['ct'] + 2 + d + t / 10 - 256 if priced else None, **kw)['query'] < 0:
        t += 1
    return f"{t / 10:.1f}" if 10 * d + t <= 2480 else 'no Q under the cap on DQ'


def row(rule, d, **kw):
    t, p = terms(rule, 128, d, **kw), terms(rule, 128, d, kem=kw['ct'] + 2 + d + 128 - 256, **kw)
    return (f"xpair^2 {t['xpair2']:.1f} e32 {t['e32']:.1f} | queries {t['query']:.1f} void from {void(rule, d, False, **kw)} | "
            f"ML-KEM at the price of a search {p['query']:.1f} void from {void(rule, d, True, **kw)}")


def part1():
    print('under cloning: log2 at Q = 2^128, n = 2^90, Q_run = 2^64, Q_p = 2^72, Q_ct = 2^25.9')
    for rule, nk in (('base', 17), ('base', 72), ('N', 72), ('L', 72)):
        for d in (30, 54):
            mk = {'base': 1 if nk == 17 else nk, 'N': 0, 'L': 0}[rule]
            print(f"{rule} n_K 2^{nk} D 2^{d}: {row(rule, d, n=90, run=64, steps=72, ct=25.9, nk=nk, clones=True)} | "
                  f"static: ML-KEM {25.9 + 2 + d + 128 - 256:.1f}, 5 PRF {log2(20) + mk + d + 128 - 256:.1f}")
    print('no cloning: log2 at Q = 2^128, n = 2^82, Q_run = 2^64')
    for ct, nk, d in ((25.9, 17, 30), (25.9, 17, 54), (38, 38, 64)):
        for rule in ('base', 'N', 'L'):
            print(f"{rule} Q_ct 2^{ct} n_K 2^{nk} D 2^{d}: {row(rule, d, n=82, run=64, steps=64, ct=ct, nk=nk, clones=False)}")
    print(f"classical term on 32-byte strings at Q_h = 2^180: base at m_K = 2^72 {lsum(72, 0) + 180 - 256:.1f}, N {1 + 180 - 256:.1f}, "
          f"L {lsum(180 - 256, 72 + 180 - 512):.1f}; its part on long keys {72 + 180 - 512}")
    m = log2(255) + 72
    print(f"PRF as an oracle, Q_h = 2^180: named inputs {180 - 256}, five uses {log2(5) + 180 - 256:.2f}; 255 Q_p keys of 64 bytes {lsum(180 + m, 2 * m - 1) - 512:.1f}")
    print(f"the search at 2^72 clones and 2^180 evaluations: {log2(0.63 * 0.99) + 72 + 180 - 256:.1f} at p = 0.99, {log2(0.63 * 0.93) + 72 + 180 - 256:.1f} at p = 0.93")
    print(f"ML-KEM at the price of a search, Q_ct = 2^38, Q_h = 2^180: {38 + 180 - 256}; the search on seeds at nine calls of H a guess: "
          f"{64 + 180 - 256 - log2(9):.1f} on 2^64 instances, {38 - log2(9) + 180 - 256 - log2(9):.1f} at Q_ct = 2^38 with nine honest peers (17 of 25)")
    x, e = pair_terms('L', 248, 0, 240, 72)
    print(f"long keys at the caps DQ = 2^248, n = 2^240, n_K = 2^72: xpair^2 {2 * x:.1f}, added term {e:.1f}")
    print(f"bytes that long keys add to a stored share at N = 3, 25, 128: {[32 * n for n in (3, 25, 128)]}")
    base = terms('base', 128, 30, n=90, run=64, steps=72, ct=25.9, nk=17, clones=True)
    assert round(base['query'], 1) == -77.0 and round(base['e32'], 1) == -148.0 and 2 * x < -187 and e < -198


# Part 2, key generation. Party 1 is cloned, party 2 is honest and takes no step, party 3 is corrupt.
FIELD, CUT, CLONES, CALLS = 2 ** 31 - 1, 20, 256, 16000


def prf(key, label, *parts, size=16):
    h = hashlib.shake_256()
    for p in (label, key) + parts:
        b = repr(p).encode()
        h.update(len(b).to_bytes(4, 'little') + b)
    return int.from_bytes(h.digest(size), 'little')


class Clone:
    """Party 1 after the reply to round 1: it holds its polynomial, the digest and a key for party 2."""

    def __init__(self, form, poly, ss, own, came):
        self.form, self.poly = form, poly
        self.ctx = ('committee', own, came[0])
        self.bits = 2 * CUT if form.startswith('L') else CUT
        self.key = (prf(ss, 'pair', 1, 2, self.ctx) ^ prf(came[1], 'pair', 2, 1, self.ctx)) % 2 ** self.bits

    def last(self, label):
        if not self.form.startswith('N') or (self.form == 'N, no hash in tags' and label == 'echo'):
            return ()
        return (prf(0, 'origin', self.ctx[:2] if self.form == 'N, own ciphertext alone' else self.ctx),)

    def tag_key(self):
        return self.key % 2 ** CUT if self.form == 'L, tags under the first half' else self.key

    def tag_input(self, i, j):
        return ('toss-1', i, j, 'digest', 'piece') + self.last('echo')

    def round2(self):
        point = (self.poly[0] + 2 * self.poly[1]) % FIELD
        return prf(self.tag_key(), 'echo', *self.tag_input(1, 2)), (point + self.stream(self.key)) % FIELD

    def stream(self, key):
        return prf(key, 'encrypt', 'sid', 1, 2, *self.last('encrypt')) % FIELD

    def passes(self, tag):
        return tag == prf(self.tag_key(), 'echo', *self.tag_input(2, 1))


def search(form, seed):
    """Returns whether a clone passes the echo on a forged tag, and whether the value at 0 shows."""
    r = random.Random(seed)
    poly, ss = (r.randrange(FIELD), r.randrange(FIELD)), r.getrandbits(128)
    clones = [Clone(form, poly, ss, 'own', (a, r.getrandbits(128))) for a in range(CLONES)]
    groups = {}
    for c in clones:
        tag, hidden = c.round2()
        groups.setdefault(c.tag_input(1, 2), {})[tag] = (c, hidden)
    inp, table = max(groups.items(), key=lambda g: len(g[1]))
    bits = CUT if form != 'L' else 2 * CUT
    start = r.getrandbits(bits)
    for t in range(CALLS):
        k = (start + t) % 2 ** bits
        hit = table.get(prf(k, 'echo', *inp))
        if hit:
            c, hidden = hit
            if c.passes(prf(k, 'echo', *c.tag_input(2, 1))):
                at2, at3 = (hidden - c.stream(k)) % FIELD, (poly[0] + 3 * poly[1]) % FIELD
                return 1, int((3 * at2 - 2 * at3) % FIELD == poly[0])
    return 0, 0


# Part 2, a move. Old parties 1 to 3 are honest and run once. New parties have the numbers 129 to 133, and the last two are corrupt.
OLD, NEW = (1, 2, 3), (129, 130, 131, 132, 133)


class Kem:
    """Ciphertext and secret are functions of key and seed, and a table stands for decapsulation."""

    def __init__(self):
        self.table = {}

    def enc(self, ek, seed):
        c, ss = prf(ek, 'ct', seed), prf(ek, 'ss', seed)
        self.table[ek, c] = ss
        return c, ss

    def dec(self, ek, c):
        return self.table.get((ek, c), prf(ek, 'reject', c))


def bits(form):
    return 2 * CUT if form == 'L' else CUT


def pair_key(form, me, peer, sent, got, own, came):
    """The key, and the last part of each input under it."""
    ctx = ('task',) + ((own, came) if me < peer else (came, own))
    key = (prf(sent, 'pair', me, peer, ctx) ^ prf(got, 'pair', peer, me, ctx)) % 2 ** bits(form)
    return key, ((prf(0, 'origin', ctx),) if form == 'N' else ())


def tag(key, name, i, j, dg, x=''):
    return prf(key[0], 'echo', name, i, j, dg, x, *key[1])


def stored_key(form, key, i, j, sid, name):
    return prf(key[0], 'stored', min(i, j), max(i, j), sid, *((name,) if form == 'N' else ()), *key[1]) % 2 ** bits(form)


def weight(points, i):
    num = den = 1
    for j in points:
        if j != i:
            num, den = num * j % FIELD, den * (j - i) % FIELD
    return num * pow(den, -1, FIELD) % FIELD


class Newcomer:
    """A new party after round 1. Each step returns its message, or None if a check fails."""

    def __init__(self, form, kem, n, sid, coins):
        self.form, self.kem, self.n, self.sid = form, kem, n, sid
        self.peers = [o for o in OLD + NEW if o != n]
        self.out = {o: kem.enc(o, prf(coins, 'kem', o)) for o in self.peers}
        self.piece = prf(coins, 'piece')

    def clone(self):
        c = object.__new__(Newcomer)
        c.__dict__ = dict(self.__dict__)
        return c

    def fits(self, name, tags, senders, values=None):
        return all(tags[o] == tag(self.key[o], name, o, self.n, self.dg, (values or {}).get(o, '')) for o in senders if o != self.n)

    def toss1(self, common, came):
        self.dg = prf(0, 'view', self.sid, common)
        self.key = {o: pair_key(self.form, self.n, o, self.out[o][1], self.kem.dec(self.n, came[o]), self.out[o][0], came[o]) for o in self.peers}
        return {o: tag(self.key[o], 'toss-1', self.n, o, self.dg) for o in self.peers}

    def toss4(self, tags, dealt):
        if not self.fits('toss-1', tags, self.peers):
            return None
        self.point = sum(dealt[d] - prf(self.key[d][0], 'encrypt', self.sid, d, self.n, *self.key[d][1]) for d in OLD) % FIELD
        self.dg = prf(0, 'view', self.dg, 2)
        return {o: tag(self.key[o], 'toss-4', self.n, o, self.dg, self.piece) for o in self.peers}

    def listed(self, tags, pieces):
        if pieces[self.n] != self.piece or not self.fits('toss-4', tags, NEW, pieces):
            return None
        self.dg = prf(0, 'view', self.dg, sorted(pieces.items()))
        self.own = self.point * sum(pieces.values()) % FIELD
        return self.own

    def store(self, lists, opened, tags):
        self.dg = prf(0, 'view', self.dg, sorted(lists.items()), opened)
        if lists[self.n] != self.own or not self.fits('crs-seed', tags, OLD):
            return None
        keys = {o - 128: stored_key(self.form, self.key[o], self.n, o, self.sid, self.dg) for o in NEW if o != self.n}
        return {'name': self.dg, 'share': (self.point + opened) % FIELD, 'keys': keys}


def move(form, seed):
    """Returns whether a clone stores a version on forged tags, and whether the key in use shows."""
    r, kem = random.Random(seed), Kem()
    sid, secret = r.getrandbits(64), r.randrange(FIELD)
    new = {n: Newcomer(form, kem, n, sid, r.getrandbits(128)) for n in NEW}
    poly = {d: [r.randrange(FIELD) for _ in range(3)] for d in OLD}
    sent = {(d, n): kem.enc(n, r.getrandbits(128)) for d in OLD for n in NEW}
    key = {(d, n): pair_key(form, d, n, ss, new[n].out[d][1], c, new[n].out[d][0]) for (d, n), (c, ss) in sent.items()}
    came = {n: {o: sent[o, n][0] if o in OLD else new[o].out[n][0] for o in new[n].peers} for n in NEW}
    kept = new[129].clone()
    t1 = {n: new[n].toss1('true', came[n]) for n in NEW}
    dg1 = new[129].dg
    reply2 = {n: ({o: tag(key[o, n], 'toss-1', o, n, dg1) if o in OLD else t1[o][n] for o in new[n].peers},
                  {d: (sum(c * (n - 128) ** e for e, c in enumerate(poly[d])) + prf(key[d, n][0], 'encrypt', sid, d, n, *key[d, n][1])) % FIELD
                   for d in OLD}) for n in NEW}
    t4 = {n: new[n].toss4(*reply2[n]) for n in NEW}
    dg2, pieces = new[129].dg, {n: new[n].piece for n in NEW}
    reply3 = {n: {o: t4[o][n] for o in NEW if o != n} for n in NEW}
    lists = {n: new[n].listed(reply3[n], pieces) for n in NEW}
    opened = (secret - sum(p[0] for p in poly.values())) % FIELD
    name = prf(0, 'view', new[129].dg, sorted(lists.items()), opened)
    last = {n: {d: tag(key[d, n], 'crs-seed', d, n, name) for d in OLD} for n in NEW}
    share = {n - 128: new[n].store(lists, opened, last[n]) for n in NEW}
    assert sum(weight((1, 2, 3), i) * share[i]['share'] for i in (1, 2, 3)) % FIELD == secret
    clones = {}
    for x in range(CLONES):
        c, false = kept.clone(), dict(came[129])
        false[130] = ('false', x)
        clones[c.toss1('true', false)[130]] = (c, false)
    part, start = next(iter(clones.values()))[0].key[130][1], r.getrandbits(bits(form))
    for t in range(CALLS):
        guess = (start + t) % 2 ** bits(form)
        hit = clones.get(tag((guess, part), 'toss-1', 129, 130, dg1))
        if not hit:
            continue
        c, false = hit
        k, test = (guess, c.key[130][1]), kept.clone()          # the last part is public: it is formed from ciphertexts
        if test.toss1('other', false)[130] != tag(k, 'toss-1', 129, 130, test.dg):
            continue
        c.toss4({**reply2[129][0], 130: tag(k, 'toss-1', 130, 129, dg1)}, reply2[129][1])
        c.listed({**reply3[129], 130: tag(k, 'toss-4', 130, 129, dg2, pieces[130])}, pieces)
        v = c.store(lists, opened, last[129])
        assert v['name'] == share[1]['name'] and v['share'] == share[1]['share']
        known = {2: stored_key(form, k, 129, 130, sid, name), 4: share[4]['keys'][1], 5: share[5]['keys'][1]}
        # A batch on 1, 2, 4, 5, where 2 takes no step. One clone shows mask and pad on a false reply, another the loading.
        pad = lambda keys, label: sum(prf(keys[j], label, 1, j, 'batch', *((name,) if form == 'N' else ())) for j in (2, 4, 5))
        mask, w = r.randrange(FIELD), weight((1, 2, 4, 5), 1)
        shown = (mask + pad(v['keys'], 'prep')) % FIELD, (w * v['share'] - mask + pad(v['keys'], 'load')) % FIELD
        got = {1: (sum(shown) - pad(known, 'prep') - pad(known, 'load')) * pow(w, -1, FIELD), 4: share[4]['share'], 5: share[5]['share']}
        return 1, int(sum(weight((1, 4, 5), i) * got[i] for i in got) % FIELD == secret)
    return 0, 0


def part2():
    one = CALLS / 2 ** CUT
    print(f"search: {CLONES} clones, {CALLS} evaluations; chance by the formula {1 - (1 - one) ** CLONES:.3f} on all tags, {one:.3f} on one, "
          f"{1 - (1 - CALLS / 4 ** CUT) ** CLONES:.6f} on long keys")
    wins = {}
    for form in ('base', 'N', 'L'):
        res = [move(form, s) for s in range(30)]
        wins['move', form] = sum(x[1] for x in res)
        print(f"move, {form}: a version is stored on forged tags in {sum(x[0] for x in res)} of 30, the key in use shows in {wins['move', form]}")
    for form in ('base', 'N', 'L', 'N, no hash in tags', 'N, own ciphertext alone', 'L, tags under the first half'):
        res = [search(form, s) for s in range(30)]
        wins['gen', form] = sum(x[0] for x in res)
        print(f"key generation, {'control, ' if ',' in form else ''}{form}: a forged tag passes in {wins['gen', form]} of 30, "
              f"the value at 0 shows in {sum(x[1] for x in res)}")
    assert all(v >= 26 if k[1] == 'base' or ',' in k[1] else v <= (3 if k[1] == 'N' else 0) for k, v in wins.items())


# Part 3. Clones of party 1 after round 0 take other lists of nonces, and each makes a ciphertext of its own to party 2.
def seeds(form, seed, count):
    r, kem = random.Random(seed), Kem()
    hk, made = r.getrandbits(128), {}
    for x in range(count):
        coins = prf(hk, 'coins', 'string', prf(0, 'sid', x))
        c, ss = kem.enc(2, prf(coins, 'kem', 2) % 2 ** CUT)
        made[c] = ss
    start = r.getrandbits(CUT)
    for t in range(CALLS):
        guess = (start + t) % 2 ** CUT
        c = prf(2, 'ct', guess)
        if c in made:
            false, ss = kem.enc(1, r.getrandbits(128))
            held = pair_key(form, 1, 2, made[c], kem.dec(1, false), c, false)
            return int(held == pair_key(form, 2, 1, ss, prf(2, 'ss', guess), false, c))
    return 0


def part3():
    for form in ('base', 'N', 'L'):
        many, one = (sum(seeds(form, s, count) for s in range(30)) for count in (CLONES, 1))
        print(f"seeds, {form}: the pairwise key shows in {many} of 30 on {CLONES} instances, and in {one} on one")
        assert many >= 26 and one <= 3


# Part 4: symbolic keys among three receivers of a key session. Hash is one to one here.
def schedule(r, form):
    task = r.choice(('gen', 'move'))
    made, procs, tags, fallen = set(), [], set(), set()
    in_class, classes_of = {}, {}
    for _ in range(60):
        move = r.choice(('start', 'clone', 'step', 'step', 'step', 'step', 'corrupt'))
        if move == 'start':
            i, sid = r.randrange(3), r.randrange(2)
            if i not in fallen:
                made.add((i, sid))
                procs.append({'i': i, 'sid': sid, 'at': 0})
        elif move == 'corrupt':
            if not fallen and r.random() < 0.1:
                fallen.add(r.randrange(3))
        elif procs:
            p = r.choice(procs)
            i, sid = p['i'], p['sid']
            if i in fallen:
                continue
            if move == 'clone':
                procs.append(dict(p))
            elif p['at'] == 0:
                p['dg'], p['origin'], p['at'] = (task, sid, r.randrange(2)), {}, 1
                for j in set(range(3)) - {i}:
                    true = [('slot', j, s, i) for s in range(2) if (j, s) in made]
                    came = ('slot', j, sid, i) if (j, sid) in made and r.random() < 0.7 else r.choice(true + [('forged', r.randrange(3))])
                    own = ('slot', i, sid, j)
                    o = p['origin'][j] = (min(i, j), max(i, j), task, (own, came) if i < j else (came, own))
                    tags.add((o, i, j, p['dg']))
            elif p['at'] == 1:
                if form == 'no echo' or all(j in fallen or (o, j, i, p['dg']) in tags for j, o in p['origin'].items()):
                    p['at'] = 2
            elif p['at'] == 2:
                name, p['at'] = (p['dg'], r.randrange(2)), 3
                for j, o in p['origin'].items():
                    if j not in fallen:
                        key = (o, sid) + (() if form in ('base', 'no name in the stored key') else (name,))
                        cls = o[:2] + (() if form == 'base' else (name,))
                        in_class.setdefault(cls, set()).add(key)
                        classes_of.setdefault(key, set()).add(cls)
    return [max(map(len, d.values()), default=0) for d in (in_class, classes_of)]


def part4():
    most = {}
    for form in ('N', 'base', 'no name in the stored key', 'no echo'):
        r = random.Random(5)
        most[form] = [max(c) for c in zip(*(schedule(r, form) for _ in range(10000)))]
        print(f"{'control, ' if form != 'N' else ''}{form}: most stored keys in a class {most[form][0]}, most classes of a stored key {most[form][1]}")
    assert most['N'][0] == 1 and most['base'][0] > 1 and most['no name in the stored key'][1] > 1 and most['no echo'][0] > 1


part1()
part2()
part3()
part4()
