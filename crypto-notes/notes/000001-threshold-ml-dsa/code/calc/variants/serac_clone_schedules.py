#!/usr/bin/env python3
"""Serac under clones and known bytes. Part 1: all schedules of a small group. Part 2: the key from known noise.

Run: python3 calc/variants/serac_clone_schedules.py   (from code/)

Part 1 is a model of the rules on items of specs/serac.md (sections 5 to 7 and 10), with no values: up to three nonces,
one pool of two kits, and up to three batches of one attempt each, on the 16 patterns of items in PATTERNS. A process
takes the pool and each nonce at a time of its own. The only move of the adversary on processes is the clone. In the
sealed form two clones may join one name, which hits it. In the plain form premise (H4) bars this, and clones are made
while no batch is in work. After a pass the coordinator makes up all replies, so a view is one bit that each step picks
afresh, a process moves on its own, and parties meet only where a batch of attempts goes on. So the script lists all
runs of one honest party (with its clones), keeps which messages and which pairs of messages a run can hold beside which
hits, and joins the parties for each fault. A fault counts only if the key is covered. The order of the batches is an
input, and no fault reads whether one view extends another or how many places a signer opens.

Part 2 forms responses as Algorithm 6 does, at true sizes, and takes the noise of all signers as known.
"""
import cmath
import itertools
import random
import sys

sys.setrecursionlimit(1000000)
FREE, LOCKED, BOUND, NEVER, AGAIN = 1, 2, 3, 9, 128
P_BIT = 1                    # names: the pool; nonce k has the bit 2 << k, and batch i of attempts the bit 16 << i


class Party:
    """scene: for each batch its nonce and the block item of each stage. A block is new in the first batch that lists it.
    left names a rule that a control leaves out: 'drop' (a failed batch drops its items) or 'once' (a pool passes once)."""

    def __init__(self, scene, order, void, first, sealed, most, left):
        self.after_fail = FREE if left == 'drop' else 0
        self.again = left == 'once'
        self.order, self.void, self.first, self.sealed, self.most = order, void, first, sealed, most
        self.nonce, self.scene = [b[0] for b in scene], [b[1:] for b in scene]
        self.stages = len(self.scene[0])
        self.nonces = sorted({self.nonce[b] for b in order})
        self.names = self.nonces + sorted({i for b in self.scene for i in b})
        self.at = {n: k for k, n in enumerate(self.names)}
        self.bit = {n: 2 << k for k, n in enumerate(self.nonces)}
        for b, items in enumerate(self.scene):
            for i in items:
                self.bit.setdefault(i, 16 << b)
        self.joined = [16 << b for b in range(len(scene))] + [self.bit[n] for n in self.nonces] + [P_BIT]
        two, last = (0, 1), self.stages - 1
        sent = []
        for b in order:
            sent += [('top', b, m) for m in two] + [('stage', b, s, m, -1) for s in range(last) for m in two]
            sent += [x for m in two for k in two for x in (('stage', b, last, m, k), ('release', b, m, k))]
            sent += [('answer', b, m, k) for m in two for k in two if first]
        self.labels = {x: i for i, x in enumerate(sent)}
        self.partners = [sum(1 << i for i, y in enumerate(sent) if x[0] == y[0] and x != y) for x in sent]
        self.memo, self.crossed = {}, {}

    def holds(self, p):
        items, kits, pool, atts, work, _ = p
        h = P_BIT if kits or pool else 0
        if work >= 0:
            h |= 16 << work
        for n, s in zip(self.names, items):
            if s:
                h |= self.bit[n]
        for b, a in enumerate(atts):
            if a:
                h |= 16 << b
                if a[1] >= 0:
                    h |= P_BIT
        return h

    @staticmethod
    def close(items, atts, b):
        items = tuple(FREE if s == BOUND + b else s for s in items)
        return items, atts[:b] + (None,) + atts[b + 1:]

    def moves(self, p, epoch):
        """(next process, message or None, number of the name that it joins or -1)"""
        items, kits, pool, atts, work, mine = p
        for b, a in enumerate(atts):
            if not a:
                continue
            it, at = self.close(items, atts, b)
            yield (it, kits, pool, at, work, mine), None, -1
            (step, kit), x = a, self.at[self.nonce[b]]
            put = lambda v: atts[:b] + (v,) + atts[b + 1:]
            less = lambda k: items[:k] + (0,) + items[k + 1:]
            for m in (0, 1):
                if step == 0:
                    yield (items, kits, pool, put((1, -1)), work, mine), ('top', b, m), -1
                elif step <= self.stages:
                    k = self.at[self.scene[b][step - 1]]
                    if items[k] != BOUND + b:
                        continue
                    if step < self.stages:
                        yield (less(k), kits, pool, put((step + 1, -1)), work, mine), ('stage', b, step - 1, m, -1), -1
                    elif items[x] == BOUND + b:
                        for y in (0, 1):
                            if kits >> y & 1:
                                q = (less(k), kits & ~(1 << y), pool, put((step + 1, y)), work, mine)
                                yield q, ('stage', b, step - 1, m, y), -1
                elif step == self.stages + 1:
                    if items[x] != BOUND + b or (self.first and not pool):
                        continue
                    if self.first:
                        yield (less(x), kits, pool, put((step + 1, kit)), work, mine), ('release', b, m, kit), -1
                    else:
                        it, at = self.close(less(x), atts, b)
                        yield (it, kits, pool, at, work, mine), ('release', b, m, kit), -1
                else:
                    yield (it, kits, pool, at, work, mine), ('answer', b, m, kit), -1
        if work < 0:
            for k, s in enumerate(items):          # a call for a salt drops items
                if s:
                    it, at = items[:k] + (0,) + items[k + 1:], atts
                    if s >= BOUND:
                        it, at = self.close(it, at, s - BOUND)
                    yield (it, kits, pool, at, work, mine), None, -1
            if kits or pool:
                yield (items, 0, 0, atts, work, mine), None, -1
            if not mine & P_BIT:                   # the pool passes
                yield (items, 3, int(self.first), atts, work, mine | P_BIT), None, len(self.joined) - 1
            elif self.again and not mine & AGAIN and not self.holds(p) & P_BIT:
                yield (items, 3, int(self.first), atts, work, mine | AGAIN), None, -1
            for k, n in enumerate(self.nonces):    # a nonce passes
                if not mine & self.bit[n] and (pool or not self.first):
                    it = items[:k] + (FREE,) + items[k + 1:]
                    yield (it, kits, pool, atts, work, mine | self.bit[n]), None, len(self.scene) + k
            for b in self.order:
                if mine & 16 << b:
                    continue
                old = [self.at[self.nonce[b]]] + [self.at[i] for i in self.scene[b] if self.bit[i] != 16 << b]
                if any(items[k] in (0, LOCKED) for k in old):
                    continue
                it, at = items, atts
                for k in old:
                    if it[k] >= BOUND:
                        it, at = self.close(it, at, it[k] - BOUND)
                it = tuple(LOCKED if k in old else s for k, s in enumerate(it))
                yield (it, kits, pool, at, b, mine | 16 << b), None, b
        else:
            yield (tuple(self.after_fail if s == LOCKED else s for s in items), kits, pool, atts, -1, mine), None, -1
            if self.order.index(work) < epoch:     # the batch has gone on, so it may pass
                own = [self.at[i] for i in self.scene[work]]
                if work in self.void:
                    it = tuple(0 if k in own else FREE if s == LOCKED else s for k, s in enumerate(items))
                    yield (it, kits, pool, atts, -1, mine), None, -1
                else:
                    it = tuple(BOUND + work if s == LOCKED or k in own else s for k, s in enumerate(items))
                    at = atts[:work] + ((0, -1),) + atts[work + 1:]
                    yield (it, kits, pool, at, -1, mine), None, -1

    def cross(self, a, b):
        """the pairs of a message in a and one in b that some fault reads"""
        if (a, b) not in self.crossed:
            out, k, x = 0, 0, a
            while x:
                if x & 1:
                    out |= (b & self.partners[k]) << (k * len(self.labels))
                x, k = x >> 1, k + 1
            self.crossed[a, b] = out
        return self.crossed[a, b]

    def runs(self, p, epoch, clones):
        """All runs of a process and its later clones: (hits, time of the first Join of each name) -> the messages,
        and the pairs of messages, that one run can hold. The epoch counts the batches that have gone on. A time is 0, 1
        or 2 for a Join before, in or after the epoch in which this batch is the next to go on."""
        key = (p, epoch, clones)
        if key in self.memo:
            return self.memo[key]
        out = {(0, (NEVER,) * len(self.joined)): (0, 0)}

        def add(k, a, b):
            x, y = out.get(k, (0, 0))
            out[k] = (x | a, y | b)

        if epoch < len(self.order):
            for k, (a, b) in self.runs(p, epoch + 1, clones).items():
                add(k, a, b)
        for q, sent, joins in self.moves(p, epoch):
            m = 0 if sent is None else 1 << self.labels[sent]
            for (h, t), (a, b) in self.runs(q, epoch, clones).items():
                if joins >= 0:
                    turn = self.order.index(joins) if joins < len(self.scene) else NEVER
                    t = t[:joins] + (1 + (epoch > turn) - (epoch < turn),) + t[joins + 1:]
                add((h, t), a | m, b | self.cross(m, a))
        if clones and (self.sealed or p[4] < 0):
            held = self.holds(p)
            for few in range((clones + 1) // 2):
                for (h, t), (a, b) in self.runs(p, epoch, clones - 1 - few).items():
                    for (g, u), (c, d) in self.runs(p, epoch, few).items():
                        twice = sum(n for n, x, y in zip(self.joined, t, u) if x < NEVER and y < NEVER)
                        if twice and not self.sealed:
                            continue
                        add((h | g | held | twice, tuple(map(min, t, u))), a | c, b | d | self.cross(a, c))
        self.memo[key] = out
        return out

    def summary(self):
        """(hits, batches that it joins after the batch before them has gone on) -> messages and pairs"""
        start = ((0,) * len(self.names), 0, 0, (None,) * len(self.scene), -1, 0)
        out = {}
        for (h, t), (a, b) in self.runs(start, 0, self.most - 1).items():
            if all(t[x] <= 1 for x in self.order):
                k = (h, sum(1 << x for x in self.order if t[x] == 1))
                x, y = out.get(k, (0, 0))
                out[k] = (x | a, y | b)
        self.count, self.memo, self.crossed = len(self.memo), {}, {}
        return out

    def both(self, pairs, x, y):
        return (pairs >> (x * len(self.labels) + y) | pairs >> (y * len(self.labels) + x)) & 1


def faults(party, t, second, shut):
    """Each fault is a list of (message, senders that it needs). shut(step) says whether all signers gate a step."""
    everyone, out = frozenset(range(t)), []
    runs = [frozenset((b + i) % t for i in range(t // 2 + 1)) for b in range(t)] if second else [everyone]
    msgs, order, scene, nonce = list(party.labels), party.order, party.scene, party.nonce
    later = lambda b: order[order.index(b) + 1:]
    lost = lambda b, stages: any(i in scene[x] for i in scene[b][:stages] for x in later(b))
    for run in runs:
        gate = lambda step: everyone if shut(step) else run
        for u, v in itertools.combinations(msgs, 2):
            if u[0] == v[0] == 'stage' and scene[u[1]][u[2]] == scene[v[1]][v[2]]:
                out.append(('a block opens twice', [(u, gate(1 + u[2])), (v, gate(1 + v[2]))]))
        for u in msgs:
            if u[0] == 'stage' and any(scene[u[1]][u[2]] in scene[b] for b in later(u[1])):
                out.append(('a block opens, and a later batch carries it', [(u, gate(1 + u[2]))]))
            if u[0] == 'stage' and lost(u[1], u[2]):
                out.append(('a stage opens after that of a carried block', [(u, gate(1 + u[2]))]))
            if u[0] == 'top':
                out.append(('a top opens beside another settled message', [(u, gate(0)), (('top', u[1], 1 - u[2]), everyone)]))
    for u, v in itertools.combinations(msgs, 2):
        if u[0] == v[0] == 'release' and nonce[u[1]] == nonce[v[1]]:
            out.append(('a nonce meets two tests', [(u, everyone), (v, everyone)]))
        if u[0] == v[0] == 'stage' and u[4] == v[4] >= 0:
            out.append(('a kit masks twice', [(u, everyone), (v, everyone)]))
        if u[0] == v[0] == 'answer' and (u[1] == v[1] or u[3] == v[3]):
            out.append(('a kit or an attempt is answered twice', [(u, everyone), (v, everyone)]))
    for u in msgs:
        if u[0] == 'release' and any(nonce[x] == nonce[u[1]] for x in later(u[1])):
            out.append(('a nonce is tested, and a later batch names it', [(u, everyone)]))
        if u[0] == 'release' and lost(u[1], party.stages):
            out.append(('a release opens on an attempt that loses a block', [(u, everyone)]))
    return out, runs


def covered(hits, honest, order, runs, rule):
    """rule: 'one' asks a good signer for each name, 'runs' also one in each run of openers for each batch of attempts,
    and 'pool', 'nonce' or 'batch' leaves out the names of this kind"""
    kinds = {'pool': [P_BIT], 'nonce': [2, 4, 8], 'batch': [16 << b for b in order]}
    if not all(any(not hits[j] & n for j in honest) for k in kinds if k != rule for n in kinds[k]):
        return False
    return rule != 'runs' or all(any(not hits[j] & 16 << b for j in run if j in honest) for b in order for run in runs)


def least(options):
    return [o for o in options if not any(p != o and p[0] & ~o[0] == 0 and o[1] & ~p[1] == 0 for p in options)]


CACHE = {}


def search(scenes, t, second, sealed, shut, rule, left):
    found, states = set(), 0
    f = (t - 1) // 2 if second else t - 1
    for scene, most in scenes:
        most = 1 if left == 'once' else most
        for k in range(1, len(scene) + 1):
            for order in itertools.permutations(range(len(scene)), k):
                for void in [()] + [(b,) for b in order]:
                    key = (scene, most, order, void, second, sealed, left)
                    if key not in CACHE:
                        p = Party(scene, list(order), void, not second, sealed, most, left)
                        CACHE[key] = (p, p.summary())
                    p, summary = CACHE[key]
                    states += p.count
                    if not summary:
                        continue
                    all_faults, runs = faults(p, t, second, shut)
                    need_late = sum(1 << b for b in order[1:])
                    memo = {}
                    for c in range(f + 1):
                        for corrupt in itertools.combinations(range(t), c):
                            honest = [j for j in range(t) if j not in corrupt]
                            for name, events in all_faults:
                                if name in found:
                                    continue
                                options = []
                                for j in honest:
                                    need = tuple(sorted(p.labels[m] for m, who in events if j in who))
                                    if need not in memo:
                                        ok = [h for h, (a, b) in summary.items()
                                              if (p.both(b, *need) if len(need) == 2 else all(a >> x & 1 for x in need))]
                                        memo[need] = least(ok)
                                    options.append(memo[need])
                                for pick in itertools.product(*options):
                                    late = 0
                                    for o in pick:
                                        late |= o[1]
                                    hits = {j: o[0] for j, o in zip(honest, pick)}
                                    if late & need_late == need_late and covered(hits, honest, order, runs, rule):
                                        found.add(name)
                                        break
    return found, states


PATTERNS = ('xa xa, xa xb, xa ya, xa yb, xa xa xb, xa xa xa, xa ya xa, xa ya za, xab xab, xab xac, xab xcb, xab yab, xab yac, '
            'xab ycb, xab xac xab, xab xcb xab')     # each word is a batch: its nonce, then the block of each stage
SCENES = [(tuple(s.split()), 2 if 'z' in s else 3) for s in PATTERNS.split(', ')]     # with the processes of a signer
ALL, NONE = (lambda s: True), (lambda s: False)
CASES = [
    ('sealed, first kind, a good signer for each name', (2, 3), False, True, ALL, 'one', '', False),
    ('sealed, second kind, a good signer for each name', (3, 5), True, True, ALL, 'one', '', False),
    ('plain, first kind, a good signer for each name', (2, 3), False, False, ALL, 'one', '', False),
    ('plain, second kind, a good signer in each run of openers', (3, 5), True, False, NONE, 'runs', '', False),
    ('control: plain, second kind, a good signer for each name', (3,), True, False, NONE, 'one', '', True),
    ('control: sealed, second kind, no seal on Top', (3,), True, True, lambda s: s > 0, 'one', '', True),
    ('control: sealed, second kind, no seal after the first stage', (3,), True, True, lambda s: s < 2, 'one', '', True),
    ('control: sealed, second kind, a failed batch frees its items', (3,), True, True, ALL, 'one', 'drop', True),
    ('control: sealed, second kind, no good signer for the pool', (3,), True, True, ALL, 'pool', '', True),
    ('control: sealed, second kind, none for a nonce', (3,), True, True, ALL, 'nonce', '', True),
    ('control: sealed, second kind, none for a batch of attempts', (3,), True, True, ALL, 'batch', '', True),
    ('control: plain, first kind, no clone, the pool passes again', (2,), False, False, ALL, 'one', 'once', True),
    ('control: plain, second kind, no clone, the pool passes again', (3,), True, False, NONE, 'runs', 'once', True),
]

Q, K, N = 8380417, 480, 256
ROOT = [cmath.exp(1j * cmath.pi * i / N) for i in range(2 * N)]


def spectrum(v):
    return [sum(x * ROOT[(2 * k + 1) * i % (2 * N)] for i, x in enumerate(v) if x) for k in range(N)]


def times(c, s):
    out = [0] * N
    for i, x in enumerate(c):
        if x:
            for j, y in enumerate(s):
                out[(i + j) % N] += x * y if i + j < N else -x * y
    return out


def known_noise(t, rng):
    """signatures until one polynomial of s_1 is found, from z and the draws e_j alone"""
    s, top, low = [rng.randrange(-4, 5) for _ in range(N)], [0] * N, [0] * N
    one, circle = 1 << 32, Q << 32
    for n in range(1, 100):
        c = [0] * N
        for i in rng.sample(range(N), 49):
            c[i] = rng.choice((-1, 1))
        rest = []
        for cs in times(c, s):
            a = [rng.randrange(1 << 17) for _ in range(t - 1)]
            a.append((K * rng.randrange(-16, 17) - sum(a)) % (1 << 17))
            e = [round(rng.gauss(0, 3.05 * 30720 / t ** 0.5) * one) for _ in range(t)]
            z = (sum(((Q * x << 15) + y + one // 2) // one for x, y in zip(a, e)) + cs) % Q
            v = z * one - sum(e)
            gaps = [(v - (Q * K * x << 15) + circle // 2) % circle - circle // 2 for x in range(-16, 17)]
            rest.append(min(gaps, key=abs) / one)
        for k, (u, w) in enumerate(zip(spectrum(c), spectrum(rest))):
            top[k] += u.conjugate() * w
            low[k] += abs(u) ** 2
        guess = [round((sum(top[k] / low[k] * ROOT[-(2 * k + 1) * i % (2 * N)] for k in range(N)) / N).real) for i in range(N)]
        if guess == s:
            return n
    return None


if __name__ == '__main__':
    good = True
    print('Part 1: schedules')
    for name, sizes, second, sealed, shut, rule, left, expect in CASES:
        for t in sizes:
            found, states = search(SCENES, t, second, sealed, shut, rule, left)
            good &= bool(found) == expect
            print(f'{name}; T = {t}; states of a party {states}; faults: {"; ".join(sorted(found)) or "none"}')
    print('Part 2: signatures that give a polynomial of s_1 if all noise is known, in ten plays')
    rng = random.Random(1)
    for t in (2, 5, 9, 17, 25):
        counts = sorted(known_noise(t, rng) for _ in range(10))
        print(f'T = {t}: {counts}')
    print('ok' if good else 'FAIL')
