#!/usr/bin/env python3
"""Rule TK with ideal facts (Appendix F, retries, Section 5). The output is in retry_rule.out.

One account has three hosts and up to four debts. A build is an approved body: its inputs, its
deadline and its coded lines. A pad is the pair (id, xp). The validators keep K3, K4 and the range of
dl - x, and a note is spent once. The device keeps A2, and the hosts keep H1 to H5. Payee references,
locks, several accounts or payees, transparent inputs, joint sessions and foreign pads are left out.

The adversary mines versions, forks, and clones, wipes and rolls back logs. After each build it also
tries every fork point, with the best heights and expiries, to run that build beside an earlier one."""
import random
import sys
from collections import Counter, namedtuple
from multiprocessing import Pool

# grid: expiries have grid | x + 1. step, lag: the default anchor. span: the circuit's range of dl - x.
Par = namedtuple('Par', 'grid G fin Om Lam E step lag span')
SMALL = Par(4, 8, 8, 32, 32, 64, 1, 1, 32)
SPEC = Par(64, 128, 128, 2048, 2048, 4096, 8, 10, 2048)

# base: the height of era 0 in this log. I: option I's set. typed: the era that the user typed.
Code = namedtuple('Code', 'id base I typed')
Entry = namedtuple('Entry', 'root codes builds')  # one debt in a log; root names its first drawn code


class Build:
    """lines maps pads to pay, hold or void. top maps each id to its era k(dl), as a height."""
    def __init__(self, **kw):
        self.__dict__.update(kw)


class Chain:
    """An immutable chain. An item is (t, x, build) or, for a receipt, (t, None, note)."""
    def __init__(self, tip, items):
        self.tip, self.items = tip, items
        self.made, self.spent, self.mined = {}, {}, {}
        for t, x, b in items:
            if x is None:
                self.made[b] = t
            else:
                self.made[b.change] = self.mined[b] = t
                for n in b.ins:
                    self.spent[n] = t

    def cut(self, r):
        return Chain(r, [i for i in self.items if i[0] <= r])


class World:
    def __init__(self, P, option, off, rogue, stay, rng, count):
        self.P, self.option, self.off, self.rogue, self.rng, self.count = P, option, off, rogue, rng, count
        self.notes = rng.randint(2, 6)
        start = rng.randrange(4 * P.E, 5 * P.E)
        self.chain = Chain(start, [(0, None, n) for n in range(self.notes)])
        self.high = start  # the greatest tip so far: no fork removes a block at or below high - fin
        self.logs, self.old = [{}, {}, {}], [[{}], [{}], [{}]]
        self.views = 3 * [self.chain]
        self.builds, self.receipts, self.canceled, self.found = [], [], [], set()
        # How readily the adversary mines a first payment of each debt, and how much hosts read.
        self.rates = [rng.choice([0, 0, .05, .5]) for _ in range(rng.randint(1, 4))]
        self.read_rate, self.sync_rate = rng.choice([0, .5, 1]), rng.choice([.4, .8])
        self.cancel_rate, self.override_rate = rng.choice([.05, .3]), rng.choice([0, .1, .3])
        self.slow = rng.random() < .5  # the tip moves in small steps only
        if rng.random() < .4:  # one debt is held back while the others spend its inputs
            self.rates, self.read_rate, self.slow = [0, .9, .9], 0, True
        self.stay, self.last = stay, rng.randrange(3)  # the user keeps to one host at rate stay

    def fresh(self):
        self.notes += 1
        return self.notes

    # The validators.

    def kept(self, items, b):
        """The last height at which K4 still holds one of b's pads."""
        E = self.P.E
        return max(((x // E + 2) * E - 1 for _, x, a in items if x and a.lines.keys() & b.lines.keys()),
                   default=0)

    def expiries(self, b, t):
        """The legal x at height t, by K3 and the range of dl - x."""
        P = self.P
        lo = max(t, b.dl - P.span + 1)
        return range(lo + (-lo - 1) % P.grid, min(t + P.G - 1, b.dl) + 1, P.grid)

    def funded(self, chain, b, t):
        return all(chain.made.get(n, t) < t and n not in chain.spent for n in b.ins)

    def earliest(self, chain, b):
        """The least (t, x) at which b can follow the chain, or None."""
        P = self.P
        t = max(chain.tip + 1, self.kept(chain.items, b) + 1, b.dl - P.span + 1 - P.G)
        for t in range(t, t + P.G + P.grid):
            xs = self.expiries(b, t)
            if xs:
                return (t, xs[0]) if self.funded(chain, b, t) else None

    def latest(self, chain, b):
        """Whether b can follow the chain. Its last legal height is the best against K4."""
        t = b.dl - (b.dl + 1) % self.P.grid
        return t > max(chain.tip, self.kept(chain.items, b)) and self.funded(chain, b, t)

    def forks(self):
        """One chain for each distinct prefix that a fork may keep, cut as low as it allows."""
        low = self.high - self.P.fin
        return [self.chain.cut(r) for r in {low} | {i[0] for i in self.chain.items if i[0] > low}]

    def follows(self, chain, a, b):
        """Whether a is on the chain or can join it, and b can be mined after it."""
        if b in chain.mined:
            return False
        if a not in chain.mined:
            tx = self.earliest(chain, a)
            if not tx:
                return False
            chain = Chain(tx[0] - 1, chain.items + [tx + (a,)])  # b may share a's block
        return self.latest(chain, b)

    # The verdicts.

    def cause(self, a, b):
        """Why the theorems do not exclude that both builds run, or 'excluded' if they do."""
        shared = a.top.keys() & b.top.keys()
        if not shared:
            return 'named nothing' if a.root != b.root else 'code lost'
        if a in b.seen or b in a.seen or shared - a.over - b.over:
            return 'excluded'
        return 'override'

    def report(self, what, first, second):
        if self.rogue:  # Theorem 1: a recorded pad, and then a pay line under it
            why = 'excluded' if second.pay in first.lines else 'another code'
            if why != 'excluded' and not first.pay:
                return
        else:
            why = self.cause(first, second)
        key = what, why, frozenset((first.seq, second.seq))
        if key not in self.found:
            self.found.add(key)
            self.count[what, why] += 1

    def probe(self, b):
        rivals = [a for a in self.builds[:-1] if a.debt == b.debt and (self.rogue or a.pay and b.pay)]
        for chain in self.forks() if rivals else []:
            for a in rivals:
                for first, second in (a, b), (b, a):
                    if second.pay and self.follows(chain, first, second):
                        self.report('double', first, second)

    # The adversary's moves.

    def advance(self):
        P, r = self.P, self.rng
        step = r.choice([P.grid // 4, P.G, P.G if self.slow else P.Om])
        self.set(Chain(self.chain.tip + r.randint(1, step), self.chain.items))

    def set(self, chain):
        self.chain, self.high = chain, max(self.high, chain.tip)

    def mine(self):
        r, t = self.rng, self.chain.tip + 1
        chain = Chain(t, self.chain.items)
        if r.random() < .3:
            self.receipts.append(self.fresh())
        for n in self.receipts:
            if n not in chain.made and r.random() < .7:
                chain = Chain(t, chain.items + [(t, None, n)])
        for b in r.sample(self.builds, len(self.builds)):
            if b.dl < t or b in chain.mined:
                continue
            before = [a for a in chain.mined if a.debt == b.debt and (a.pay or self.rogue)]
            after = [c for c in self.canceled if c.debt == b.debt and b.seq < c.seq]
            eager = b.pay and (before or after)
            xs = self.expiries(b, t)
            rate = self.rates[b.debt] if b.pay else .3
            if (eager or r.random() < rate) and xs and self.funded(chain, b, t) \
                    and t > self.kept(chain.items, b):
                chain = Chain(t, chain.items + [(t, r.choice([xs[0], xs[-1]]), b)])
                for a in before if b.pay else []:
                    self.report('double', a, b)
                for c in after if b.pay else []:
                    self.report('paid after cancel', c, b)
        self.set(chain)

    def fork(self):
        self.chain = self.chain.cut(self.rng.randint(self.high - self.P.fin, self.chain.tip))

    def tamper(self):
        r = self.rng
        i, j = r.sample(range(3), 2)
        self.logs[i] = dict(r.choice([self.logs[j], self.logs[j], {}, r.choice(self.old[i])]))

    # The hosts.

    def era(self, c, y):
        """The height of era k(y) of a code."""
        return c.base + max(0, -((c.base - y) // self.P.Om)) * self.P.Om

    def defaults(self, T):
        P = self.P
        h = (T - P.lag) // P.step * P.step
        return h, h + P.G - (h + P.G + 1) % P.grid

    def recorded(self, view, codes):
        """H1 and H2: the pads of the debt's codes in the versions that the host reads."""
        P, base = self.P, {c.id: c.base for c in codes}
        start = min(base.values(), default=0) - P.Om - P.Lam - P.G
        return {p: (t, kind) for t, x, b in view.items if x and t >= start
                for p, kind in b.lines.items() if p[1] >= base.get(p[0], p[1] + 1)}

    def spent_at(self, view, c):
        """The height s at which the last member of I was spent, or None."""
        s = [view.spent.get(n) for n in c.I]
        if 'close on one member' in self.off:
            s = [t for t in s if t] or [None]
        return None if None in s else max(s)

    def plan(self, i, debt, entry, new, cancel):
        """H1 to H5 for one attempt. Returns a build, or the reason why there is none."""
        P, r, off, view = self.P, self.rng, self.off, self.views[i]
        T, codes = view.tip, entry.codes
        h, x = self.defaults(T)
        deep = T - (0 if 'close at once' in off else P.fin)
        read = [b for b in self.builds if b.x >= self.chain.tip and r.random() < self.read_rate]
        known = list(entry.builds) + [b for b in read if b not in entry.builds]

        def free(n):
            return view.made.get(n, T) <= h and n not in view.spent

        # H2.
        closed, unwaited = set(), []
        for pad, (t, kind) in self.recorded(view, codes).items():
            if kind != 'void':
                return 'stop'
            if t > deep:
                if not cancel:
                    return 'wait'
                unwaited.append(pad)
            closed.add(pad)

        # Option I.
        ins, over, past, act = [], set(), set(), False
        override = self.option and not cancel and r.random() < self.override_rate
        overrides = {(n, b.top[n]) for b in entry.builds for n in b.over if b.pay}
        for c in codes if self.option else []:
            s = c.I and self.spent_at(view, c)
            left = [n for n in c.I or [] if n in view.made and n not in view.spent]
            if s and s <= deep:
                eras = {(c.id, e) for e in range(c.base, self.era(c, s) + 1, P.Om)}
                closed |= eras if 'close an override' in off else eras - overrides
                past.add(c.id)
                self.count['closed by I'] += 1
            elif not c.I or override or not (s or left):
                over.add(c.id)
                act |= override
            elif not cancel:
                if not left or not all(map(free, left)):
                    return 'wait'
                ins += left[:r.randint(1, 2)]

        # H3.
        if new:
            codes += (Code(self.fresh(), x + P.Om, None, 0),)
        least = {c.id: 0 if 'lower era' in off else
                 max([c.typed] + [p[1] for b in known for p in b.lines if p[0] == c.id and p[1] >= c.base])
                 for c in codes}
        sg = r.choice([1, 1, 1, r.randint(1, P.Om // P.grid // 2)]) * P.grid
        most = T + P.Om - (0 if 'higher deadline' in off else P.fin)
        good = [dl for dl in range(x + P.grid + sg, most + 1, P.grid)
                if all((c.id, e) not in closed and least[c.id] <= e <= dl + P.Om
                       for c in codes for e in [self.era(c, dl)])]
        if not good:
            return 'wait'
        dl = r.choice([good[0], good[0], good[-1], r.choice(good)])
        top, lines = {c.id: self.era(c, dl) for c in codes}, {}
        for c in codes:
            e = top[c.id] - P.Om
            lines[c.id, e + P.Om] = 'void' if cancel else 'hold'
            live = T < e + (0 if 'shorter life' in off else P.fin)
            if e >= c.base and live and (c.id, e) not in closed and 'no hold' not in off:
                lines[c.id, e] = 'void' if cancel else 'hold'
        pay = None if cancel else (codes[-1].id, top[codes[-1].id])
        if pay:
            lines[pay] = 'pay'
        over |= {n for n in past if (n, top[n]) in overrides}

        # H4.
        short = any((c.id, c.typed) in lines and not any((c.id, c.typed) in b.lines for b in known)
                    for c in codes)
        any_input = act or cancel and r.random() < .5  # H3 lets a cancel spend any input
        for b in [] if any_input else known:
            if b.lines.keys() & lines.keys():
                left = [n for n in b.ins if free(n)]
                ins += left[:1]
                short |= not left
        if short and not cancel and not act:
            if r.random() < .7:
                return 'wait'
            act = True

        # H5, and the remaining inputs.
        ins = list(dict.fromkeys(ins))
        busy = {n for e in self.logs[i].values() for b in e.builds if b.x >= T for n in b.ins}
        busy |= {n for b in read for n in b.ins}
        used = {n for b in self.builds if b.debt != debt for n in b.ins}  # the worst choice for H4
        if act and override:
            busy |= {n for c in codes for n in c.I or []}
        spare = [n for n in view.made if free(n) and n not in ins]
        r.shuffle(spare)
        spare.sort(key=lambda n: (n in busy, n not in used))
        ins += spare[:max(0, r.randint(1, 2) - len(ins))]
        if not ins:
            return 'no funds'
        if new and self.option:
            codes = codes[:-1] + (codes[-1]._replace(I=tuple(ins)),)
        b = Build(debt=debt, root=entry.root, dl=dl, x=x, ins=ins, lines=lines, top=top, pay=pay,
                  over=over, seen=set(entry.builds), act=act, unwaited=unwaited)
        self.logs[i][debt] = Entry(entry.root, codes, entry.builds + (b,))
        self.old[i].append(dict(self.logs[i]))
        return b

    def attempt(self):
        P, r = self.P, self.rng
        i, debt = self.last if r.random() < self.stay else r.randrange(3), r.randrange(len(self.rates))
        self.last = i
        if r.random() < self.sync_rate:
            self.views[i] = self.chain
        if self.rogue:
            return self.approve(self.rogue_plan(i, debt))
        self.close_cancels(i)
        entry, new = self.logs[i].get(debt), False
        earlier = [b for b in self.builds if b.debt == debt and b.pay]
        if not entry and earlier and r.random() < .9:
            # The user types the codes on an earlier screen, or names the build by its record out,
            # which holds the paying code only.
            a = r.choice(earlier)
            ids = [n for n in a.top if n != a.pay[0]] * (r.random() < .7) + [a.pay[0]]
            back = 0 if 'typed from xp' in self.off else P.Om
            entry = Entry(a.root, tuple(Code(n, a.top[n] - back, None, a.top[n]) for n in ids), ())
        elif not entry or r.random() < .01:
            # A first attempt, a retry that names nothing, or one that drops its codes.
            if any(a in self.views[i].mined for a in earlier):
                return
            entry, new = Entry(self.fresh(), (), ()), True
        elif r.random() < .15 and len(entry.codes) < 3:
            new = True  # a change of code
        b = self.plan(i, debt, entry, new, cancel=not new and r.random() < self.cancel_rate)
        if isinstance(b, str):
            self.count[b] += 1
        else:
            self.approve(b)

    def rogue_plan(self, i, debt):
        """A host that keeps no rule: any code, any deadline and any notes."""
        P, r, view = self.P, self.rng, self.views[i]
        x = self.defaults(view.tip)[1]
        pad = r.choice([p for b in self.builds if b.debt == debt for p in b.lines] or
                       [(self.fresh(), x + r.randrange(0, 2 * P.E, P.grid))])
        if r.random() < .1:
            pad = pad[0], pad[1] + P.Om
        void = r.random() < .2
        dl = r.choice([pad[1], pad[1] - P.Om, r.randint(pad[1] - P.E, pad[1] + P.E)])
        spare = [n for n in view.made if n not in view.spent]
        if spare:
            return Build(debt=debt, dl=dl, x=x, ins=[r.choice(spare)], pay=None if void else pad,
                         lines={pad: 'void' if void else 'pay'}, act=True)

    def approve(self, b):
        """The device's test A2, and then the bookkeeping."""
        if not b:
            return
        low = 'no lower test' in self.off or all(xp - self.P.Om <= b.dl for _, xp in b.lines)
        high = 'no upper test' in self.off or not b.pay or b.dl <= b.pay[1]
        if not (low and high):
            assert self.rogue
            return
        b.seq, b.change = len(self.builds), self.fresh()
        self.count['builds'] += 1
        if b.pay:
            kind = "user's act" if b.act else 'default'
            self.count[kind] += 1
            self.count['linked', kind] += self.link(b)
        else:
            self.link(b)
        self.builds.append(b)
        self.probe(b)

    def link(self, b):
        """Leak L1: whether a pad links b to builds that common inputs and earlier pads do not."""
        E = self.P.E  # a common input shows a common nullifier in the same or the next epoch
        by_input = {a.group for a in self.builds
                    if set(a.ins) & set(b.ins) and abs(a.x // E - b.x // E) <= 1}
        by_pad = {a.group for a in self.builds if a.lines.keys() & b.lines.keys()}
        b.group = b.seq
        for a in self.builds:
            if a.group in by_input | by_pad:
                a.group = b.seq
        return bool(by_pad - by_input)

    def close_cancels(self, i):
        """H3: a debt is canceled when the voids and the pads not waited for are fin deep."""
        view = self.views[i]
        deep = view.tip - self.P.fin
        for entry in self.logs[i].values():
            for c in entry.builds:
                if c.pay or c in self.canceled:
                    continue
                seen = self.recorded(view, entry.codes)
                if 'any void' in self.off:  # another host's void of the same pad would do
                    t = max(seen.get(p, [view.tip])[0] for p in c.lines)
                else:
                    t = view.mined.get(c, view.tip)
                if max([t] + [seen.get(p, [view.tip])[0] for p in c.unwaited]) > deep \
                        or any(kind != 'void' for _, kind in seen.values()):
                    continue
                if self.option and 'cancel below k(s)' not in self.off and any(
                        s and s < t and c.top[k.id] <= self.era(k, s) for k in entry.codes
                        if k.I and k.id in c.top for s in [self.spent_at(view, k)]):
                    continue
                self.canceled.append(c)
                self.count['cancels'] += 1
                for chain in self.forks():
                    for a in self.builds[:c.seq]:
                        if a.debt == c.debt and a.pay and (a in chain.mined or self.latest(chain, a)):
                            self.report('paid after cancel', c, a)


def run(job):
    P, option, off, rogue, calm, seed, builds = job
    rng, count = random.Random(seed), Counter()
    while count['builds'] < builds:
        w = World(P, option, off, rogue, .95 * calm, rng, count)
        moves = [w.attempt, w.advance, w.mine, w.fork, w.tamper]
        for move in rng.choices(moves, [40, 25, 15, 8, 1 if calm else 12], k=120):
            move()
    return count


def stale_cancel(off, seed):
    """A case that random runs rarely meet. Another debt spends the set I. One clone sees that fin deep and pays
    above era k(s), and the other cancels from an older view. Returns the counts of a world that plays it."""
    rng, count = random.Random(seed), Counter()
    w = World(SMALL, True, off, False, 0, rng, count)
    w.rates, w.read_rate, w.override_rate = [0, 1], 0, 0

    def build(i, debt, new, cancel=False):
        b = w.plan(i, debt, w.logs[i].get(debt) or Entry(w.fresh(), (), ()), new, cancel)
        if not isinstance(b, str):
            w.approve(b)
            return b

    def mine(b, after):
        t = w.chain.tip + after
        xs = w.expiries(b, t) if b else ()
        if xs and w.funded(w.chain, b, t) and t > w.kept(w.chain.items, b):
            w.set(Chain(t, w.chain.items + [(t, xs[0], b)]))

    first = build(0, 0, True)
    w.logs[1] = dict(w.logs[0])
    for debt in 1, 2:
        w.views[2] = w.chain
        mine(build(2, debt, True), 2)
    if not first or any(n not in w.chain.spent for n in first.ins):
        return count
    w.set(Chain(w.chain.tip + 2, w.chain.items))
    w.views[0] = w.chain
    for _ in range(SMALL.Om):  # until H3 lets the second clone reach the next era
        w.set(Chain(w.chain.tip + 1, w.chain.items))
        w.views[1] = w.chain
        if build(1, 0, False):
            break
    mine(build(0, 0, False, cancel=True), 1)
    w.set(Chain(w.chain.tip + SMALL.fin, w.chain.items))
    w.views[0] = w.chain
    w.close_cancels(0)
    return count


def total(pool, P, option, off, rogue, builds, calm=False):
    """With calm set, the user mostly keeps to one host and logs are rarely tampered with."""
    jobs = [(P, option, off, rogue, calm, seed, builds // 12) for seed in range(12)]
    return sum(pool.map(run, jobs), Counter())


def main(scale):
    with Pool(2) as pool:
        print('Pairs of builds that can both pay one debt, by cause. Excluded: by Theorems 1 to 3.')
        print('%-34s %7s %8s %8s %6s %8s' % ('run', 'builds', 'excluded', 'no name', 'lost', 'override'))
        kept = []
        for name, P, option, n in (('small constants, option off', SMALL, False, 200000),
                                   ('small constants, option I', SMALL, True, 200000),
                                   ('specified constants, option off', SPEC, False, 30000),
                                   ('specified constants, option I', SPEC, True, 30000)):
            c = total(pool, P, option, (), False, n // scale)
            kept.append((name, c))
            print('%-34s %7d %8d %8d %6d %8d' % (name, c['builds'], *(
                c['double', k] for k in ('excluded', 'named nothing', 'code lost', 'override'))))
        print('\nPairs of a completed cancel and an earlier build that can still pay.')
        for name, c in kept:
            print('%-34s %7d %8d %8d %6d %8d' % (name, c['cancels'], *(
                c['paid after cancel', k] for k in ('excluded', 'named nothing', 'code lost', 'override'))))
        print('\nLeak L1: paying builds that a pad alone links to earlier builds.')
        for option in False, True:
            kept.append(('calm, option ' + ('I' if option else 'off'),
                         total(pool, SMALL, option, (), False, 36000 // scale, calm=True)))
            assert not kept[-1][1]['double', 'excluded']
        for name, c in kept:
            print('%-34s' % name, '; '.join('%s %d of %d (%.1f%%)' % (
                k, c['linked', k], c[k], 100 * c['linked', k] / c[k]) for k in ('default', "user's act")))

        print('\nHosts that keep no rule (Theorem 1), small constants. Excluded pairs:')
        for name, P, off in (('as specified', SMALL, ()),
                             ('dl - x < 2E', SMALL._replace(span=128), ()),
                             ('E = Lam + Om - 2 grid', SMALL._replace(E=56), ()),
                             ('A2 without xp - Om <= dl', SMALL, ('no lower test',)),
                             ('A2 without dl <= xp', SMALL, ('no upper test',))):
            c = total(pool, P, False, off, True, 36000 // scale)
            print('%-52s %7d builds %6d' % (name, c['builds'], c['double', 'excluded']))

        print('\nOne host rule changed, small constants. Excluded pairs: double payments, paid after cancel.')
        for name, option, off in (
                ('H1: dl <= T + Om', False, 'higher deadline'),
                ('H2: a void closes its era at once', False, 'close at once'),
                ('H3: no hold of era k(dl) - 1', False, 'no hold'),
                ('H3: an era is live only below xp', False, 'shorter life'),
                ('H3: eras below a logged, read or typed one', False, 'lower era'),
                ('a typed code is logged from xp', False, 'typed from xp'),
                ("another host's void completes a cancel", False, 'any void'),
                ('option I: one spent member closes', True, 'close on one member'),
                ("option I: a logged override's era closes", True, 'close an override'),
                ('option I: a cancel need not pass k(s)', True, 'cancel below k(s)')):
            c = total(pool, SMALL, option, (off,), False, 36000 // scale)
            print('%-52s %7d builds %6d %6d' % (
                name, c['builds'], c['double', 'excluded'], c['paid after cancel', 'excluded']))

        print('\nA cancel from an old view, after I is spent: 1,000 scripted runs. Cancels, paid after cancel.')
        for name, off in ('option I as specified', ()), ('a cancel need not pass k(s)', ('cancel below k(s)',)):
            c = sum((stale_cancel(off, seed) for seed in range(1000)), Counter())
            print('%-52s %7d %6d' % (name, c['cancels'], c['paid after cancel', 'excluded']))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
