"""A small model of the retry rules of B.7 (Y1 to Y3, Cancel, Logging, Prove) and of the log of B.9.

It is written from the text, apart from the wallet crate's fuzzer. One single-key account, two hosts, no
rule Y4, no joint sessions, no transparent items, one branch and a constant price. Hashes and proofs are ideal.

A run has 50 steps. Each picks a host and a view (the chain 76%, a prefix up to 20 blocks short 16%, the
branch last abandoned 8%), and then an event with these weights out of 26: a new request 3 (at most five), a
retry 5 (a fifth of them cancels), proving again 2, a block with 30% of the available versions 4, a wait of
1-24 blocks or, one time in eight, 60-149 blocks 3, a fork of depth up to 10, 40 or 127 (by run) 2, a spend
of an earlier build's input or heir by a third copy of the wallet, 60% of them with no change left 2, a
receipt 1, and four accidents, 1 each: the other host's log is copied, 40% of the entries are lost, the disk
goes back to an earlier image, the host reads the mempool and the chain, half the time after starting from
its seed. Half of the runs have no accidents, and there a request is retried only on a host that logs it.
Amounts are uniform in 50-2,500 and receipts in 200-2,200. The deadline is h+112, or h+512 or h+1,216 one
time in ten each. The user names a seen entry of the request with probability 0.7, skips a tie past the
deadline or waives the wait for rivals with probability 0.2, retries with no entry to name with probability
0.15, and never does that once the view holds the payment. In half of the runs every session that Y3 allows
goes to a malicious delegate.

The attacker mines, forks and feeds views. After each build, "both" searches all the chains made so far for
a fork point from which two given builds can be executed.
"""
import itertools
import random
from collections import Counter

FINAL, FIT, STEPS = 128, 4, 50
up8 = lambda x: -(-x // 8) * 8


class Chain:
    """Blocks by height. filed: nullifier -> height; leaf: note -> height; done: build -> height."""
    serial = itertools.count()

    def __init__(self):
        self.ids, self.roots, self.filed, self.leaf, self.done = [], [], {}, {}, {}

    def prefix(self, n):
        c, cut = Chain(), lambda d: {k: t for k, t in d.items() if t < n}
        c.ids, c.roots = self.ids[:n], self.roots[:n]
        c.filed, c.leaf, c.done = cut(self.filed), cut(self.leaf), cut(self.done)
        return c

    tip = property(lambda s: len(s.ids) - 1)
    anchor = property(lambda s: (s.tip - 10) // 8 * 8)

    def holds(self, h, block):
        return h <= self.tip and self.ids[h] == block

    def valid(self, b, h, root):
        """Rules C2 and C4 for the next block."""
        y = self.tip + 1
        return y - 64 <= h <= y - 11 and self.roots[h] == root and not any(x in self.filed for x in b.nfs)

    def mine(self, versions=(), receipts=()):
        y, leaves = self.tip + 1, list(receipts)
        for b, h, root in versions:
            if self.valid(b, h, root):
                self.filed.update((x, y) for x in b.nfs)
                self.done[b] = y
                leaves += b.outs
        self.leaf.update((n, y) for n in leaves)
        last = self.roots[-1] if self.roots else 0
        self.ids.append(next(Chain.serial))
        self.roots.append(hash((last, y, tuple(n.id for n in leaves))) if leaves else last)

    def held(self):
        """The account's unspent notes of nonzero value, by position."""
        g = [n for n in self.leaf if n.own and n.v > 0 and n not in self.filed]
        return sorted(g, key=lambda n: (self.leaf[n], n.id))


class Note:
    serial = itertools.count()

    def __init__(self, v, own=True, maker=None):
        self.id, self.v, self.own, self.maker = next(Note.serial), v, own, maker

    def __hash__(self):
        return self.id


class Build:
    serial = itertools.count()

    def __init__(self, debt, ins, pay, change, D, view, host):
        self.id, self.debt, self.ins, self.D, self.host = next(Build.serial), debt, ins, D, host
        self.h, self.view, self.block = view.anchor, view, view.ids[view.anchor]
        self.nfs = ins + [Note(0)]  # a note stands for its nullifier; the last is the build's dummy
        self.outs = [Note(change, True, self), Note(pay, False, self)]
        self.cancel, self.nodel, self.waived, self.dropped = pay == 0, False, False, False
        self.versions, self.named, self.why = [], {}, {}

    def __hash__(self):
        return self.id


class Entry:
    def __init__(self, rid, b, seen=None):
        self.rid, self.b, self.seen, self.top = rid, b, seen, seen
        self.D = b.D if seen is None else seen + 1216
        self.cancel = b.cancel and seen is None


class Refuse(Exception):
    pass


class Run:
    def __init__(self, seed, off=()):
        self.r, self.off, self.n = random.Random(seed), set(off), Counter()
        self.evil, self.lossy, self.depth = seed % 2 == 1, seed // 2 % 2 == 1, (10, 40, 127)[seed // 4 % 3]
        self.c, self.logs, self.images, self.builds, self.asks = Chain(), [[], []], [[], []], [], []
        self.gone, self.twice = [{}, {}], {}
        for t in range(200):
            self.c.mine(receipts=[self.receipt()] if 150 <= t < 158 else [])
        self.chains = [self.c]

    def on(self, rule):
        return rule not in self.off

    def receipt(self):
        return Note(self.r.randint(200, 2200))

    # States of an entry

    def dead(self, e, c, h):
        return e.D <= h or any(c.filed.get(x, h + 1) <= h for x in e.b.nfs)

    def pending(self, e, c):
        return e.b not in c.done and not self.dead(e, c, c.anchor)

    def heirs(self, e, c):
        line = set(e.b.ins)
        for b in sorted(c.done, key=c.done.get):
            if line.intersection(b.ins):
                line.update(n for n in b.outs if n.own and n.v > 0)
        return [n for n in c.held() if n in line and n not in e.b.ins]

    def prune(self, i, c):
        log = self.logs[i]
        keep = {e.rid for e in log if c.tip < e.D + FINAL}
        self.lose(i, [e for e in log if e.rid in keep], "left the log")

    def lose(self, i, new, why):
        for e in self.logs[i]:
            if e not in new:
                self.gone[i][e.b] = why
        self.logs[i] = new

    # Build, under Y1 to Y3

    def build(self, i, rid, debt, pay, extra, c, log, force=(), exact=False):
        h, held, cancel = c.anchor, c.held(), pay == 0
        under = [n for n in held if c.leaf[n] <= h]
        named = [e for e in log if e.rid == rid and not e.cancel and (not cancel or self.pending(e, c))]
        others = [e for e in log if e not in named and self.pending(e, c)]
        if cancel and not named:
            raise Refuse("nothing to cancel")
        if self.on("Y1") and not cancel and any(e.b in c.done for e in named):
            raise Refuse("Y1")
        heirs, have, waived = {e: self.heirs(e, c) for e in named}, {}, False
        for e in named:
            have[e] = [n for n in e.b.ins if n in under]
        skip = [e for e in named if e.D <= h and not cancel and self.r.random() < 0.2]
        waived |= any(e.seen is not None or e.b.host != i for e in skip)
        ties = [e for e in named if e not in skip]
        ins = list(force)
        if self.on("Y2 inputs"):
            ins = list(dict.fromkeys(ins + [n for e in ties for n in have[e]]))
        whole = len(ins) <= FIT
        if not whole:
            ins = list(dict.fromkeys(have[e][0] for e in ties if have[e]))
        for e in ties:
            if not have[e] and heirs[e] and self.on("Y2 heirs"):
                if heirs[e][0] in under:
                    ins = list(dict.fromkeys(ins + heirs[e][:1]))
                elif not cancel:
                    raise Refuse("wait for an heir")
        live = lambda e: any(c.valid(*v) for v in e.b.versions)
        if named and not cancel and any(live(e) and set(ins) & set(e.b.ins) for e in others):
            if self.r.random() >= 0.2:
                raise Refuse("wait for a rival")
            waived = True
        locked = {n for e in others if e.seen is None or c.tip + 1 <= e.top + 64 for n in e.b.ins}
        free = [n for n in under if n not in locked and n not in ins]
        fee = lambda k: 2 * max(1, -(-k // 2))
        short = lambda s: sum(n.v for n in s) < pay + (1 if exact else 2) * fee(len(s))
        for k in range(FIT - len(ins) + 1):
            more = next((x for x in itertools.combinations(free, k) if not short(ins + list(x))), None)
            if more is not None or cancel:
                break
        if len(ins) > FIT or (short(ins) if cancel else more is None):
            raise Refuse("does not fit")
        ins += more or []
        tied = {e: bool(set(ins) & set(e.b.ins + heirs[e])) for e in named}
        if self.on("Y2 wait") and not cancel and any(self.pending(e, c) and not tied[e] for e in named):
            raise Refuse("wait for a pending entry")
        b = Build(debt, ins, pay, sum(n.v for n in ins) - pay - fee(len(ins)), h + 112 + extra, c, i)
        b.rid, b.waived, b.whole = rid, waived, whole and not skip
        b.named = {e.b: (tied[e], set(have[e])) for e in named}
        b.nodel = self.on("Y3") and any(not tied[e] and not self.dead(e, c, h - FINAL) for e in named)
        b.versions.append((b, h, c.roots[h]))
        return b

    def approve(self, i, b):
        """Logs the entry and drops the sessions that it names, or that a cancel is tied to."""
        for a in self.builds:
            if a.host == i and (a in b.named or b.cancel and set(a.ins) & set(b.ins)):
                a.dropped = True
            if a.debt == b.debt and a not in b.named:
                here = [e for e in self.logs[i] if e.b is a]
                b.why[a] = "seen, not named" if here else self.gone[i].get(a, "on the other host")
        self.logs[i].append(Entry(b.rid, b))
        self.builds.append(b)
        self.n["builds"] += 1

    def alive(self, b):
        """The host still holds the session, and its log has no later entry of the request."""
        if b.dropped or b.host is None:
            return False
        log = self.logs[b.host]
        k = max((j for j, e in enumerate(log) if e.b is b), default=-1)
        return not any(e.rid == b.rid and e.b is not b and e.seen is None for e in log[k + 1:])

    def prove(self, b, c):
        h = c.anchor
        ok = self.alive(b) and not any(x in c.filed for x in b.nfs) and h + 64 <= b.D
        ok = ok and (c.holds(b.h, b.block) or not self.on("Prove block")) and (h >= b.h or not self.on("Prove anchor"))
        if ok and all(c.leaf.get(n, h + 1) <= h for n in b.ins) and b.D <= h + 1216:
            b.versions.append((b, h, c.roots[h]))
            return True
        return False

    def offers(self, b, c):
        v, h = list(b.versions), min(c.anchor, (b.D - 64) // 8 * 8)
        if self.evil and not b.nodel and b.D <= h + 1216 and all(c.leaf.get(n, h + 1) <= h for n in b.ins):
            v.append((b, h, c.roots[h]))
        return v

    # The attacker's search

    def earliest(self, b, c, f, ready, power):
        """The first height above f at which b can be mined on a branch from block f of c, its inputs being there by ready."""
        best, versions = None, list(b.versions)
        if power == "host" and not self.on("Prove anchor"):  # fed a view that ends just above Build's anchor
            versions += [(b, h, b.view.roots[h]) for h in (b.h - 8, b.h - 16)
                         if b.D <= h + 1216 and all(b.view.leaf[n] <= h for n in b.ins)]
        for _, h, root in versions:
            if h <= f and c.roots[h] == root and f + 1 <= h + 64:
                best = min(best or 1 << 30, max(f + 1, h + 11))
        low = None
        if power == "delegate":
            low = 0
        elif power == "host" and (b.h <= f and c.ids[b.h] == b.block or not self.on("Prove block")):
            low = b.h if self.on("Prove anchor") else 0
        if low is not None:
            h = up8(max(low, ready, b.D - 1216, f + 1 - 64))
            if h + 64 <= b.D:
                best = min(best or 1 << 30, max(f + 1, h + 11))
        return best

    def both(self, a, b, power, floor):
        """A chain that executes a and b. power(x) says who can prove x; floor(c) is the least fork point on c, or None."""
        if set(a.ins) & set(b.ins):
            return False
        need, todo = set(), [a, b]
        while todo:
            x = todo.pop()
            if x not in need:
                need.add(x)
                todo += [n.maker for n in x.ins if n.maker]
        need = sorted(need, key=lambda x: x.id)
        spent = [n for x in need for n in x.ins]
        if len(spent) > len(set(spent)):
            return False
        marks = {h for x in need for _, h, _ in x.versions} | {x.h for x in need}
        tried = set()
        for c in {id(c): c for c in self.chains + [a.view, b.view]}.values():
            low = floor(c)
            if low is None:
                continue
            for f in marks.union(c.leaf.values(), (t - 1 for t in c.leaf.values()), (low, c.tip)):
                if not low <= f <= c.tip or c.ids[f] in tried:
                    continue
                tried.add(c.ids[f])
                at = {}
                for x in need:
                    if c.done.get(x, f + 1) <= f:
                        at[x] = c.done[x]
                        continue
                    if any(c.filed.get(n, f + 1) <= f for n in x.nfs):
                        break
                    born = [at[n.maker] if n.maker else min(c.leaf.get(n, f + 1), f + 1) for n in x.ins]
                    at[x] = self.earliest(x, c, f, max(born, default=0), power(x))
                    if at[x] is None:
                        break
                else:
                    return True
        return False

    def through(self, b, h):
        return lambda c: h if c.holds(h, b.view.ids[h]) else None

    def lemma(self, b):
        """The clauses of Lemma Y for a new build. Every other session is with a delegate."""
        if b.cancel or b.waived:
            return
        anyone, anywhere = (lambda x: "delegate"), (lambda c: 0)
        own = lambda x: "host" if x is b else "delegate"
        tests = []
        for a, (tied, have) in b.named.items():
            if tied:
                tests.append(("(a)", a, anyone, anywhere))
                continue
            tests += [("(b) block h", a, anyone, self.through(b, b.h)), ("(b) host proves", a, own, anywhere)]
            tests.append(("(b) host proves, without V2", a, anyone, anywhere))
            if not b.nodel:
                tests.append(("(b) delegate", a, anyone, self.through(b, b.h - FINAL)))
        for s in self.builds:
            if s is not b and not s.cancel and not s.waived and s.whole and b.whole:
                if any(a in s.named and s.named[a][1] & have for a, (_, have) in b.named.items()):
                    tests.append(("(c)", s, anyone, anywhere))
        for name, a, power, floor in tests:
            self.n["tested " + name] += 1
            self.n["broken " + name] += self.both(a, b, power, floor)

    def census(self):
        """Debts that can be paid twice with the powers of this run, by a fork of less than 128 blocks."""
        power = lambda x: "delegate" if self.evil and not x.nodel else "host" if self.alive(x) else None
        low = max(0, self.c.tip - FINAL + 1)
        floor = lambda c: low if c.holds(low, self.c.ids[low]) else None
        for a, b in itertools.combinations(self.builds, 2):
            if a.debt == b.debt and a.debt not in self.twice and not (a.cancel or b.cancel) and self.both(a, b, power, floor):
                self.twice[a.debt] = self.cause(a, b)

    def cause(self, a, b):
        if a in b.named:
            if b.waived:
                return "named, with a waiver"
            if not b.nodel and self.evil and not self.c.holds(b.h - FINAL, b.view.ids[b.h - FINAL]):
                return "named, built on a view that left the chain more than 128 blocks below its anchor"
            return "named: violation"
        if not b.named:
            return "nothing named: entry " + b.why[a]
        return "other entries named: entry " + b.why[a]

    # Events

    def request(self, i, c, debt, cancel=False):
        pay, extra = self.asks[debt]
        try:
            b = self.build(i, debt, debt, 0 if cancel else pay, extra, c, self.logs[i])
        except Refuse as e:
            self.n["refused: " + str(e)] += 1
            return False
        self.approve(i, b)
        self.lemma(b)
        self.census()
        return True

    def retry(self, i, c, debt):
        self.prune(i, c)
        for e in self.logs[i]:
            if e.seen is not None and e.b.debt == debt and not e.b.cancel and self.r.random() < 0.7:
                e.rid = debt
        known = any(e.rid == debt and not e.cancel for e in self.logs[i])
        if not known:
            paid = any(b.debt == debt and not b.cancel for b in c.done)
            if not self.lossy or paid or self.r.random() >= 0.15:
                return
        if known and self.r.random() < 0.2:
            return self.request(i, c, debt, True)
        self.n["retries"] += 1
        self.n["retries with nothing to name"] += not known
        self.asks[debt] = (self.asks[debt][0], self.extra())
        self.request(i, c, debt)

    def extra(self):
        return self.r.choices((0, 400, 1104), (8, 1, 1))[0]

    def block(self, c, p):
        v = [x for b in self.builds if self.r.random() < p for x in self.offers(b, c)]
        self.r.shuffle(v)
        c.mine(v)

    def read(self, i, c):
        """Logs a seen entry for each version with no logged pair, in the mempool or in the chain."""
        for b in self.builds:
            hs = [h for _, h, root in b.versions if c.valid(b, h, root) or b in c.done and c.done[b] - 64 <= h < c.done[b]]
            old = [e for e in self.logs[i] if e.b is b]
            if hs and not old and self.r.random() < 0.8:
                self.logs[i].append(Entry(("seen", b.id), b, min(hs)))
                self.logs[i][-1].top = max(hs)

    def third_copy(self):
        e, c = Entry(None, self.r.choice(self.builds)), self.c
        g = [n for n in c.held() if n in e.b.ins] + self.heirs(e, c)
        g = [n for n in g if c.leaf[n] <= c.anchor]
        self.r.shuffle(g)
        g = g[:self.r.randint(1, 2)]
        v, exact = sum(n.v for n in g), self.r.random() < 0.6
        if v > 8:
            b = self.build(None, None, ("third", len(self.builds)), v - 2 if exact else v // 2, 0, c, [], g, exact)
            self.builds.append(b)
            if self.r.random() < 0.8:
                c.mine(b.versions)

    def step(self):
        r, i = self.r, self.r.randrange(2)
        u = r.random()
        c = self.c.prefix(self.c.tip + 1 - (r.randint(1, 20) if u < 0.16 else 0)) if u < 0.92 else self.chains[-1].prefix(1 << 30)
        ev = r.choices(range(12), (3, 5, 2, 4, 3, 2, 2, 1, 1, 1, 1, 1))[0]
        if ev == 0 and len(self.asks) < 5:
            self.prune(i, c)
            self.asks.append((r.randint(50, 2500), self.extra()))
            if not self.request(i, c, len(self.asks) - 1):
                self.asks.pop()
        elif ev == 1 and self.asks:
            self.retry(i, c, r.randrange(len(self.asks)))
        elif ev == 2 and self.builds:
            b = r.choice(self.builds)
            if not self.prove(b, c) and self.alive(b) and not b.cancel:
                self.retry(b.host, c, b.debt)
        elif ev == 3:
            self.block(self.c, 0.3)
        elif ev == 4:
            for _ in range(r.randint(60, 149) if r.random() < 0.125 else r.randint(1, 24)):
                self.c.mine()
        elif ev == 5:
            old, top = self.c, self.c.tip
            self.c = old.prefix(top + 1 - r.randint(1, self.depth))
            self.chains = [self.c] + self.chains[1:] + [old]
            lost = [n for n in old.leaf if n.maker is None and n not in self.c.leaf]
            while self.c.tip <= top:
                if lost and r.random() < 0.3:
                    self.c.mine(receipts=[lost.pop()])
                else:
                    self.block(self.c, 0.2 if r.random() < 0.3 else 0)
        elif ev == 6 and self.builds:
            self.third_copy()
        elif ev == 7:
            self.c.mine(receipts=[self.receipt()])
        elif ev == 8 and self.lossy:
            self.lose(i, [Entry(e.rid, e.b, e.seen) for e in self.logs[1 - i]], "lost")
            for e, o in zip(self.logs[i], self.logs[1 - i]):
                e.top = o.top
            self.restart(i)
        elif ev == 9 and self.lossy:
            self.lose(i, [e for e in self.logs[i] if r.random() < 0.6], "lost")
        elif ev == 10 and self.lossy and self.images[i]:
            self.lose(i, list(r.choice(self.images[i])), "lost")
            self.restart(i)
        elif ev == 11 and self.lossy:
            if r.random() < 0.5:
                self.lose(i, [], "lost")
                self.restart(i)
            self.read(i, c)
        self.images[i].append(list(self.logs[i]))

    def restart(self, i):
        for b in self.builds:
            b.dropped |= b.host == i

    def play(self):
        for _ in range(STEPS):
            self.step()
        self.census()
        self.n["runs"] += 1
        self.n["runs that can pay twice"] += bool(self.twice)
        self.n.update("twice, " + x for x in self.twice.values())
        return self.lossy, self.n
