"""One relay under rule SV (Appendix A, Section 10), as an event-driven model. relay_network.py runs networks of them.

Modeled: S1 and S2 on anchors, expiries and shown keys, S3, S4, the intakes, draws, rival offers and parking of S5,
S6, S7 and the block lottery. Left out: byte budgets, uploads, aggregates, transparent transactions, proving time,
epochs and branches. An offer has two later stages here, the head and the object. Every peer has one request at a
time, since B/100 is below 1 at these sizes, and a parked offer wakes as soon as the record that bars it changes."""
from collections import defaultdict
from heapq import heappop, heappush
from math import ceil, log2

G, INTERVAL, CHOSEN = 128, 75.0, 8


def default_anchor(tip):
    return 8 * ((tip - 10) // 8)


def default_expiry(h):
    """The greatest x up to h + G with 64 | x + 1."""
    return 64 * ((h + G + 1) // 64) - 1


class Version:
    """A message: a version with its object. The notes and the fee slot of its txid are its keys."""
    __slots__ = 'txid notes x rung cells anchor valid vid keys'.split()

    def __init__(self, txid, notes, x, rung, cells, anchor, valid=True, tag=None):
        self.txid, self.notes, self.x, self.rung, self.cells = txid, notes, x, rung, cells
        self.anchor, self.valid = anchor, valid
        self.vid = txid, x, rung, tag
        self.keys = (('fee', txid),) + tuple(notes)


class Block:
    def __init__(self, parent, versions):
        self.parent, self.versions = parent, versions
        self.height = parent.height + 1 if parent else 0


class Clock:
    def __init__(self):
        self.now, self.queue, self.count = 0.0, [], 0

    def after(self, delay, f, *args):
        self.count += 1
        heappush(self.queue, (self.now + delay, self.count, f, args))

    def run(self, done):
        while not done():
            self.now, _, f, args = heappop(self.queue)
            f(*args)


class Record:
    __slots__ = 'v pooled evicted returned since waiters'.split()

    def __init__(self, v):
        self.v, self.pooled, self.evicted, self.returned, self.since, self.waiters = v, False, None, False, 0, []


class Offer:
    __slots__ = 'v link state reserved earliest waited asked'.split()  # state: new, head, open, asked, over, parked

    def __init__(self, v, link):
        self.v, self.link, self.state, self.reserved, self.waited = v, link, 'new', 0, False


class Link:
    """A relay's end of a connection. The peer answers requests, and far is the peer's end if it is a relay."""

    def __init__(self, relay, peer, chosen):
        self.relay, self.peer, self.chosen, self.far, self.alive = relay, peer, chosen, None, True
        self.queue, self.next, self.busy, self.due = defaultdict(list), None, False, []
        self.heads, self.parked, self.asked, self.live = 0, 0, {}, []


class Intake:
    """Admits rho cells per block interval. It draws while it has room for one cell, and a larger version takes it
    into debt. A draw reserves its cells, which come back unless the version enters."""

    def __init__(self, rho):
        self.rho, self.tokens, self.time, self.timer, self.links = rho, rho, 0.0, False, []

    def refill(self, now):
        self.tokens = min(self.rho, self.tokens + (now - self.time) * self.rho / INTERVAL)
        self.time = now


class Relay:
    def __init__(self, net, name, prover):
        self.net, self.name, self.prover, self.rng, self.clock = net, name, prover, net.rng, net.clock
        self.N, self.rho = 16 * net.B, 2 * net.B
        self.chain, self.shown = list(net.chain), dict(net.shown)
        self.intakes = {True: Intake(self.rho), False: Intake(self.rho)}
        self.records, self.by_vid, self.by_x = defaultdict(list), {}, defaultdict(list)
        self.pool, self.lost, self.kept = [{}, {}, {}], {}, {}
        self.open, self.drawn, self.wake = defaultdict(list), defaultdict(int), defaultdict(list)
        # The terms of Theorem IN, and the exceptions to it and to Lemmas SV2 and SV4.
        self.made = self.entries = self.mined = self.reorg_lost = self.exceptions = 0
        self.used = set()

    @property
    def tip(self):
        return len(self.chain) - 1

    def pooled(self):
        return [r for rung in self.pool for r in rung.values()]

    def links(self):
        return self.intakes[True].links + self.intakes[False].links

    # S1 to S4. Each test returns 'ok', 'drop', or what bars the offer: a height, a record or both.

    def on_chain(self, block):
        return block.height <= self.tip and self.chain[block.height] is block

    def test_offer(self, v, least_left):
        h, tip = v.anchor.height, self.tip
        if h % 8 or v.x != default_expiry(h) or v.x - tip < least_left:
            return 'drop'
        if not self.on_chain(v.anchor) or tip - h < 8:
            return max(tip + 1, h + 8), None
        own = self.by_vid.get(v.vid)
        if own:
            if own.pooled or own.evicted is None or own.returned:
                return 'drop'
            if tip < own.evicted + 8:
                return own.evicted + 8, own
        return 'ok'

    def test(self, v, least_left):
        verdict = self.test_offer(v, least_left)
        if verdict != 'ok':
            return verdict
        if any(k in self.shown for k in v.keys):
            return 'drop'
        for k in v.keys:
            for r in self.records.get(k, ()):
                if r.v.vid != v.vid and not self.passes(v, r):
                    yields = r.v.x - (11 if r.v.txid == v.txid else 15)
                    return (yields if v.x > r.v.x and yields > self.tip else None), r
        return 'ok'

    def passes(self, v, r):
        w, same = r.v, r.v.txid == v.txid
        if same and v.x >= w.x and v.rung > w.rung:
            return True
        return (v.x > w.x and w.x - self.tip < (12 if same else 16)
                and (v.rung >= w.rung or not (r.pooled or same)))

    def least_left(self, link):
        return 2 if self.prover and link.chosen else 24

    def unpool(self, r):
        del self.pool[r.v.rung][r.v.vid]
        r.pooled = False
        self.lost[r.v.vid] = self.clock.now
        self.wake_waiters(r)

    def enter(self, v, source=None):
        r = self.by_vid.get(v.vid)
        passed = {id(p): p for k in v.keys for p in self.records[k] if p.pooled}
        if r:
            r.returned = True
            self.exceptions += bool(passed)  # Lemma SV4
        else:
            r = self.by_vid[v.vid] = Record(v)
            self.by_x[v.x].append(r)
            self.made += 1
            self.used.update((n, v.x) for n in v.notes)
            for k in v.keys:
                self.records[k].append(r)
                self.check_l2(self.records[k])
        for p in passed.values():
            self.unpool(p)
        if sum(map(len, self.pool)) >= self.N:
            self.evict()
        r.v, r.pooled, r.since = v, True, self.tip
        self.pool[v.rung][v.vid] = r
        self.entries += 1
        for k in v.keys:
            for o in list(self.open.get(k, ())):
                self.close(o)
        for link in self.links():
            if link is not source:
                self.clock.after(self.rng.uniform(0.1, 2), self.announce, link, v)

    def check_l2(self, rs):
        xs = [r.v.x for r in rs]
        self.exceptions += (len(rs) > 6 or max(map(xs.count, xs)) > 3 or sum(x - self.tip >= 16 for x in xs) > 3)

    def evict(self):
        rung = self.rng.choices((0, 1, 2), [len(p) / 2 ** i for i, p in enumerate(self.pool)])[0]
        r = self.rng.choice(list(self.pool[rung].values()))
        if r.evicted is None:
            r.evicted = self.tip
        self.unpool(r)

    def end(self, r):
        if self.by_vid.get(r.v.vid) is not r:
            return
        if r.pooled:
            self.unpool(r)
        del self.by_vid[r.v.vid]
        for k in r.v.keys:
            self.records[k].remove(r)
            if not self.records[k]:
                del self.records[k]
        self.wake_waiters(r)

    def theorem_in_holds(self):
        bound = 6 * self.mined + 3 * len(self.used) + self.reorg_lost + len(self.by_vid)
        return self.entries <= 2 * self.made and self.made <= bound

    # S5.

    def connect(self, peer, chosen):
        link = Link(self, peer, chosen)
        self.intakes[chosen].links.append(link)
        return link

    def disconnect(self, link):
        if not link.alive:
            return
        link.alive = False
        self.intakes[link.chosen].links.remove(link)
        for o in list(link.live):
            self.close(o)
        if link.far:
            link.far.relay.disconnect(link.far)
        else:
            link.peer.link_ended(link)
        if link.chosen:
            self.clock.after(1, self.net.dial, self)

    def offer(self, link, v):
        if link.alive:
            self.take(Offer(v, link))

    def take(self, o):
        if self.screen(o, self.test_offer(o.v, self.least_left(o.link))):
            o.state = 'new'
            o.link.queue[o.v.rung, o.v.cells].append(o)
            if not o.link.busy:
                self.pump(o.link.chosen)

    def screen(self, o, verdict):
        """Drops or parks an offer that fails a test."""
        if verdict == 'ok':
            return True
        o.state = 'over'
        if verdict != 'drop' and o.link.parked < 2 * self.N:
            height, record = verdict
            o.state = 'parked'
            o.link.parked += 1
            if height is not None:
                self.wake[height].append(o)
            if record:
                record.waiters.append(o)
        return False

    def unpark(self, offers):
        for o in offers:
            if o.state == 'parked':
                o.state = 'over'
                o.link.parked -= 1
                self.clock.after(0, self.offer, o.link, o.v)

    def wake_waiters(self, r):
        waiters, r.waiters = r.waiters, []
        self.unpark(waiters)

    def next_offer(self, link):
        """The peer's next offer, drawn with weight 2^r / cells among those that still pass."""
        o, link.next = link.next, None
        while True:
            if o is None:
                kinds = [k for k, q in link.queue.items() if q]
                if not kinds:
                    return None
                q = link.queue[self.rng.choices(kinds, [len(link.queue[k]) * 2 ** k[0] / k[1] for k in kinds])[0]]
                i = self.rng.randrange(len(q))
                q[i], q[-1] = q[-1], q[i]
                o = q.pop()
            verdict = self.test_offer(o.v, self.least_left(link))
            if verdict == 'ok' and link.asked.get(o.v.vid) == self.tip:
                verdict = self.tip + 1, None
            if self.screen(o, verdict):
                link.next = o
                return o
            o = None

    def pump(self, chosen, timer=False):
        intake = self.intakes[chosen]
        if intake.timer and not timer:
            return
        intake.timer = False
        intake.refill(self.clock.now)
        cap = 18 * self.rho / INTERVAL if chosen else 1
        while True:
            ready = [l for l in intake.links if not l.busy and l.heads < cap and self.next_offer(l)]
            if not ready:
                return
            if intake.tokens < 1:
                intake.timer = True
                self.clock.after((1 - intake.tokens) * INTERVAL / self.rho + 1e-6, self.pump, chosen, True)
                return
            link = self.rng.choices(ready, [1 / l.next.v.cells for l in ready])[0]
            o = link.next
            need = 0 if self.drawn[o.v.vid] else o.v.cells  # copies of one version share a reservation
            intake.tokens -= need
            o.reserved, o.state, link.next = need, 'head', None
            self.drawn[o.v.vid] += 1
            link.heads += o.v.cells if chosen else 1
            link.asked[o.v.vid] = self.tip
            link.live.append(o)
            self.request(o, self.got_head)

    def request(self, o, then):
        o.link.busy = True
        delay = o.link.peer.delay(o.v, then == self.got_object)
        self.clock.after(min(delay, 10), self.answer, o, then, delay >= 10)

    def answer(self, o, then, silent):
        link = o.link
        link.busy = False
        if silent:
            return self.disconnect(link)
        if o.state in ('head', 'asked'):
            if link.peer.serves(o.v, then == self.got_object):
                then(o)
            else:
                self.close(o)
        self.serve_due(link)

    def serve_due(self, link):
        while link.due and not link.busy:
            self.ask(link.due.pop(0))
        if not link.busy:
            self.pump(link.chosen)

    def rivals(self, o):
        return {id(p): p for k in o.v.keys for p in self.open.get(k, ()) if p is not o}.values()

    def got_head(self, o):
        verdict = self.test(o.v, self.least_left(o.link))
        if verdict != 'ok':
            return self.close(o, verdict)
        older = self.rivals(o)
        if o.link.chosen:
            m = len({p.link for p in older if p.link.chosen and p.link is not o.link})
            m += any(p.state == 'asked' and not p.link.chosen for p in older)
            delay, o.earliest = 2 * m, self.clock.now
        else:
            m = len({p.link for p in older})
            delay, o.earliest = 2 * (1 + ceil(log2(m + 1))), self.clock.now + 2
        o.state = 'open'
        for k in o.v.keys:
            self.open[k].append(o)
        self.clock.after(delay, self.fall_due, o)

    def fall_due(self, o):
        if o.state != 'open' or o in o.link.due:
            return
        if not o.waited:
            o.waited = True
            fresh = [p.asked for p in self.rivals(o) if p.state == 'asked' and self.clock.now - p.asked < 2
                     and (o.link.chosen or p.link.chosen)]
            if fresh:
                return self.clock.after(max(fresh) + 2 - self.clock.now, self.fall_due, o)
        if o.link.busy:
            o.link.due.append(o)
        else:
            self.ask(o)

    def ask(self, o):
        if o.state != 'open':
            return
        verdict = self.test(o.v, self.least_left(o.link))
        if verdict != 'ok':
            return self.close(o, verdict)
        o.state, o.asked = 'asked', self.clock.now
        self.request(o, self.got_object)

    def got_object(self, o):
        verdict = self.test(o.v, self.least_left(o.link))
        if verdict != 'ok':
            return self.close(o, verdict)
        if not o.v.valid:
            return self.disconnect(o.link)  # Dec fails, and the peer is charged
        self.intakes[o.link.chosen].tokens -= o.v.cells
        self.close(o)
        self.enter(o.v, o.link)

    def close(self, o, verdict='drop'):
        """Ends a drawn offer, and brings forward the rivals that have no older one left."""
        if o.state not in ('head', 'open', 'asked'):
            return
        link, was_open = o.link, o.state != 'head'
        self.intakes[link.chosen].tokens += o.reserved
        link.heads -= o.v.cells if link.chosen else 1
        link.live.remove(o)
        self.drawn[o.v.vid] -= 1
        if not self.drawn[o.v.vid]:
            del self.drawn[o.v.vid]
        self.screen(o, verdict)
        if was_open:
            for k in o.v.keys:
                self.open[k].remove(o)
                if not self.open[k]:
                    del self.open[k]
            for p in self.rivals(o):
                if p.state == 'open' and all(self.open[k][0] is p for k in p.v.keys):
                    self.clock.after(max(0, p.earliest - self.clock.now), self.fall_due, p)
        link.peer.offer_closed(link)
        self.clock.after(0, self.pump, link.chosen)

    # S6: the relay as a peer.

    def announce(self, link, v):
        if link.far:
            link.far.relay.offer(link.far, v)
        elif link.alive:
            link.peer.hear(v)

    def list_pool(self, link):
        for r in self.pooled():
            if r.since < self.tip - 1:
                self.clock.after(self.rng.uniform(0.1, 2), self.announce, link, r.v)

    def delay(self, v, is_object):
        return self.rng.uniform(0.2, 0.6) if is_object else self.rng.uniform(0.05, 0.2)

    def serves(self, v, is_object):
        r = self.by_vid.get(v.vid)
        return bool(r and r.pooled and r.v is v) or self.clock.now - self.lost.get(v.vid, -99) < 10

    def offer_closed(self, link):
        pass

    # Blocks and S7.

    def follow(self, head):
        """Moves to the chain that ends in head, if it is longer."""
        if head.height <= self.tip:
            return
        new, b = [], head
        while not self.on_chain(b):
            new.append(b)
            b = b.parent
        dropped, old_tip = self.chain[b.height + 1:], self.tip
        del self.chain[b.height + 1:]
        for d in dropped:
            for v in d.versions:
                for k in v.keys:
                    del self.shown[k]
        for n in reversed(new):
            self.connect_block(n)
        if dropped:
            self.reorganize(dropped)
        for t in range(old_tip + 1, self.tip + 1):
            for r in self.by_x.pop(t, ()):
                self.end(r)
            self.unpark(self.wake.pop(t, ()))
        self.lost = {vid: t for vid, t in self.lost.items() if self.clock.now - t < 10}
        self.kept = {vid: kv for vid, kv in self.kept.items() if kv[1] > self.tip - 10}
        for link in self.links():
            link.asked.clear()
            if self.tip % 8 == 0 and not link.chosen:
                self.list_pool(link)

    def connect_block(self, block):
        self.chain.append(block)
        for v in block.versions:
            self.mined += 4 * v.cells
            own = self.by_vid.get(v.vid)
            if own and own.pooled:
                self.kept[v.vid] = own.v, block.height
            for k in v.keys:
                self.shown[k] = block.height
                for r in list(self.records.get(k, ())):
                    self.end(r)

    def reorganize(self, dropped):
        dead = [r for r in self.by_vid.values() if not self.on_chain(r.v.anchor)]
        txids = {r.v.txid for r in dead}
        dead += [r for r in self.by_vid.values() if r.v.txid in txids and not r.pooled and r not in dead]
        self.reorg_lost += len(dead)
        for r in dead:
            self.end(r)
        for d in dropped:
            for v in d.versions:
                if v.vid in self.kept:
                    mine = self.kept[v.vid][0]
                    if self.test(mine, 1) == 'ok':
                        del self.kept[v.vid]
                        self.enter(mine)
                else:
                    for link in self.intakes[True].links:
                        self.clock.after(3, self.offer, link, v)

    def template(self):
        """The lottery: sort keys Exp(1) * cells / 2^r, and the block is filled from the least key up."""
        room, out = self.net.B, []
        for _, _, v in sorted((self.rng.expovariate(1) * r.v.cells / 2 ** r.v.rung, i, r.v)
                              for i, r in enumerate(self.pooled())):
            assert self.on_chain(v.anchor) and v.x - G <= self.tip < v.x and not any(k in self.shown for k in v.keys)
            if v.cells <= room:
                room -= v.cells
                out.append(v)
        return out
