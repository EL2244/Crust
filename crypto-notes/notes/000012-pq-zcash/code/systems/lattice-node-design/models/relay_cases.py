#!/usr/bin/env python3
"""Tests of relay.py against clauses S1 to S7 and the lottery, and controls showing that the counts of exceptions
in relay_network.py notice a broken clause. The output is in relay_cases.out."""
from relay import INTERVAL, Block, Relay, Version, default_anchor, default_expiry
from relay_network import Network


def fresh(tip=200, B=1):
    net = Network(1, relays=2, B=B, provers=1)
    relay = net.relays[1]
    advance(relay, tip)
    return relay


def advance(relay, tip, versions=()):
    while relay.tip < tip:
        relay.follow(Block(relay.chain[-1], list(versions)))
        versions = ()


def version(relay, txid, note, rung=0, x=255, cells=1, valid=True):
    h = max(h for h in range(0, relay.tip - 7, 8) if default_expiry(h) == x)
    return Version(txid, [note], x, rung, cells, relay.chain[h], valid)


def offer(relay, v, least=24):
    ok = relay.test(v, least) == 'ok'
    if ok:
        relay.enter(v)
    return ok


def check(name, got, want):
    print('%-74s %s' % (name, 'ok' if got == want else 'FAILED: %r' % (got,)))
    assert got == want


r = fresh()
check('the default version has between G - 74 and G - 11 blocks left',
      [f(default_expiry(default_anchor(t)) - t for t in range(200, 264)) for f in (min, max)], [54, 117])
check('a first version enters', offer(r, version(r, 1, 'n')), True)
check('it does not enter twice', offer(r, version(r, 1, 'n')), False)
check('another txid on its note is barred, even on rung 2', offer(r, version(r, 2, 'n', 2)), False)
check('a bump passes, and only the bump is pooled', (offer(r, version(r, 1, 'n', 1)), len(r.pooled())), (True, 1))
check('the bumped version does not come back', offer(r, version(r, 1, 'n')), False)
advance(r, 239)
check('a rebuild is barred at 16 blocks left', offer(r, version(r, 2, 'n', 1, 319)), False)
advance(r, 240)
check('at 15 left it is barred on a lower rung', offer(r, version(r, 2, 'n', 0, 319)), False)
check('at 15 left a renewal is still barred', offer(r, version(r, 1, 'n', 1, 319)), False)
check('at 15 left the rebuild passes on the same rung', offer(r, version(r, 2, 'n', 1, 319)), True)
advance(r, 244)
check('the renewal cannot pass the rebuild', offer(r, version(r, 1, 'n', 2, 319)), False)
advance(r, 255)
check('records end at their expiry', len(r.records['n']), 1)

r = fresh()
offer(r, version(r, 1, 'n', 1))
advance(r, 243)
check('a renewal is barred at 12 blocks left', offer(r, version(r, 1, 'n', 1, 319)), False)
check('and is parked until 11 are left', r.test(version(r, 1, 'n', 1, 319), 24)[0], 244)
advance(r, 244)
check('at 11 left it is barred on a lower rung', offer(r, version(r, 1, 'n', 0, 319)), False)
check('and passes on the same rung', offer(r, version(r, 1, 'n', 1, 319)), True)

check('a bump cannot lower the expiry', offer(r, version(r, 1, 'n', 2), 2), False)
r = fresh(208)
offer(r, version(r, 1, 'n'))
check('it can raise it', offer(r, version(r, 1, 'n', 1, 319)), True)

r = fresh()
offer(r, version(r, 1, 'n', 2))
r.evict()
check('an evicted version still bars its note', offer(r, version(r, 2, 'n', 2)), False)
advance(r, 244)
check('at 11 left a renewal does not pass it on a lower rung', offer(r, version(r, 1, 'n', 0, 319)), False)
check('a rebuild does', offer(r, version(r, 2, 'n', 0, 319)), True)
check('the evicted version cannot then return', offer(r, version(r, 1, 'n', 2), 2), False)

r = fresh(231)
check('a version enters with 24 blocks left', offer(r, version(r, 1, 'a')), True)
check('an anchor 7 deep is parked', r.test(Version(3, ['c'], 319, 0, 1, r.chain[224]), 24), (232, None))
advance(r, 232)
check('an anchor 8 deep is not', r.test(Version(3, ['c'], 319, 0, 1, r.chain[224]), 24), 'ok')
check('an anchor off the multiples of 8 is dropped', r.test(Version(3, ['c'], 319, 0, 1, r.chain[220]), 24), 'drop')
check('with 23 left it is dropped', offer(r, version(r, 2, 'b')), False)
check('a block prover takes it from a chosen peer', offer(r, version(r, 2, 'b'), 2), True)
check('an expiry that is not the default is dropped', r.test(Version(3, ['c'], 319, 0, 1, r.chain[184]), 24), 'drop')

r = fresh()
vs = [version(r, i, i) for i in range(17)]
for v in vs:
    offer(r, v)
out = [v for v in vs if not r.by_vid[v.vid].pooled]
check('the 17th entry of a pool of 16 evicts one other', (len(out), out[0] is vs[-1]), (1, False))
advance(r, 207)
check('the evicted version waits 8 tips', offer(r, out[0]), False)
advance(r, 208)
check('and then returns', offer(r, out[0]), True)
r.unpool(r.by_vid[out[0].vid])
advance(r, 220)
check('but only once', offer(r, out[0]), False)


def shares(trials, draw):
    """How often each of three versions is drawn, in sevenths."""
    got = [draw() for _ in range(trials)]
    return [round(7 * got.count(i) / trials) for i in range(3)]


def evicted(relay):
    relay.pool, relay.by_vid = [{}, {}, {}], {}
    relay.records.clear()
    for rung in range(3):
        offer(relay, version(relay, rung, rung, rung))
    relay.evict()
    return [bool(p) for p in relay.pool].index(False)


r = fresh()
r.intakes[True].links.clear(), r.intakes[False].links.clear()
check('eviction has the weights 4 : 2 : 1 on rungs 0, 1, 2', shares(7000, lambda: evicted(r)), [4, 2, 1])
r = fresh()
for rung in range(3):
    offer(r, version(r, rung, rung, rung))
check('the lottery has the weights 1 : 2 : 4', shares(7000, lambda: r.template()[0].rung), [1, 2, 4])
r = fresh(B=4)
for i, cells in enumerate((4, 2, 1)):
    offer(r, version(r, i, i, cells=cells))
check('and one over the cells', shares(7000, lambda: r.template()[0].txid), [1, 2, 4])

r = fresh()
v, w = version(r, 1, 'n'), version(r, 2, 'n')
offer(r, v)
fork = r.chain[-1]
advance(r, 201, [v])
check('a block that shows a key ends the record', len(r.by_vid), 0)
check('and bars the key', offer(r, w), False)
r.follow(Block(Block(fork, []), []))
check('after a reorganization the kept version is pooled again', [p.v for p in r.pooled()], [v])
deep = r.chain[v.anchor.height - 1]
for _ in range(30):
    deep = Block(deep, [])
r.follow(deep)
check('a reorganization below its anchor ends the record', len(r.by_vid), 0)

r = fresh()
offer(r, Version(1, ['n'], 255, 0, 1, r.chain[176]))
offer(r, Version(1, ['n'], 255, 1, 1, r.chain[184]))
deep = r.chain[180]
for _ in range(30):
    deep = Block(deep, [])
r.follow(deep)
check('and the unpooled records of its txid', len(r.by_vid), 0)

for depth, want in (10, 1), (11, 0):
    r = fresh()
    offer(r, version(r, 1, 'n'))
    fork = r.chain[-1]
    advance(r, 200 + depth, [r.pooled()[0].v])
    for _ in range(depth + 1):
        fork = Block(fork, [])
    r.follow(fork)
    check('versions pooled again when %d blocks are dropped: %d' % (depth, want), len(r.pooled()), want)


class Peer:
    """Answers a request for a head at once, and for an object after the given time. It notes when it is asked."""

    def __init__(self, relay, chosen, wait=9, serves=False):
        self.relay, self.wait, self.has, self.asked, self.heard = relay, wait, serves, [], []
        self.link = relay.connect(self, chosen)

    def delay(self, v, is_object):
        if is_object:
            self.asked.append(round(self.relay.clock.now, 3))
        return self.wait if is_object else 0

    def serves(self, v, is_object):
        return self.has or not is_object

    def hear(self, v):
        self.heard.append(v)

    offer_closed = link_ended = lambda self, link: None


def quiet(B=10):
    """A relay with no other peers and no events to come."""
    relay = fresh(B=B)
    relay.intakes[True].links.clear(), relay.intakes[False].links.clear()
    relay.clock.queue.clear()
    relay.net.dial = lambda relay: None
    return relay


def run(relay, seconds):
    end = relay.clock.now + seconds
    relay.clock.after(seconds, lambda: None)
    relay.clock.run(lambda: relay.clock.now >= end)


def rivals(kinds, **first):
    """Peers of the given kinds offer rival versions, 0.1 s apart. Returns the peers after 30 s."""
    relay = quiet()
    peers = [Peer(relay, k == 'c', **(first if i == 0 else {})) for i, k in enumerate(kinds)]
    for i, p in enumerate(peers):
        relay.clock.after(i / 10, relay.offer, p.link, version(relay, i, 'n'))
    run(relay, 30)
    return peers


asked = lambda peers: [p.asked for p in peers]
check('inbound rivals fall due after 2, 4, 6 and 6 s', asked(rivals('iiii')), [[2], [4.1], [6.2], [6.3]])
check('chosen rivals after 0, 2 and 4 s', asked(rivals('ccc')), [[0], [2.1], [4.2]])
check('a chosen offer does not wait for an inbound one not yet asked', asked(rivals('ic')), [[2.1], [0.1]])
check('an inbound offer is brought forward, but not under 2 s', asked(rivals('ci', wait=0.5)), [[0], [2.1]])
check('an entry cancels its rivals', asked(rivals('ci', wait=0.5, serves=True)), [[0], []])
check('10 s of silence ends the link', [p.link.alive for p in rivals('ci', wait=10)], [False, True])

r = quiet()
p = Peer(r, False, 1, True)
r.offer(p.link, version(r, 1, 'n', valid=False))
run(r, 5)
check('an invalid object ends the link and leaves no record', (p.link.alive, len(r.by_vid)), (False, 0))
p = Peer(r, False, 1)
for _ in range(2):
    r.offer(p.link, version(r, 1, 'n'))
    run(r, 5)
check('a peer is asked for a vid once per tip', len(p.asked), 1)
advance(r, 201)
run(r, 5)
check('and again at the next', len(p.asked), 2)

r = quiet()
p, q = Peer(r, True, 0.01, True), Peer(r, False)
for i in range(200):
    r.offer(p.link, version(r, i, i))
run(r, 3 * INTERVAL)
check('an intake admits 2B cells at once, and 2B per interval after that', round(r.entries / 20), 4)
check('entries are announced to the other peers', len(q.heard) > 70, True)

r = quiet()
p = Peer(r, True, 0.01, True)
for i in range(15000):
    r.offer(p.link, version(r, i, i, rung=i % 3))
run(r, 35 * INTERVAL)
got = [v.v.rung for v in r.by_vid.values()]
check("a peer's next offer is drawn with weight 2^r", [round(7 * got.count(i) / len(got)) for i in range(3)], [1, 2, 4])

r = quiet()
first, p = Peer(r, True), Peer(r, False)
r.offer(first.link, version(r, 1, 'a'))
for i in range(3):
    r.offer(p.link, version(r, 2 + i, i))
run(r, 1)
check('an inbound peer has one open head', len(p.link.live), 1)
late = Peer(r, True)
run(r, 2)
r.offer(late.link, version(r, 9, p.link.live[0].v.notes[0]))
run(r, 5)
check('a chosen offer waits 2 s behind an inbound request', late.asked, [5])
for i in range(400):
    r.offer(p.link, Version(100 + i, [100 + i], 319, 0, 1, r.chain[200]))
check('a peer has at most 2N parked offers', p.link.parked, 2 * r.N)
least = [[r.least_left(x.link) for x in (first, p)] for r.prover in (False, True)]
check('24 blocks left are asked, or 2 by a prover of a chosen peer', least, [[24, 24], [2, 24]])

r = quiet()
v, chosen, inbound = version(r, 1, 'n'), Peer(r, True), Peer(r, False)
advance(r, 206)
offer(r, v)
advance(r, 207)
offer(r, version(r, 2, 'm'))
run(r, 5)
chosen.heard, inbound.heard = [], []
advance(r, 208)
run(r, 5)
check('every 8 blocks inbound peers hear what was pooled 2 tips ago', (chosen.heard, inbound.heard), ([], [v]))
r.unpool(r.by_vid[v.vid])
run(r, 9)
served = r.serves(v, True)
run(r, 2)
check('a lost version is served for 10 s', (served, r.serves(v, True)), (True, False))

r = quiet()
v, w, p = version(r, 1, 'n'), version(r, 2, 'm'), Peer(r, True, 0.1, True)
advance(r, 231)
offer(r, v)
advance(r, 250)
fork = r.chain[-1]
advance(r, 251, [v, w])
r.follow(Block(Block(fork, []), []))
check('a kept version enters again with 3 blocks left', [x.v for x in r.pooled()], [v])
r = quiet()
w, p, fork = version(r, 2, 'm'), Peer(r, True, 0.1, True), r.chain[-1]
advance(r, 201, [w])
r.follow(Block(Block(fork, []), []))
run(r, 10)
check("the relay asks its peers for the block's other versions", [x.v for x in r.pooled()], [w])

r = quiet()
small, large = Peer(r, True, 0.01, True), Peer(r, True, 0.01, True)
for i in range(4000):
    r.offer(small.link, version(r, i, i))
    r.offer(large.link, version(r, -i - 1, -i - 1, cells=4))
run(r, 300 * INTERVAL)
check('under load a peer is drawn with weight one over the cells', round(len(small.asked) / len(large.asked)), 4)


def exceptions(**job):
    return Network(**job).run()['exceptions']


cycle = dict(seed=2, relays=8, B=5, provers=1, blocks=40, attacks=('cycle',), empty=0.7, load=0.1)
flood = dict(seed=2, relays=8, B=2, provers=1, blocks=40, attacks=('flood',), load=0.1)
check('control: no exception with the rules intact', (exceptions(**cycle), exceptions(**flood)), (0, 0))
passes = Relay.passes
Relay.passes = lambda self, v, r: v.rung >= r.v.rung
check('control: exceptions if any txid may bump', exceptions(**cycle) > 0, True)
Relay.passes = passes

r = fresh()
v = version(r, 1, 'n')
for tip in 208, 216, 224:
    offer(r, v)
    r.by_vid[v.vid].returned = False
    r.evict()
    advance(r, tip)
check('control: Theorem IN fails if returns are not limited', r.theorem_in_holds(), False)
r = fresh()
for txid in range(5):
    offer(r, version(r, txid, 'n'))
    r.end(r.pooled()[0])
check('control: and if records end with their versions', r.theorem_in_holds(), False)
r = fresh()
offer(r, version(r, 1, 'n'))
r.evict()
offer(r, version(r, 1, 'n', 1))
r.enter(version(r, 1, 'n'))
check('control: a return past a pooled version counts against Lemma SV4', r.exceptions, 1)
