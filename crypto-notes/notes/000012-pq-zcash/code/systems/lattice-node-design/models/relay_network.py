#!/usr/bin/env python3
"""Networks of relays under rule SV, with wallets, block provers, reorganizations and attackers: the runs of
Appendix F (relay), Section 5. The relay is in relay.py, and the output is in relay_network.out.

Blocks come at random, 75 s apart on average. A reorganization replaces the last d blocks by d + 1 empty ones.
A payment's wait is the height at which the final chain holds it, less the tip at its release."""
import sys
from itertools import count
from multiprocessing import Pool
from random import Random
from statistics import median

from relay import CHOSEN, INTERVAL, Block, Clock, Relay, Version, default_anchor, default_expiry

START = 200  # the height at which a run begins
ATTACKS = 'junk', 'stall', 'hog', 'bump', 'cycle', 'barrier'


class Payment:
    """An honest wallet's payment. It is offered again every 8 blocks over a fresh link, and renewed once."""

    def __init__(self, net, rung, cells):
        self.net, self.txid, self.released = net, next(net.ids), net.tip
        h = default_anchor(net.tip)
        notes = [next(net.ids) for _ in range(2 * cells)]
        self.v = Version(self.txid, notes, default_expiry(h), rung, cells, net.chain[h])
        self.renew_at = self.v.x - 11 + net.rng.randrange(5)
        self.last, self.link = self.v.x + 64, None
        self.send()

    def mined(self):
        return self.net.shown.get(('fee', self.txid))

    def send(self):
        self.sent = self.net.tip
        self.hang_up()
        relay = self.net.rng.choice(self.net.relays)
        self.link = relay.connect(self, False)
        relay.offer(self.link, self.v)

    def hang_up(self):
        if self.link:
            self.link.relay.disconnect(self.link)

    def new_tip(self):
        net, v = self.net, self.v
        if self.mined() or net.tip >= self.last:
            return self.hang_up()
        x, h = v.x, v.anchor.height
        if x < self.last and net.tip >= self.renew_at:
            x, h = self.last, v.x - 23
        if x != v.x or net.chain[h] is not v.anchor:
            self.v = Version(self.txid, v.notes, x, v.rung, v.cells, net.chain[h])
            self.send()
        elif net.tip - self.sent >= 8:
            self.send()

    def delay(self, v, is_object):
        return 1.0 if is_object else 0.2

    def serves(self, v, is_object):
        return True

    def offer_closed(self, link):
        if not link.parked:
            self.net.clock.after(0, link.relay.disconnect, link)

    def hear(self, v):
        pass

    def link_ended(self, link):
        pass


class Attacker:
    """Holds inbound links to every relay, and some addresses that relays may choose. It hears every entry.

    junk: offers invalid versions on rung 2.         stall: offers what it hears, and says 'busy' after 9.9 s.
    bump: offers a false bump of what it hears.      cycle: offers valid rivals on a few notes, on every rung.
    barrier: the barrier of Section 3.               flood: offers 4B valid versions per block, on one rung.
    hog: offers large invalid versions on rung 2, answers each stage after 9.9 s, and says 'busy' at the last."""

    def __init__(self, net, attacks, links, flood_rung=0):
        self.net, self.attacks, self.flood_rung = net, attacks, flood_rung
        self.links, self.heard, self.own, self.asked = {r: [] for r in net.relays}, set(), set(), 0
        self.hogs, self.behind = set(), 0  # behind: the relays that the last barrier cut off
        self.notes = [next(net.ids) for _ in range(max(1, net.B // 5))]
        for relay in net.relays:
            for _ in range(links):
                self.join(relay)
        if 'flood' in attacks:
            net.clock.after(0, self.flood)

    def join(self, relay, chosen=False):
        link = relay.connect(self, chosen)
        self.links[relay].append(link)
        if 'junk' in self.attacks:
            relay.offer(link, self.version([next(self.net.ids)], 2, valid=False))
        if 'hog' in self.attacks:
            self.hog(link)

    def hog(self, link):
        v = self.version([next(self.net.ids)], 2, self.net.B // 2, valid=False)
        self.hogs.add(v.txid)
        link.relay.offer(link, v)

    def link_ended(self, link):
        self.links[link.relay].remove(link)
        if not link.chosen:
            self.net.clock.after(5, self.join, link.relay)

    def version(self, notes, rung, cells=1, valid=True, txid=None, h=None):
        net = self.net
        h = default_anchor(net.tip) if h is None else h
        v = Version(txid or next(net.ids), notes, default_expiry(h), rung, cells, net.chain[h], valid)
        self.own.add(v.txid)
        return v

    def offer(self, v, relays, every_link=False):
        for relay in relays:
            links = self.links[relay]
            for link in list(links) if every_link else self.net.rng.sample(links, min(1, len(links))):
                relay.offer(link, v)

    def delay(self, v, is_object):
        self.asked += is_object
        stalls = is_object and v.txid not in self.own and 'stall' in self.attacks
        return 9.9 if stalls or v.txid in self.hogs else 0.1

    def serves(self, v, is_object):
        if not is_object:
            return True
        return v.txid not in self.hogs and (v.txid in self.own or not v.valid and 'stall' not in self.attacks)

    def offer_closed(self, link):
        if 'hog' in self.attacks and link.alive and not any(link.queue.values()):
            self.net.clock.after(0, self.hog, link)

    def hear(self, v):
        if v.vid in self.heard or v.txid in self.own:
            return
        self.heard.add(v.vid)
        if 'stall' in self.attacks:
            self.offer(v, self.net.relays, every_link=True)
        if 'bump' in self.attacks and v.rung < 2:
            false = Version(v.txid, v.notes, v.x, 2, v.cells, v.anchor, valid=False, tag='false')
            self.offer(false, self.net.relays, every_link=True)

    def flood(self):
        self.offer(self.version([next(self.net.ids)], self.flood_rung), self.net.relays)
        self.net.clock.after(self.net.rng.expovariate(4 * self.net.B / INTERVAL), self.flood)

    def new_tip(self):
        net = self.net
        if 'cycle' in self.attacks:
            self.notes = [next(net.ids) if n in net.shown else n for n in self.notes]
            for n in self.notes:
                for half in net.relays[::2], net.relays[1::2]:
                    txid = next(net.ids)
                    for rung in range(3):
                        net.clock.after(8 * rung, self.offer, self.version([n], rung, txid=txid), half)
        if 'barrier' in self.attacks and net.tip % 64 == 39:  # 24 blocks are left to the expiry tip + 24
            cells = max(1, net.B // 2)
            notes = [next(net.ids) for _ in range(4 * cells - 1)]
            near = [r for r in net.relays if not r.prover and any(l.far and l.peer.prover for l in r.links())]
            rest = [r for r in net.relays if not r.prover and r not in near]
            h = net.tip + 24 - 71  # the newest anchor whose default expiry is tip + 24
            self.offer(self.version(notes[:1], 0, h=h), net.provers)  # it bars the barrier there, and ends it
            self.offer(self.version(notes, 0, cells, h=h), near)
            self.behind = len(rest)
            for n in notes:
                txid = next(net.ids)
                for rung in range(3):
                    net.clock.after(8 * rung, self.offer, self.version([n], rung, txid=txid, h=h), rest)


class Network:
    def __init__(self, seed, relays=20, B=10, provers=4, load=0.3, blocks=200, attacks=(), links=4, addresses=3,
                 reorg=0, every=40, empty=0.0, sizes=(1,), rungs=(0,), flood_rung=0, vary_depth=False, warm=0):
        self.rng, self.clock, self.ids, self.B = Random(seed), Clock(), count(1), B
        self.chain, self.shown = [Block(None, [])], {}
        while self.tip < START:
            self.chain.append(Block(self.chain[-1], []))
        self.relays = [Relay(self, i, i < provers) for i in range(relays)]
        self.provers, self.load, self.stop, self.payments = self.relays[:provers], load, START + blocks, []
        self.reorg, self.every, self.vary_depth = reorg, every, vary_depth
        self.empty, self.sizes, self.rungs = empty, sizes, rungs
        self.attacker = Attacker(self, attacks, links, flood_rung) if attacks else None
        self.addresses = addresses if attacks else 0
        for _ in range(min(CHOSEN, relays - 1)):
            for r in self.relays:
                self.dial(r)
        self.clock.after(warm * INTERVAL, self.pay)
        self.clock.after(self.rng.expovariate(1 / INTERVAL), self.mine)

    @property
    def tip(self):
        return len(self.chain) - 1

    def dial(self, relay):
        have = [l.peer for l in relay.intakes[True].links]
        free = [r for r in self.relays if r is not relay and r not in have]
        free += (self.addresses - have.count(self.attacker)) * [self.attacker]
        peer = self.rng.choice(free)
        if peer is self.attacker:
            return peer.join(relay, chosen=True)
        near, far = relay.connect(peer, True), peer.connect(relay, False)
        near.far, far.far = far, near
        relay.list_pool(near)
        peer.list_pool(far)

    def pay(self):
        if self.tip < self.stop:
            self.payments.append(Payment(self, self.rng.choice(self.rungs), self.rng.choice(self.sizes)))
            mean = sum(self.sizes) / len(self.sizes)
            self.clock.after(self.rng.expovariate(self.load * self.B / mean / INTERVAL), self.pay)

    def mine(self):
        if self.reorg and self.tip % self.every == 0 and self.tip < self.stop:
            depth = self.rng.randint(1, self.reorg) if self.vary_depth else self.reorg
            for b in self.chain[-depth:]:
                for v in b.versions:
                    for k in v.keys:
                        del self.shown[k]
            del self.chain[-depth:]
            for _ in range(depth + 1):
                self.chain.append(Block(self.chain[-1], []))
        else:
            miner = self.rng.choice(self.provers)
            miner.follow(self.chain[-1])
            self.chain.append(Block(self.chain[-1], [] if self.rng.random() < self.empty else miner.template()))
            self.shown.update((k, self.tip) for v in self.chain[-1].versions for k in v.keys)
            miner.follow(self.chain[-1])
        for r in self.relays:
            self.clock.after(self.rng.uniform(0.2, 2), r.follow, self.chain[-1])
        self.clock.after(2, self.tell_wallets)
        self.clock.after(self.rng.expovariate(1 / INTERVAL), self.mine)

    def tell_wallets(self):
        for p in self.payments:
            p.new_tip()
        if self.attacker:
            self.attacker.new_tip()
        self.over = self.tip >= self.stop and all(p.mined() or self.tip >= p.last for p in self.payments)

    over = False

    def run(self):
        """Releases payments for the given number of blocks, and runs on until each is mined or has expired."""
        self.clock.run(lambda: self.over)
        result = {'waits': [p.mined() - p.released for p in self.payments if p.mined()],
                  'exceptions': sum(r.exceptions + (not r.theorem_in_holds()) for r in self.relays),
                  'asked': (self.attacker.asked if self.attacker else 0) / (self.tip - START) / len(self.relays),
                  'behind': self.attacker.behind if self.attacker else 0,
                  'entries': max(r.entries for r in self.relays) / (self.tip - START) / self.B}
        for rung in self.rungs:
            mine = [p for p in self.payments if p.v.rung == rung]
            result[rung] = len(mine), sum(not p.mined() for p in mine)
        result['lost'] = len(self.payments) - len(result['waits'])
        return result


def run(job):
    return Network(**job).run()


def random_network(seed, deep):
    """A network whose load, with what the attacker can have mined, stays under the room in its blocks."""
    rng = Random(seed)
    relays, B, empty = rng.randint(8, 40), rng.randint(5, 20), rng.uniform(0, 0.3)
    attacks = tuple(a for a in ATTACKS if rng.random() < 0.4)
    return dict(seed=seed, relays=relays, B=B, provers=rng.randint(1, relays // 4), empty=empty, blocks=130,
                load=rng.uniform(0.1, 0.5) * (1 - empty), attacks=attacks, links=rng.randint(1, 4),
                addresses=rng.randint(0, relays // 5), sizes=rng.choice(((1,), (1, 1, 2), (1, 1, 2, 3))),
                rungs=rng.choice(((0,), (0, 1, 2))), reorg=rng.choice((0, 8)) if not deep else 30,
                every=rng.randint(35, 60), vary_depth=True)


def summary(name, results):
    waits = [w for r in results for w in r['waits']]
    print('%-38s payments %5d  lost %d  median wait %g  longest %2d  asked %5.1f  exceptions %d'
          % (name, len(waits) + sum(r['lost'] for r in results), sum(r['lost'] for r in results), median(waits),
             max(waits), max(r['asked'] for r in results), sum(r['exceptions'] for r in results)))


def main(pool):
    shapes = dict(relays=8, B=5, provers=1), dict(relays=20, B=10, provers=2), dict(relays=40, B=20, provers=2)
    print('Scripted scenarios, each on 8, 20 and 40 relays with blocks of 5, 10 and 20 cells, at a load of 0.3 B.')
    print('The attacker has 4 inbound links to each relay, and 3 addresses that relays may choose.')
    print('Waits are in blocks. Exceptions are to Lemmas SV2 and SV4 and Theorem IN, at any relay.')
    print('Asked counts the objects that a relay requests from the attacker per block, in the worst run.')
    cases = [('no attack', {})] + [(a, dict(attacks=(a,))) for a in ATTACKS] + [('all six', dict(attacks=ATTACKS))]
    cases += [('reorganizations of depth %d%s' % (d, n), dict(reorg=d, attacks=a))
              for d in (8, 20) for n, a in (('', ()), (', all six', ATTACKS))]
    jobs = [dict(seed=100 * i + j, blocks=130, **s, **c)
            for i, (_, c) in enumerate(cases) for j, s in enumerate(shapes)]
    results = pool.imap(run, jobs)
    for name, _ in cases:
        three = [next(results) for _ in shapes]
        summary(name, three)
        if name == 'barrier':
            print('  relays behind the barrier:', ', '.join(str(r['behind']) for r in three))
    print('\nRandom networks with room.')
    for name, deep in ('30, depth up to 8', False), ('15, depth up to 30', True):
        summary(name, pool.map(run, [random_network(5000 * deep + s, deep) for s in range(15 if deep else 30)], 1))
    print('\nFloods of 4B versions per block, on 20 relays with B = 10, 12 seeds. Honest payments use 0.2 B.')
    print('They start 10 blocks into the flood and go on for 128. A run ends when each is mined, or its renewal has expired.')
    for rung in 0, 2:
        results = pool.map(run, [dict(seed=9000 + 100 * rung + s, attacks=('flood',), flood_rung=rung, load=0.2,
                                      rungs=(0, 2), blocks=138, warm=10) for s in range(12)], 1)
        for honest in 0, 2:
            shares = [100 * r[honest][1] / r[honest][0] for r in results]
            n, lost = (sum(r[honest][i] for r in results) for i in (0, 1))
            print('flood on rung %d, honest on rung %d: unmined %d of %d, %.0f%% (by seed, %.0f%% to %.0f%%)'
                  % (rung, honest, lost, n, 100 * lost / n, min(shares), max(shares)))
        print('  entries per block at the busiest relay: %.2f B; exceptions %d'
              % (max(r['entries'] for r in results), sum(r['exceptions'] for r in results)))


if __name__ == '__main__':
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as p:
        main(p)
