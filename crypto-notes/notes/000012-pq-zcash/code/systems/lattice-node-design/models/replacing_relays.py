#!/usr/bin/env python3
"""Why rule SV gossips single versions only (Appendix F (relay), Section 0): 20 relays that give up their single
versions for an aggregate, and the same relays when they ignore aggregates, as under rule SV. The output is in
replacing_relays.out.

An entry of a pool is a set of versions under one proof, and entries share no version and no note. A relay refuses
an entry that conflicts with a pooled one, and drops an entry whole when a block spends one of its notes in another
version. Three ways to replace are tried. 'covering' takes an entry in place of those that it contains, and 'larger'
in place of those that it overlaps, if it has more versions than each of them. 'cutting' is 'covering' for a relay
that proves: it cuts the conflicting versions out of an entry, where the others refuse or drop it whole, and we count
those cuts. Under 'single' an entry of more than one version changes nothing. Wallets send once, so the count is of
what the pools themselves lose."""
from random import Random

RELAYS, PEERS, MINERS, HONEST = 20, 8, 4, 30
OWN, RIVAL = ('a', 'own'), ('a', 'rival')  # the attacker's two versions, on one note


class Net:
    def __init__(self, rule, seed):
        self.rule, self.rng = rule, Random(seed)
        self.peers = [set() for _ in range(RELAYS)]
        for a in range(RELAYS):
            for b in self.rng.sample([b for b in range(RELAYS) if b != a], PEERS):
                self.peers[a].add(b)
                self.peers[b].add(a)
        self.pools, self.mined, self.fees, self.cuts = [set() for _ in range(RELAYS)], set(), 0, 0

    def accepts(self, relay, entry):
        """A version is a pair (note, name). Enters the entry if the rule allows it, and returns what entered."""
        pool = self.pools[relay]
        whole, held = entry, {n: name for e in pool for n, name in e}
        if self.rule == 'cutting':
            entry = frozenset((n, name) for n, name in entry if held.get(n, name) == name)
        notes = {n for n, _ in entry}
        if not entry or entry in pool or notes & {n for n, _ in self.mined} or (self.rule == 'single' and len(entry) > 1):
            return False
        met = {e for e in pool if notes & {n for n, _ in e}}
        if any(n in notes and (n, name) not in entry for e in met for n, name in e):
            return False
        if met and not (all(e < entry for e in met) if self.rule != 'larger' else len(entry) > max(map(len, met))):
            return False
        pool -= met
        pool.add(entry)
        self.cuts += entry != whole
        return entry

    def send(self, relays, *entries):
        """Offers the entries to the given relays in turn, and gossips until nothing moves."""
        moving = [(r, frozenset(e)) for e in entries for r in relays]
        while moving:
            taken = [(r, self.accepts(r, e)) for r, e in moving]
            moving = [(p, e) for r, e in taken if e for p in sorted(self.peers[r])]
            self.rng.shuffle(moving)

    def mine(self, versions):
        self.mined |= versions
        self.fees += sum(name != 'honest' for _, name in versions)
        spent = dict(versions)
        for i, pool in enumerate(self.pools):  # an entry that keeps only true versions is cut, at its holder's cost
            true = {e: frozenset((n, name) for n, name in e if spent.get(n, name) == name) for e in pool}
            alive = [t for e, t in true.items() if t == e or self.rule == 'cutting']
            self.cuts += sum(t != e and len(t) > 0 for e, t in true.items()) * (self.rule == 'cutting')
            self.pools[i] = {e - versions for e in alive if e - versions}

    def held(self, relays, honest):
        """The share of pairs of a relay and an unmined honest version where the version is pooled."""
        return sum(any(v in e for e in self.pools[r]) for r in range(relays) for v in honest) / (relays * len(honest))


def release(net, honest):
    for v in honest:
        net.send([net.rng.randrange(MINERS, RELAYS)], {v})


def poison(net, honest):
    """Merge everything with an own version, and hand its rival to one miner. The block holds it and five others.
    That miner refuses the aggregate, and so keeps its single versions."""
    release(net, honest)
    net.accepts(0, frozenset({RIVAL}))
    net.send(range(1, RELAYS), set(honest) | {OWN})
    net.send(sorted(net.peers[0]), {RIVAL})
    net.mine({RIVAL} | set(honest[:5]))
    return honest[5:]


def keep_out(net, honest):
    """Give every miner the rival. Merge each honest version with the own version as soon as one relay has it,
    ahead of that relay's own announcement. The miners refuse the aggregate, which conflicts with the rival."""
    for m in range(MINERS):
        net.accepts(m, frozenset({RIVAL}))
    merged = {OWN}
    for v in honest:
        first = net.rng.randrange(MINERS, RELAYS)
        net.accepts(first, frozenset({v}))
        merged.add(v)
        net.send(range(MINERS, RELAYS), merged)
        if frozenset({v}) in net.pools[first]:
            net.send(sorted(net.peers[first]), {v})
    net.mine({RIVAL})
    return honest


def shift(net, honest):
    """Offer merges of 9, 10 and 11 honest versions, each sharing one version with the merge before it."""
    release(net, honest)
    for lo, hi in (0, 9), (8, 18), (17, 28):
        net.send(range(RELAYS), set(honest[lo:hi]))
    return honest


if __name__ == '__main__':
    print('%d relays, of which %d mine, and %d honest versions; means over 20 seeds, but fees are the most in one seed' % (RELAYS, MINERS, HONEST))
    print('attack     rule      honest versions pooled: at all relays  at miners  fees paid  cuts forced')
    for attack in poison, keep_out, shift:
        for rule in 'covering', 'larger', 'cutting', 'single':
            held = mines = fees = cuts = 0
            for seed in range(20):
                net = Net(rule, seed)
                versions = attack(net, [(i, 'honest') for i in range(HONEST)])
                held += net.held(RELAYS, versions) / 20
                mines += net.held(MINERS, versions) / 20
                fees, cuts = max(fees, net.fees), cuts + net.cuts / 20
            print('%-10s %-9s %37.0f%% %9.0f%% %10d %12.0f' % (attack.__name__, rule, 100 * held, 100 * mines, fees, cuts))
