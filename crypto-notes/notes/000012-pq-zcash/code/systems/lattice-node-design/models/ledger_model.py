#!/usr/bin/env python3
"""A model of the ledger under rule FX (Appendix E, windows and sync, Section 1), searched for double spends.

Hashes are ideal: a value is the tuple of its tag and inputs. Proofs are ideal: a spend passes if its fact is
true of the chain. The validator is K3 to K5 with a lag l, and it forgets an entry once its window is over.

Other versions only add entries and records, so a double spend needs just one note and two spends. The search
creates the note in every way (output, fee note or mint), and then tries every first and every second spend:
every expiry x, height t and anchor. The attacker may use any anchor below t, which is more than K2 allows.
The output is in ledger_model.out."""
from collections import namedtuple
from multiprocessing import Pool

# The variants. None is the rule as stated.
Z_LOWER, FWD_SHORT, BW_SHORT = 'z lowered by one', 'Fwd kept one block less', 'Bw kept one block less'
NO_BIRTH, BLOCK_EPOCH = 'no test e >= e0', "recorded under the block's epoch"
NO_TG0, NO_TG1, NO_CMF = 'tg0 not probed in Fwd', 'tg1 not probed in Fwd', 'cm_F not probed in Fwd'
FROM_E, BY_AGE = 'window computed as (j+1)E - 1 + l', 'window computed as an age of E + l + G'
OWN_LAG, AT_INSERT = 'entries of j use the lag of j', 'window fixed when an entry is inserted'


class Calendar:
    """Epochs and lags, as validators know them under one branch."""

    def __init__(self, E, lag, earlier=None, since=0):
        self.E, self.l, self.earlier = E, lag, earlier
        if earlier is None:
            self.U, self.j1, self.from_epoch = 0, 0, 0
            return
        self.from_epoch = earlier.epoch(since)
        if earlier.cl(self.from_epoch - 1) + 1 == since:      # K8: the new E counts from the start U of epoch j1
            self.U, self.j1 = since, self.from_epoch
        else:                                                 # inside an epoch only the lag can change
            assert E == earlier.E
            self.U, self.j1 = earlier.U, earlier.j1

    def epoch(self, x):
        return self.earlier.epoch(x) if x < self.U else self.j1 + (x - self.U) // self.E

    def cl(self, j):
        return self.earlier.cl(j) if j < self.j1 - 1 else self.U + (j - self.j1 + 1) * self.E - 1

    def lag(self, j):
        return self.earlier.lag(j) if j < self.from_epoch else self.l

    def z(self, x):
        e = self.epoch(x)
        return e - 1 if x - self.cl(e - 1) - 1 < self.lag(e) else e


class Rules:
    """Constants, at most one upgrade (since, E', l'), and a variant. An expiry has step | x + 1 (64 in K3)."""

    def __init__(self, E, lag, G, step=1, upgrade=None, variant=None):
        self.G, self.step, self.variant = G, step, variant
        self.old = self.new = Calendar(E, lag)
        self.since = None
        if upgrade:
            self.since = upgrade[0]
            self.new = Calendar(upgrade[1], upgrade[2], self.old, self.since)

    def at(self, t):
        """The branch of height t."""
        return self.new if self.since is not None and t >= self.since else self.old

    def expiry_ok(self, x, t):
        return (x + 1) % self.step == 0 and x - self.G < t <= x

    def fwd_until(self, entry, t):
        """The last height at which an entry is in Fwd, by the constants in force at height t."""
        c, j, v = self.at(entry.t if self.variant == AT_INSERT else t), entry.epoch, self.variant
        if v == FROM_E:
            return (j + 1) * c.E - 1 + c.l
        if v == BY_AGE:
            return entry.t + c.E + c.l + self.G
        return c.cl(j) + c.lag(j if v == OWN_LAG else j + 1) - (v == FWD_SHORT)

    def bw_until(self, entry, t):
        c, j = self.at(entry.t if self.variant == AT_INSERT else t), entry.epoch
        if self.variant == FROM_E:
            return j * c.E - 1
        if self.variant == BY_AGE:
            return entry.t + self.G
        return c.cl(j - 1) - (self.variant == BW_SHORT)


Entry = namedtuple('Entry', 'value epoch t')        # a value, the epoch that it is filed under, and its height
Chain = namedtuple('Chain', 'tip fwd bw base')      # base lists the records of all the sets Base_j
EMPTY = Chain(-1, (), (), ())


def nf(note, j):
    return 'nf', note, j


def advance(rules, chain, t):
    """Move to height t over empty blocks. What a branch has dropped by its last block stays dropped."""
    stops = [t]
    if rules.since is not None and chain.tip < rules.since - 1 < t:
        stops = [rules.since - 1, t]
    fwd, bw = chain.fwd, chain.bw
    for h in stops:
        fwd = tuple(a for a in fwd if h <= rules.fwd_until(a, h))
        bw = tuple(a for a in bw if h <= rules.bw_until(a, h))
    return Chain(t, fwd, bw, chain.base)


def record(rules, chain, value, e):
    """K5: the record of a value of a version of epoch e, mined at the tip."""
    c = rules.at(chain.tip)
    j = c.epoch(chain.tip) if rules.variant == BLOCK_EPOCH else e
    assert chain.tip <= c.cl(j), 'a record in a closed epoch'
    return chain.base + (Entry(value, j, chain.tip),)


def pair(rules, chain, tg0, tg1, e):
    """K4 and K5 at a position with two tachygrams. Returns None if the probe refuses it."""
    fwd = [a.value for a in chain.fwd]
    if (tg0 in fwd and rules.variant != NO_TG0) or (tg1 in fwd and rules.variant != NO_TG1) \
            or tg1 in [a.value for a in chain.bw]:
        return None
    t = chain.tip
    return Chain(t, chain.fwd + (Entry(tg1, e, t),), chain.bw + (Entry(tg0, e, t),), record(rules, chain, tg0, e))


def single(rules, chain, cm, e):
    """K4 and K5 for the commitment of a fee note or a mint."""
    if cm in [a.value for a in chain.fwd] and rules.variant != NO_CMF:
        return None
    return Chain(chain.tip, chain.fwd + (Entry(cm, e, chain.tip),), chain.bw, record(rules, chain, cm, e))


def create(rules, chain, kind, x):
    """Mine, at the tip, a version with expiry x that creates the note. A commitment fixes its word psi."""
    c = rules.at(chain.tip)
    if kind == 'mint':
        return single(rules, chain, ('cm', 'mint', chain.tip), c.epoch(chain.tip))
    if kind == 'fee':
        return single(rules, chain, ('cm', 'aF'), c.epoch(x))
    return pair(rules, chain, ('cm', 'pad'), 'pad', c.epoch(x))


def spend_fact(rules, chain, note, x, anchor):
    """The spend fact, at the anchor that ends a block. Absence from Base_j is proved only for a closed epoch."""
    c, (cm, e0) = rules.at(chain.tip), note
    seen = [(a.value, a.epoch) for a in chain.base if a.t <= anchor]
    if (cm, e0) not in seen or (c.epoch(x) < e0 and rules.variant != NO_BIRTH):
        return False
    z = c.z(x) - (rules.variant == Z_LOWER)
    return all(c.cl(j) <= anchor and (nf(note, j), j) not in seen for j in range(e0, z))


def spend(rules, chain, note, x, anchors, tally):
    """Mine, at the tip, a version with expiry x that spends the note, under any anchor that makes the fact true."""
    e = rules.at(chain.tip).epoch(x)
    after = pair(rules, chain, nf(note, e), nf(note, e + 1), e)
    if after is None:
        return None
    true = [spend_fact(rules, chain, note, x, p) for p in anchors]
    tally['unlifted'] += any(a and not b for a, b in zip(true, true[1:]))
    return after if any(true) else None


def all_slots(rules, epochs):
    """Every pair (t, x) that K3 accepts, up to the close of the last epoch."""
    top = rules.new.cl(epochs - 1)
    return [(t, x) for t in range(top + 1) for x in range(t, t + rules.G) if rules.expiry_ok(x, t)]


def edge_slots(rules, epochs):
    """At full size: expiries next to a closing height or to the end of a lag, mined first, last or at such an edge."""
    edges = set()
    for c in rules.old, rules.new:
        edges |= {c.cl(j) + d for j in range(epochs) for d in (0, rules.old.l, rules.new.l)}
    if rules.since is not None:
        edges.add(rules.since - 1)
    top, slots = rules.new.cl(epochs - 1), set()
    for x in {b + d for b in edges for d in (0, rules.step)}:
        near = {x - rules.G + 1, x} | {b + d for b in edges for d in (0, 1)}
        slots |= {(t, x) for t in near if 0 <= t <= top and rules.expiry_ok(x, t)}
    return sorted(slots)


def search(job):
    rules, epochs, born, full_size = job
    slots = (edge_slots if full_size else all_slots)(rules, epochs)
    closes = sorted({c.cl(j) for c in (rules.old, rules.new) for j in range(epochs)})
    tally = dict(notes=0, repeats=0, first=0, tried=0, double=0, unlifted=0, example=None)

    def anchors(t0, t):
        return [t0] + [h for h in closes if t0 < h < t - 1] + [t - 1] if full_size else range(t0, t)

    births = [(k, t, x) for t, x in slots for k in ('output', 'fee')] + [('mint', t, t) for t in {t for t, _ in slots}]
    for kind, t0, x0 in sorted(births):
        if rules.new.epoch(x0) not in born:
            continue
        made = create(rules, advance(rules, EMPTY, t0), kind, x0)
        note = made.base[0].value, made.base[0].epoch
        tally['notes'] += 1
        for t, x in slots:                            # Theorem E1(a): the same commitment again
            if t >= t0 and kind != 'mint':
                again = create(rules, advance(rules, made, t), kind, x)
                tally['repeats'] += again is not None and again.base[1].epoch == note[1]
        for t1, x1 in slots:
            if t1 <= t0:
                continue
            once = spend(rules, advance(rules, made, t1), note, x1, anchors(t0, t1), tally)
            if once is None:
                continue
            tally['first'] += 1
            for t2, x2 in slots:
                if t2 < t1:
                    continue
                tally['tried'] += 1
                if spend(rules, advance(rules, once, t2), note, x2, anchors(t0, t2), tally):
                    tally['double'] += 1
                    tally['example'] = tally['example'] or (kind, note[1], t0, t1, x1, t2, x2)
    return tally


def lifetimes(rules, epochs):
    """Theorem E1(c): relative to cl(j), the last block that shows nf_j and the first that needs evidence for j."""
    c, slots = rules.old, all_slots(rules, epochs)
    last = max(t - c.cl(j) for t, x in slots for j in (c.epoch(x), c.epoch(x) + 1))
    first = min(t - c.cl(c.z(x) - 1) for t, x in slots if c.z(x) > 0)
    return last, first


def rows():
    """Sections of rows (label, job, whether the page's claims leave no double spend)."""
    changes = Z_LOWER, FWD_SHORT, BW_SHORT, NO_BIRTH, BLOCK_EPOCH

    def small(E, lag, G, step=1, upgrade=None, variant=None):
        return Rules(E, lag, G, step, upgrade, variant), 5, (0, 1, 2) if upgrade else (1,), False

    def full(E, lag, upgrade=None, variant=None):
        return Rules(E, lag, 128, 64, upgrade, variant), 5, (1,), True

    def name(v):
        return v or 'rule FX'

    yield 'Rule FX and its changes, every case', [
        ('E %d l %d G %d step %d, %s' % (E, lag, G, step, name(v)), small(E, lag, G, step, variant=v), v is None)
        for E, lag, G, step in ((6, 6, 3, 1), (8, 6, 3, 1), (8, 8, 4, 2)) for v in (None,) + changes]
    yield 'One probe of K4 left out', [
        ('E 6 l 6 G 3 step 1, %s' % v, small(6, 6, 3, variant=v), v == NO_CMF) for v in (NO_TG0, NO_TG1, NO_CMF)]
    yield 'Rule FX with G <= E but l < 2G', [
        ('E 4 l %d G %d' % (lag, G), small(4, lag, G), True) for G in (3, 4) for lag in (0, 1, 2, 4)]
    yield 'E changes at the start of epoch 2, with l = E', [
        ('E %d to %d, G 2, %s' % (E, F, name(v)), small(E, E, 2, upgrade=(2 * E, F, F), variant=v), safe)
        for E, F in ((4, 7), (7, 4))
        for v, safe in ((None, True), (FROM_E, E < F), (BY_AGE, E < F), (OWN_LAG, F < E), (AT_INSERT, F < E))]
    yield 'E changes at the start of epoch 2, with l fixed', [
        ('E %d to %d, l 4, G 2, %s' % (E, F, name(v)), small(E, 4, 2, upgrade=(2 * E, F, 4), variant=v), safe)
        for E, F in ((4, 7), (7, 4)) for v, safe in ((None, True), (FROM_E, E < F), (BY_AGE, E < F))]
    yield 'l changes, E 7, G 2 (epoch 2 starts at height 14)', [
        ('l %d to %d at height %d, %s' % (a, b, u, name(v) if u == 14 else 'inside epoch 2'),
         small(7, a, 2, upgrade=(u, 7, b), variant=v), safe)
        for a, b, u, v, safe in ((4, 7, 14, None, True), (7, 4, 14, None, True), (4, 7, 14, OWN_LAG, False),
                                 (7, 4, 14, OWN_LAG, True), (4, 7, 18, None, True), (4, 7, 19, None, False),
                                 (4, 7, 20, None, False), (7, 4, 16, None, True), (7, 4, 19, None, True))]
    yield 'Full size (G 128, step 64), heights at the edges', [
        ('E 4096 l %d, %s' % (lag, name(v)), full(4096, lag, variant=v), v is None)
        for lag in (4096, 1024) for v in (None,) + changes] + [
        ('E %d to %d, l = E, %s' % (E, F, name(v)), full(E, E, (2 * E, F, F), v), safe)
        for E, F in ((4096, 8192), (8192, 4096)) for v, safe in ((None, True), (FROM_E, E < F), (BY_AGE, E < F))] + [
        ('E 4096, l 2560 to 4096 at height %d, %s' % (u, 'rule FX' if u == 8192 else 'inside epoch 2'),
         full(4096, 2560, (u, 4096, 4096)), u == 8192)
        for u in (8192, 8192 + 3072)]


if __name__ == '__main__':
    print('Columns: notes created, first spends accepted, second spends tried, double spends, repeated commitments.')
    print('An example is (kind of note, e0, its height; t and x of the first spend; t and x of the second).')
    with Pool(3) as pool:
        for title, section in rows():
            print('\n' + title)
            for (label, job, safe), r in zip(section, pool.map(search, [s[1] for s in section], 1)):
                line = '  %-62s %4d %5d %7d %6d %4d %s' % (label, r['notes'], r['first'], r['tried'], r['double'],
                                                           r['repeats'], r['example'] or '')
                print(line.rstrip(), flush=True)
                assert r['first'] > 0 and (r['double'] == 0) == safe
                assert r['unlifted'] == 0
                assert (r['repeats'] > 0 if job[0].variant in (NO_TG1, NO_CMF) else r['repeats'] == 0 or not safe)
    print('\nA true fact stays true at later anchors in every row. No Base_j has a repeat under rule FX.')
    print('\nTheorem E1(c): last block showing nf_j and first block needing evidence for j, less cl(j)')
    for E, lag, G, step in (6, 4, 2, 1), (6, 6, 3, 1), (8, 8, 4, 2), (4096, 4096, 128, 64), (4096, 1024, 128, 64):
        last, first = lifetimes(Rules(E, lag, G, step), 3)
        assert last <= 0 and first >= lag - G + 2
        print('  E %d l %d G %d step %d: %d and %d; l - G + 2 = %d' % (E, lag, G, step, last, first, lag - G + 2))
