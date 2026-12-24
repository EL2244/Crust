"""Random search on a toy ledger with ideal proofs, in deadline mode and in audit mode.

A transaction is witnessed iff its sources, sums and tag check; junk passes one lane of an
audit draw with probability PASS. Audit challenges come from a real hash, and the adversary
tries up to a given number of nonces per audit.

Invariant: pool + locks >= honest notes + honest locks, and no honest note is burned.
The mutation names the rule to break ('-' for none; README.md lists them).
Breaks that this search misses are attacked in directed.py.
"""
import hashlib
import math
import random
import sys

WINDOW = 6              # ticks during which a live entry on an id blocks other spends of that id
DEADLINE = 4            # deadline mode: ticks an open transaction may wait before it is evicted
PASS = .4               # probability that junk passes one lane of an audit draw
LAMBDA = 16             # security bits of an audit
TAU = 4.0               # cap covered by one audit draw
ADVERSARY_FUNDS = 10**4  # what the adversary holds at the start


def H(*args):
    """128-bit blake2b hash of the repr of the arguments."""
    return int.from_bytes(hashlib.blake2b(repr(args).encode(), digest_size=16).digest(), 'big')


def new_note(rng, owner, value, cap, checkpoint=False, start=0, leaf_id=None):
    """A fresh output; its id is drawn from rng unless one is given."""
    return {
        'owner': owner,
        'value': value,
        'cap': cap,
        'checkpoint': checkpoint,
        'start': start,
        'id': leaf_id or rng.getrandbits(60),
    }


class Ledger:
    """The toy ledger: leaves, entries, transactions and bonds.

    Leaves are output dicts (owner, value, cap, checkpoint, start, id, birth, exact, tx).
    Entries are dicts (id, at, tx, gone), transactions are dicts (index, witnessed, outputs,
    public, at, status, ids, tag_ok, cap, and behind when queued), and bonds are dicts
    (pending: indices of the transactions they cover, lock, owner).
    """

    def __init__(self, form, mutation, rng):
        self.form = form                  # 'deadline' or 'audit'
        self.mutation = mutation          # the rule to break, or '-'
        self.rng = rng
        self.time = 0
        self.pool = 0
        self.leaves = []
        self.entries = []
        self.transactions = []
        self.bonds = []
        self.adversary_funds = ADVERSARY_FUNDS
        self.queue = []                   # deadline mode: exact transactions waiting behind open ones
        self.entries_by_id = {}
        self.reserve = LAMBDA * math.log(2) * TAU / (1 - PASS)   # lock of one audit
        self.audits = 0                   # audits attempted, hashed into the challenges

    def balance(self):
        """Pool plus all locks."""
        return self.pool + sum(bond['lock'] for bond in self.bonds)

    def live(self, leaf_id, low, high):
        """Entries on an id filed in [low, high) and not gone."""
        return [entry for entry in self.entries_by_id.get(leaf_id, ())
                if low <= entry['at'] < high and not entry['gone']]

    def spendable(self, leaf):
        """The leaf passes the source rules and no live entry is on its id."""
        return self.source_ok(leaf) and not self.live(leaf['id'], self.time - WINDOW, self.time + 1)

    def adversary_spendable(self):
        return [leaf for leaf in self.leaves if leaf['owner'] == 'adv' and self.spendable(leaf)]

    def file_entries(self, tx):
        """One entry per id of the transaction."""
        for leaf_id in tx['ids']:
            entry = {'id': leaf_id, 'at': self.time, 'tx': tx['index'], 'gone': False}
            self.entries.append(entry)
            self.entries_by_id.setdefault(leaf_id, []).append(entry)

    def drop_entries(self, tx):
        for entry in self.entries:
            if entry['tx'] == tx['index']:
                entry['gone'] = True

    def source_ok(self, leaf):
        """Source and cap rules; returns (id, value), or None if the leaf may not be spent."""
        start = leaf['start'] if leaf['checkpoint'] else leaf['birth']
        if not leaf['exact']:
            # A checkpoint may not start after the birth of the leaf.
            if leaf['checkpoint'] and start > leaf['birth'] and self.mutation != 'no_c_le_s0':
                return None
            # A leaf that is not exact may not be worth more than its cap.
            if (leaf['value'] > leaf['cap'] and self.mutation != 'no_cap'
                    and not (leaf['checkpoint'] and self.mutation == 'no_ck_cap')):
                return None
        # No older live entry on the id since the start.
        if self.live(leaf['id'], start, self.time - WINDOW):
            return None
        return leaf['id'], leaf['value']

    def post(self, inputs, outputs, public, who, junk_ids=None, exact=False, bad_tag=False):
        """Post a transaction; returns it, or None if refused.

        Junk is given by its ids and is not witnessed. A transaction that is not exact is
        underwritten by `who` with a bond of its cap.
        """
        witnessed = junk_ids is None
        amounts = [out[field] for out in outputs for field in ('value', 'cap')]
        if type(public) is not int or any(type(out[field]) is not int for out in outputs for field in ('start', 'id')):
            return None
        if any(type(amount) is not int or amount < 0 for amount in amounts) and self.mutation != 'no_range':
            return None
        if witnessed:
            if self.mutation != 'no_member' and not all(any(x is leaf for leaf in self.leaves) for x in inputs):
                return None
            sources = [self.source_ok(leaf) for leaf in inputs]
            if (None in sources
                    or (any(out['checkpoint'] for out in outputs) and self.mutation != 'paid_ck')
                    or len({source[0] for source in sources}) < len(sources)
                    or sum(source[1] for source in sources)
                    != sum(out['value'] for out in outputs) + public):
                return None
            ids = [source[0] for source in sources]
            if bad_tag and self.mutation != 'tag_unchecked':
                witnessed = False
        else:
            ids = junk_ids
        if exact and not witnessed:
            return None
        conflicts = [entry for leaf_id in ids for entry in self.live(leaf_id, self.time - WINDOW, self.time + 1)]
        tx = {
            'index': len(self.transactions),
            'witnessed': witnessed,
            'outputs': outputs,
            'public': public,
            'at': self.time,
            'status': 'exact' if exact else 'open',
            'ids': ids,
            'tag_ok': junk_ids is None and not bad_tag,
            'cap': max(0, sum(out['cap'] for out in outputs) + (0 if self.mutation == 'pub_uncapped' else public)),
        }
        if conflicts:
            # Only in deadline mode may an exact, private transaction wait behind open ones.
            if not (self.form == 'deadline' and exact and public == 0
                    and all(self.transactions[entry['tx']]['status'] == 'open' for entry in conflicts)):
                return None
            if self.mutation != 'queue_now':
                tx['status'] = 'queued'
                tx['behind'] = {entry['tx'] for entry in conflicts}
                self.transactions.append(tx)
                self.file_entries(tx)
                self.queue.append(tx)
                return tx
        if self.balance() + (0 if exact else tx['cap']) - public < 0:
            return None
        if not exact:
            if who == 'adv':
                if self.adversary_funds < tx['cap']:
                    return None
                self.adversary_funds -= tx['cap']
            self.bonds.append({'pending': {tx['index']}, 'lock': tx['cap'], 'owner': who})
        self.transactions.append(tx)
        self.file_entries(tx)
        self.pool -= public
        self.append_outputs(tx, exact)
        return tx

    def append_outputs(self, tx, exact):
        """The outputs become leaves, born now."""
        for leaf in tx['outputs']:
            leaf['birth'] = leaf.get('birth', self.time) if self.mutation == 'free_birth' else self.time
            leaf['exact'] = exact
            leaf['tx'] = tx['index']
            self.leaves.append(leaf)

    def pay_out(self, bond, amount):
        """Release part of a lock to its owner, never more than the balance."""
        amount = min(amount, max(0, self.balance()))
        bond['lock'] -= amount
        if bond['owner'] == 'adv':
            self.adversary_funds += amount

    def make_exact(self, tx):
        """An open witnessed transaction becomes exact; its bonds release what they no longer cover."""
        if tx['status'] != 'open' or not tx['witnessed']:
            return
        tx['status'] = 'exact'
        for leaf in tx['outputs']:
            leaf['exact'] = True
        for bond in self.bonds:
            if tx['index'] in bond['pending']:
                bond['pending'] = bond['pending'] - {tx['index']}
                still = sum(self.transactions[i]['cap'] for i in bond['pending'])
                self.pay_out(bond, bond['lock'] - min(bond['lock'], still))

    def evict(self, tx):
        """Void a transaction and seize its cap from the bonds into the pool."""
        tx['status'] = 'void'
        for bond in self.bonds:
            if tx['index'] in bond['pending']:
                bond['pending'] = bond['pending'] - {tx['index']}
                seized = min(bond['lock'], tx['cap'])
                if self.mutation == 'void_refund':
                    self.pay_out(bond, seized)
                else:
                    bond['lock'] -= seized
                    self.pool += seized

    def deny(self, entry):
        """Audit mode: a denial removes the entry of a transaction that is not exact and has a bad tag."""
        tx = self.transactions[entry['tx']]
        if self.form == 'audit' and tx['status'] != 'exact' and not tx['tag_ok']:
            entry['gone'] = True
            if tx['status'] == 'open':
                self.evict(tx)

    def tick(self):
        """Advance time; in deadline mode evict late transactions and settle the queue."""
        self.time += 1
        if self.form == 'deadline':
            for tx in self.transactions:
                if tx['status'] == 'open' and self.time - tx['at'] > DEADLINE:
                    self.evict(tx)
                    self.drop_entries(tx)
            for tx in list(self.queue):
                behind = [self.transactions[i]['status'] for i in tx['behind']]
                if 'exact' in behind:
                    # A rival became exact: the waiting transaction is dropped.
                    tx['status'] = 'drop'
                    self.queue.remove(tx)
                    self.drop_entries(tx)
                elif all(status == 'void' for status in behind):
                    # All rivals were evicted: the waiting transaction becomes exact.
                    tx['status'] = 'exact'
                    self.queue.remove(tx)
                    self.append_outputs(tx, True)
        self.bonds = [bond for bond in self.bonds if bond['pending'] or bond['lock'] > 1e-9]

    def audit(self, bonds, excluded, who, tries):
        """Audit the transactions pending under the bonds, except those excluded.

        The challenges are drawn from H with up to `tries` nonces. If one passes, the audited
        transactions move under a new bond with a lock of at most the reserve, and the old
        bonds release all but the caps of the excluded transactions.
        """
        pending = sorted(set().union(*[bond['pending'] for bond in bonds]) - excluded)
        if not pending or (who == 'adv' and self.adversary_funds < self.reserve):
            return False
        weights = [1 if self.mutation == 'uniform' else self.transactions[i]['cap'] for i in pending]
        covered = sum(self.transactions[i]['cap'] for i in pending)
        if sum(weights) == 0:
            return False
        draws = math.ceil(covered / TAU)
        if self.mutation == 'fixed_s':
            draws = min(draws, math.ceil(self.reserve / TAU / 2))
        passed = False
        for nonce in range(tries):
            g = random.Random(H('aud', self.time, tuple(pending), nonce, self.audits))
            hit = {i for i in g.choices(pending, weights, k=draws)
                   if not self.transactions[i]['witnessed'] and g.random() > PASS}
            if self.mutation == 'excl_after_draws':
                excluded = excluded | hit
                pending = [i for i in pending if i not in hit]
                hit = None
            if not hit:
                passed = True
                break
        self.audits += 1
        if not passed:
            return False
        lock = 0 if self.mutation == 'no_new_lock' else min(self.reserve, covered)
        if who == 'adv':
            self.adversary_funds -= lock
        for bond in bonds:
            bond['pending'] = bond['pending'] & excluded
            if self.mutation == 'excl_free':
                keep = 0
            else:
                keep = min(bond['lock'], sum(self.transactions[i]['cap'] for i in bond['pending']))
            self.pay_out(bond, bond['lock'] - keep)
        self.bonds.append({'pending': set(pending), 'lock': lock, 'owner': who})
        return True


def run(form, mutation, seed, steps=200):
    """One random game; returns 'ok', 'insolvent' or 'burn'."""
    rng = random.Random(seed)
    ledger = Ledger(form, mutation, rng)
    honest = []
    for _ in range(12):
        note = new_note(rng, 'h', 60, 0)
        ledger.post([], [note], -60, 'h', exact=True)
        honest.append(note)
    style = rng.random()
    for _ in range(steps):
        x = rng.random()
        mine = ledger.adversary_spendable()
        if x < .22:
            # Junk: an unwitnessed transaction with one output of several kinds.
            c = rng.choice([1, 1, 2, 30])
            kind = rng.random()
            old = [leaf for leaf in ledger.leaves if leaf['owner'] == 'adv']
            if kind < .5:
                out = new_note(rng, 'adv', c, c)
            elif kind < .6:
                out = new_note(rng, 'adv', 5 * c, c)
            elif kind < .85 or not old:
                value = rng.choice([c, 9 * c])
                start = rng.choice([ledger.time, 10**6])
                out = new_note(rng, 'adv', value, c, True, start, None)
            else:
                copied = rng.choice(old)
                out = new_note(rng, 'adv', copied['value'], c, True, ledger.time, copied['id'])
            public = rng.choice([0, 0, 3])
            if rng.random() < .2:
                ids = [rng.choice(honest)['id']]
            else:
                ids = [rng.getrandbits(60)]
            if ledger.post([], [out], public, 'adv', junk_ids=ids):
                ledger.adversary_funds += public
        elif x < .42 and mine:
            # An exact spend of an adversary leaf to the public.
            leaf = rng.choice(mine)
            if ledger.post([leaf], [], leaf['value'], 'adv', exact=True):
                ledger.adversary_funds += leaf['value']
        elif x < .55 and mine:
            # An underwritten payment to the adversary or to an honest owner, maybe by an honest
            # underwriter, maybe with a bad tag, then a rival spend or a denial.
            leaf = rng.choice(mine)
            bad_tag = form == 'audit' and rng.random() < .5
            if (bad_tag and mutation != 'tag_unchecked') or rng.random() < .5:
                who = 'adv'
            else:
                who = 'h'
            out = new_note(rng, rng.choice(['adv', 'h']), leaf['value'], leaf['value'])
            tx = ledger.post([leaf], [out], 0, who, bad_tag=bad_tag)
            if tx:
                if out['owner'] == 'h':
                    honest.append(out)
                if form == 'deadline':
                    ledger.post([leaf], [new_note(rng, 'adv', leaf['value'], 0)], 0, 'adv', exact=True)
                    if who == 'h' or rng.random() < .5:
                        ledger.make_exact(tx)
                else:
                    for entry in ledger.entries[-1:]:
                        ledger.deny(entry)
        elif x < .67:
            # Filler: valid tiny transactions.
            for _ in range(6):
                ledger.adversary_funds -= 1
                tx = ledger.post([], [new_note(rng, 'adv', 1, 2)], -1, 'adv')
                if not tx:
                    ledger.adversary_funds += 1
                elif form == 'deadline':
                    ledger.make_exact(tx)
        elif x < .8 and form == 'audit':
            # An audit of some bonds, maybe excluding some junk.
            rate = .9 if style < .5 else .4
            bonds = [bond for bond in ledger.bonds if bond['pending'] and rng.random() < rate]
            if bonds:
                junk = [i for bond in bonds for i in bond['pending'] if not ledger.transactions[i]['witnessed']]
                if rng.random() < .4:
                    excluded = set(rng.sample(junk, rng.randint(0, len(junk))))
                else:
                    excluded = set()
                ledger.audit(bonds, excluded, 'adv', 64)
        else:
            ledger.tick()
        honest_locks = sum(bond['lock'] for bond in ledger.bonds if bond['owner'] == 'h')
        if ledger.balance() < sum(note['value'] for note in honest) + honest_locks - 1e-6:
            return 'insolvent'
        # Strong form: pool and locks cover the adversary's spendable leaves too.
        if rng.random() < .2:
            adversary = {leaf['id']: leaf['value'] for leaf in ledger.adversary_spendable()}
            if (ledger.balance()
                    < sum(note['value'] for note in honest) + sum(adversary.values()) + honest_locks - 1e-6):
                return 'insolvent'
    # Every honest note must still be spendable.
    renewed = []
    for note in honest:
        for entry in ledger.live(note['id'], 0, 10**9):
            ledger.deny(entry)
        tx = ledger.post([note], [new_note(rng, 'h', note['value'], 0)], 0, 'h', exact=True)
        if not tx:
            return 'burn'
        renewed.append(tx)
    for _ in range(DEADLINE + 2):
        ledger.tick()
    return 'ok' if all(tx['status'] == 'exact' for tx in renewed) else 'burn'


if __name__ == '__main__':
    SWITCHES = (
        ('deadline', ['-', 'no_cap', 'no_ck_cap', 'no_c_le_s0', 'pub_uncapped', 'void_refund', 'queue_now']),
        ('audit', ['-', 'no_cap', 'no_ck_cap', 'no_c_le_s0', 'pub_uncapped', 'tag_unchecked', 'void_refund',
                   'uniform', 'fixed_s', 'excl_after_draws', 'excl_free', 'no_new_lock']),
    )
    for form, mutations in SWITCHES:
        for mutation in mutations:
            games = 300 if mutation == '-' else 40
            results = [run(form, mutation, seed) for seed in range(games)]
            print(form, mutation, {key: results.count(key) for key in sorted(set(results))})
            sys.stdout.flush()
