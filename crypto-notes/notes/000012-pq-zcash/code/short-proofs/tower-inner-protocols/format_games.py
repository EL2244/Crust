#!/usr/bin/env python3
"""Toy games for the extraction theorem of the hash formats (Theorem 5, Section 9).

Usage: format_games.py random|directed RUNS SEED

Three small hash formats stand in for those of Section 9:
  leaf    - the wallet proofs, where V and S share tags,
  batch   - the batch proof, with unnumbered chains and a list chain,
  history - the history proof, where a step and its squeezes are one entry.
Digests have b bits and the hash f is sampled lazily.  Queries get places as in
'Placing queries': nodes, first steps and first blocks show their place in
their input, and a link inherits a place from a placed predecessor whose digest
is its cv or state and whose tag fits.

On runs without a hit, the script tests exactly the four facts in the proof of
Theorem 5:
  (1) placed digests of one class are distinct,
  (2) the reading (prefix) of a placed step never changes,
  (3) squeezes are fresh,
  (4) every chain a verifier can follow is placed where the verifier puts it.
It also counts how many values an older entry must bar (the claim that each
older query rules out one digest), measures Pr[hit or bad challenge] against
c(eps + p) + c^2 p / 2 with p = 2^-b and eps = 1/e, and runs mutants of the
placing and barring rule to see that the checks catch them.

Query inputs are tuples:
  step          ('s', tag, state, field1, field2, nonce)
  list block    ('l', 0, cv, nonce)
  column block  ('c', (block number, (tree, point) or None), cv, nonce)
  node          ('n', tree, height, index, child0, child1, flag)   placed only if flag == 0
  squeeze       ('q', number, digest)
Places are tuples:
  ('s', format, step), ('l', block), ('c', tree, point, block), ('n', tree, height, index).
"""

import random
import sys
import zlib

TREE_HEIGHT = 2  # every toy tree has its root at this height


class HashFormat:
    """A toy hash format.

    start         : format name -> constant first state FD
    list_start    : starting cv of the list chain (batch proof only), else None
    schedule      : per format, per step, {field: root index, or 'D' for the list's digest}
    coins         : per format, {step: 'q' challenge from a squeeze, 'c' or 'b' from the step itself}
    column_blocks : per format, the number of blocks in a column of each tree
    mode          : 'L' wallet, 'B' batch, 'H' history
    """


def wallet_format():
    """V and S share tags; 2 roots; binary trees of height 2; columns of 3 or 2 blocks."""
    fmt = HashFormat()
    fmt.start = {'V': 1, 'S': 2}
    fmt.list_start = None
    fmt.schedule = {'V': [{}, {2: 0}, {1: 1}, {}, {}], 'S': [{}, {1: 0, 2: 1}, {}, {}]}
    fmt.coins = {'V': {2: 'q', 3: 'c', 4: 'c'}, 'S': {1: 'q', 2: 'c', 3: 'c'}}
    fmt.column_blocks = {'V': [3], 'S': [2]}
    fmt.mode = 'L'
    return fmt


def batch_format():
    """No numbers in chains; a list of 3 blocks; tree 0 has 3-block columns, tree 1 has 2."""
    fmt = HashFormat()
    fmt.start = {'B': 1}
    fmt.list_start = 3
    fmt.schedule = {'B': [{1: 0, 2: 'D'}, {}, {}, {}, {1: 1}, {}]}
    fmt.coins = {'B': {2: 'q', 4: 'q', 5: 'c'}}
    fmt.column_blocks = {'B': [3, 2]}
    fmt.mode = 'B'
    return fmt


def history_format():
    """Challenges come from the step's own call, so squeezes are not separate entries."""
    fmt = HashFormat()
    fmt.start = {'H': 1}
    fmt.list_start = None
    fmt.schedule = {'H': [{}, {1: 0, 2: 1}, {}, {}]}
    fmt.coins = {'H': {1: 'c', 2: 'b', 3: 'b'}}
    fmt.column_blocks = {'H': [2]}
    fmt.mode = 'H'
    return fmt


FORMATS = (('leaf', wallet_format), ('batch', batch_format), ('history', history_format))


class Game:
    """One run of the game: a lazily sampled f, the record of queries and their places."""

    def __init__(self, fmt, digest_bits, eps_inverse, mutant, rng):
        self.fmt = fmt
        self.digest_bits = digest_bits
        self.eps_inverse = eps_inverse  # a challenge is bad with probability 1/eps_inverse
        self.mutant = mutant
        self.rng = rng
        self.oracle = {}  # f: input -> (digest, challenge coin)
        self.entries = []  # record: (input, value, place or None)
        self.record = {}  # input -> (place at first query, prefix at first query)
        self.hit = self.bad = 0
        self.violations = []
        self.queries = 0
        self.max_needed = 0
        self.salt = rng.random()  # makes the bad sets a fixed random function of the prefix

    def value(self, x):
        if x not in self.oracle:
            self.oracle[x] = (self.rng.getrandbits(self.digest_bits), self.rng.getrandbits(16))
        return self.oracle[x]

    def tag(self, name, step):
        """Tag of step number `step` of format `name`; the batch proof does not number its chain."""
        if self.fmt.mode != 'B':
            return (1, step)
        if step == 0:
            return (1, 'first')
        if step in self.fmt.coins[name]:
            return (2, step)
        return (1, 0)

    def root_place(self, tree):
        if self.fmt.mode != 'B':
            return ('n', 0, TREE_HEIGHT, tree)
        return ('n', tree, TREE_HEIGHT, 0)

    def place_class(self, where):
        """All steps form one class, as do list blocks and column blocks; each node place is its own."""
        if where[0] == 'n' and self.mutant == 'coarse':
            return ('n',)
        if where[0] == 'n':
            return where
        return where[0]

    def place(self, x, entries):
        """Place of input x given the placed entries on record, or None (unplaced for good)."""
        kind = x[0]
        if kind == 'n':
            return x[:4] if x[6] == 0 else None
        if kind == 'q':
            return None
        if kind == 's':
            for name, first_state in self.fmt.start.items():
                if x[1] == self.tag(name, 0) and x[2] == first_state:
                    return ('s', name, 0)
        if kind == 'l' and x[2] == self.fmt.list_start:
            return ('l', 0)
        if kind == 'c' and x[1][0] == 0:
            return ('c',) + x[1][1] + (0,)
        # a link: look for a placed predecessor of its class whose digest is its cv or state
        for _, value, older in entries:
            if older and older[0] == kind and value[0] == x[2]:
                if (
                    kind == 's'
                    and older[2] + 1 < len(self.fmt.schedule[older[1]])
                    and x[1] == self.tag(older[1], older[2] + 1)
                ):
                    return ('s', older[1], older[2] + 1)
                if kind == 'l' and older[1] < 2:
                    return ('l', older[1] + 1)
                if (
                    kind == 'c'
                    and x[1][0] == older[3] + 1 < max(n[older[1]] for n in self.fmt.column_blocks.values())
                    and x[1][1] in (None, older[1:3])
                ):
                    return older[:3] + (older[3] + 1,)
        return None

    def windows(self, x, where):
        """Windows of a placed entry: (place the field is meant for, digest in the field)."""
        if where[0] == 's':
            if self.mutant == 'blind':
                names = [name for name in self.fmt.schedule if len(self.fmt.schedule[name]) > where[2]]
            else:
                names = [where[1]]
            return [
                (('l', 2) if target == 'D' else self.root_place(target), x[2 + field])
                for name in names
                for field, target in self.fmt.schedule[name][where[2]].items()
            ]
        if where[0] == 'n':
            if where[2] > 1:
                return [(('n', where[1], where[2] - 1, 2 * where[3] + a), x[4 + a]) for a in (0, 1)]
            # a bottom node names the last block of a column (one window per format's column length)
            return [
                (('c', where[1], 2 * where[3] + a, blocks[where[1]] - 1), x[4 + a])
                for a in (0, 1)
                for blocks in self.fmt.column_blocks.values()
            ]
        return []

    def barred_value(self, entry, where):
        """The one value an older entry bars for a new query placed at `where`."""
        y, value, older = entry
        if older is None:
            # an unplaced link bars its cv or state, a squeeze the state it holds
            if (
                y[0] == 'n'
                or (y[0] == 'q' and self.mutant == 'nosq')
                or (y[0] != 'q' and self.mutant in ('replace', 'nolink'))
            ):
                return None
            return y[2]
        if self.place_class(older) == self.place_class(where):
            # a placed entry of the same class bars its own digest
            if self.mutant == 'bynum' and where[0] == 's' and older[2] != where[2]:
                return None
            return value[0]
        # any other entry bars its window for the new place, if it has one
        for target, digest in self.windows(y, older):
            if target == where:
                return digest

    def find(self, where, digest):
        matches = [e for e in self.entries if e[2] == where and e[1][0] == digest]
        return matches[0] if matches else None

    def chain_back(self, entry):
        """Inputs of the chain ending at entry, from its first step or block."""
        inputs = [entry[0]]
        while entry[2][-1] > 0:
            entry = self.find(entry[2][:-1] + (entry[2][-1] - 1,), entry[0][2])
            if not entry:
                return None
            inputs.append(entry[0])
        return tuple(inputs[::-1])

    def read_tree(self, where, digest, name):
        """Read what lies below a digest at a place: a chain, or a tree down to its columns."""
        entry = self.find(where, digest)
        if not entry:
            return None
        if where[0] != 'n':
            return self.chain_back(entry)
        return tuple(
            self.read_tree(target, child, name)
            for target, child in self.windows(entry[0], where)
            if target[0] == 'n' or target[3] == self.fmt.column_blocks[name][target[1]] - 1
        )

    def squeeze_input(self, where, digest):
        return ('q', (where[2] if self.fmt.mode == 'B' else 0), digest)

    def prefix(self, x, where):
        """Prefix of a placed step: its chain, read through the windows. None if the list is missing."""
        chain = self.chain_back((x, None, where))
        reading = []
        for n, y in enumerate(chain):
            below = tuple(
                self.read_tree(target, digest, where[1]) for target, digest in self.windows(y, ('s', where[1], n))
            )
            if self.fmt.list_start and n == 0 and below[1] is None:
                return None
            reading.append((y, below))
        return tuple(reading)

    def count_needed(self, where):
        """Values each older entry must bar for a query at `where`, found without the rule."""
        for y, u, older in self.entries:
            needed = set()
            if older and (older[0] == where[0] != 'n' or older == where):
                needed.add(u[0])
            if not older and y[0] in (where[0], 'q') and y[0] != 'n':
                needed.add(y[2])
            if older:
                needed |= {d for target, d in self.windows(y, older) if target == where}
            self.max_needed = max(self.max_needed, len(needed))

    def query(self, x):
        if x in self.record:
            return self.oracle[x]
        self.queries += 1
        where = self.place(x, self.entries)
        prefix = self.prefix(x, where) if where and where[0] == 's' else None
        value = self.value(x)
        if where:
            barred = {self.barred_value(entry, where) for entry in self.entries}
            if self.mutant != 'nostart':
                barred |= {self.fmt.list_start}
            if value[0] in barred:
                self.hit = 1
            self.count_needed(where)
        self.record[x] = (where, prefix)
        self.entries.append((x, value, where))
        if self.mutant == 'replace':
            for _ in range(4):
                self.entries = [(y, u, older or self.place(y, self.entries)) for y, u, older in self.entries]
        if where and where[0] == 's' and not self.hit and where[2] in self.fmt.coins[where[1]]:
            kind = self.fmt.coins[where[1]][where[2]]
            coin = value[1]
            if kind == 'q':
                # fact (3): the step's squeeze must not have been drawn before
                squeeze = self.squeeze_input(where, value[0])
                if squeeze in self.oracle:
                    self.violations.append('stale squeeze')
                coin = self.value(squeeze)[1]
            if prefix is not None and (zlib.crc32(repr((self.salt, prefix)).encode()) + coin) % self.eps_inverse == 0:
                self.bad = 1
        if not self.hit:
            self.check_invariants()
        return value

    def check_invariants(self):
        """Facts (1), (2) and (4) of the proof of Theorem 5, on the whole record."""
        seen = {}
        for y, u, where in self.entries:
            if where:
                key = (where if where[0] == 'n' else where[0], u[0])
                if key in seen and self.mutant != 'bynum':
                    self.violations.append('(1)')
                seen[key] = 1
                if where != self.record[y][0]:
                    self.violations.append('place moved')
                elif where[0] == 's' and self.prefix(y, where) != self.record[y][1]:
                    self.violations.append('(2)')
        # (4): every chain a verifier could follow in the record, by tags and digests alone,
        # is placed where the verifier puts it
        for kind in 'slc':
            frontier = [(y, u, self.place(y, [])) for y, u, where in self.entries if y[0] == kind and self.place(y, [])]
            for _ in range(6):
                following = []
                for e in frontier:
                    for y, u, where in self.entries:
                        if y[0] == kind and y[2] == e[1][0] and not (kind == 'c' and y[1][0] == 0):
                            if kind == 'l':
                                expected = ('l', e[2][1] + 1) if e[2][1] < 2 else None
                            else:
                                expected = self.place(y, [e])
                                expected = expected if expected and expected[-1] > 0 else None
                            if expected:
                                if expected != self.record[y][0]:
                                    self.violations.append('(4)')
                                following.append((y, u, expected))
                frontier = following


def random_query(game, how):
    """A random query of kind `how` (or a random kind), reusing recent digests 60% of the time."""
    rng, fmt = game.rng, game.fmt
    reused = (
        [e[1][0] for e in game.entries[-6:]] + list(fmt.start.values()) + ([fmt.list_start] if fmt.list_start else [])
    )

    def digest():
        return rng.choice(reused) if rng.random() < 0.6 else rng.getrandbits(game.digest_bits)

    name = rng.choice(list(fmt.start))
    kind = how or rng.choice('ssssccnnq' + ('ll' if fmt.list_start else ''))
    if kind == 'q' and fmt.mode == 'H':
        kind = 's'
    if kind == 's':
        step = rng.randrange(len(fmt.schedule[name]))
        return ('s', game.tag(name, step), digest(), digest(), digest(), rng.getrandbits(20))
    if kind == '0':  # a first step
        return (
            's',
            game.tag(name, 0),
            fmt.start[name],
            rng.getrandbits(game.digest_bits),
            rng.getrandbits(game.digest_bits),
            rng.getrandbits(20),
        )
    if kind == 'l':
        return ('l', 0, digest(), rng.getrandbits(20))
    if kind == 'q':
        return ('q', rng.choice([2, 4]) if fmt.mode == 'B' else 0, digest())
    tree = rng.randrange(len(fmt.column_blocks[name]))
    if kind == 'c':
        block = rng.randrange(3)
        point = rng.randrange(2)
        return ('c', (block, (tree, point) if block == 0 or fmt.mode != 'B' else None), digest(), rng.getrandbits(20))
    height = rng.choice([1, 2])
    index = 0 if height == 1 or fmt.mode == 'B' else rng.randrange(2)
    return ('n', tree, height, index, digest(), digest(), int(rng.random() < 0.1))


def grind(game, budget, plan):
    """Spend the query budget in phases: build placed chains (w), grind roots (r),
    squeezes (q), unplaced second steps (u), first steps (0), or random queries (x)."""
    rng, fmt = game.rng, game.fmt
    while game.queries < budget and not game.hit:
        phase = plan[min(len(plan) - 1, game.queries * len(plan) // budget)]
        if phase == 'w':
            extendable = [
                e for e in game.entries if e[2] and e[2][0] == 's' and e[2][2] + 1 < len(fmt.schedule[e[2][1]])
            ]
            if not extendable or rng.random() < 0.15:
                game.query(random_query(game, '0'))
                continue
            e = rng.choice(extendable)
            game.query(
                (
                    's',
                    game.tag(e[2][1], e[2][2] + 1),
                    e[1][0],
                    rng.getrandbits(game.digest_bits),
                    rng.getrandbits(game.digest_bits),
                    rng.getrandbits(20),
                )
            )
        elif phase == 'r':
            game.query(game.root_place(0) + (rng.getrandbits(game.digest_bits), rng.getrandbits(game.digest_bits), 0))
        elif phase == 'q':
            if fmt.mode != 'H':
                game.query(('q', 2 if fmt.mode == 'B' else 0, rng.getrandbits(game.digest_bits)))
            else:
                game.query(random_query(game, '0'))
        elif phase == 'u':
            game.query(
                ('s', game.tag(list(fmt.start)[0], 1), rng.getrandbits(game.digest_bits), 0, 0, rng.getrandbits(20))
            )
        else:
            game.query(random_query(game, phase if phase != 'x' else None))


def directed(game, budget, cut):
    """An honest proof with one part left open (cut), the rest built bottom-up; then grind the open part.
    Returns whether the last step's prefix read full columns."""
    rng, fmt = game.rng, game.fmt
    name = rng.choice(list(fmt.start))

    def fresh():
        return rng.getrandbits(game.digest_bits)

    def column(tree, point, blocks):
        for j in range(blocks):
            cv = game.query(
                (
                    'c',
                    (j, (tree, point) if j == 0 or fmt.mode != 'B' else None),
                    fresh() if j == 0 else cv,
                    rng.getrandbits(20),
                )
            )[0]
        return cv

    blocks = fmt.column_blocks[name][0]
    leaf_digest = fresh() if cut == 'col' else column(0, 0, blocks)
    if cut == 'mid':
        leaf_digest = game.query(('c', (blocks - 1, (0, 0) if fmt.mode != 'B' else None), fresh(), 1))[0]
    node = fresh() if cut == 'node' else game.query(('n', 0, 1, 0, leaf_digest, fresh(), 0))[0]
    root = fresh() if cut == 'root' else game.query(game.root_place(0) + (node, fresh(), 0))[0]
    list_digest = fmt.list_start
    if fmt.list_start:
        for j in range(3):
            list_digest = game.query(('l', 0, list_digest, rng.getrandbits(20)))[0]
        if cut == 'list':
            list_digest = fresh()
    state = fmt.start[name]
    for n, fields in enumerate(fmt.schedule[name]):
        data = [fresh(), fresh()]
        for field, target in fields.items():
            data[field - 1] = list_digest if target == 'D' else root if target == 0 else fresh()
        step = ('s', game.tag(name, n), state, data[0], data[1], rng.getrandbits(20))
        state = game.query(step)[0]
    full = not game.hit and game.record[step][1] is not None and "'c'" in repr(game.record[step][1])
    while game.queries < budget and not game.hit:
        if cut == 'node':
            game.query(('n', 0, 1, 0, fresh(), fresh(), 0))
        elif cut == 'root':
            game.query(game.root_place(0) + (fresh(), fresh(), 0))
        elif cut == 'list' and fmt.list_start:
            d = fmt.list_start
            for j in range(3):
                d = game.query(('l', 0, d, rng.getrandbits(20)))[0]
        elif cut in ('col', 'mid'):
            column(0, rng.randrange(2), blocks - (cut == 'mid'))
        else:
            game.query(random_query(game, None))
    return full


def random_runs(rng, runs):
    for label, make_format in FORMATS:
        # Pr[hit or bad challenge] against c(eps + p) + c^2 p / 2, with invariant checks
        for bits, budget, eps_inverse in ((6, 9, 64), (9, 20, 128)):
            rates = []
            violations = needed = 0
            for plan in ('x', '0', 'w', 'wr', 'qw', 'uw', 'u0'):
                failures = 0
                for _ in range(runs):
                    game = Game(make_format(), bits, eps_inverse, None, rng)
                    grind(game, budget, plan)
                    failures += game.hit or game.bad
                    violations += len(game.violations)
                    needed = max(needed, game.max_needed)
                rates.append('%s %.3f' % (plan, failures / runs))
            bound = budget * (1 / eps_inverse + 2**-bits) + budget * budget / 2 * 2**-bits
            print(
                label,
                'b',
                bits,
                'c',
                budget,
                'bound %.3f' % bound,
                rates,
                'violations',
                violations,
                'max needed',
                needed,
                flush=True,
            )
        violations = 0
        for _ in range(runs):
            game = Game(make_format(), 8, 64, None, rng)
            grind(game, 45, 'x')
            violations += len(game.violations)
        print(label, 'long random runs: violations', violations)
        # mutants of the rule should be caught by the checks
        for mutant in ('nosq', 'nostart', 'coarse', 'replace', 'nolink', 'blind', 'bynum'):
            counts = {}
            for _ in range(runs):
                game = Game(make_format(), 5, 64, mutant, rng)
                grind(game, 16, rng.choice(['x', 'x', 'qw', 'wr', 'u0', 'w', 'l' if label == 'batch' else 'x']))
                for v in sorted(set(game.violations)):
                    counts[v] = counts.get(v, 0) + 1
            print('  mutant', mutant, counts, flush=True)


def directed_runs(rng, runs):
    for label, make_format in FORMATS:
        for mutant in (None, 'coarse', 'nolink', 'blind'):
            with_violation = {}
            full_reads = 0
            for cut in ('none', 'root', 'node', 'col', 'mid', 'list'):
                count = 0
                for _ in range(runs):
                    game = Game(make_format(), 7, 64, mutant, rng)
                    full_reads += directed(game, 30, cut)
                    count += bool(game.violations)
                with_violation[cut] = count
            print(
                label,
                mutant or 'unchanged',
                'runs with a violation',
                with_violation,
                'full columns read',
                full_reads,
                flush=True,
            )
        # failure rate alone, with the invariant checks switched off
        bits, budget, eps_inverse = 11, 16, 1024
        rates = []
        for plan in ('0', 'w', 'uw', 'wr'):
            failures = 0
            for _ in range(8 * runs):
                game = Game(make_format(), bits, eps_inverse, None, rng)
                game.check_invariants = lambda: 0
                grind(game, budget, plan)
                failures += game.hit or game.bad
            rates.append('%s %.4f' % (plan, failures / 8 / runs))
        bound = budget * (1 / eps_inverse + 2**-bits) + budget * budget / 2 * 2**-bits
        print(label, 'b 11 c 16 eps 2^-10 bound %.4f' % bound, rates, flush=True)


def main():
    experiment = {'random': random_runs, 'directed': directed_runs}[sys.argv[1]]
    experiment(random.Random(int(sys.argv[3])), int(sys.argv[2]))


if __name__ == '__main__':
    main()
