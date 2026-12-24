"""Writes the ML-DSA plans to c/plans_dsa.h, in the terms and macros of plan.py and c/mldsa.inc.

A slot has room for five blocks of output, and an entry of the matrix needs five. The output position rotates
so that streams can start in any call: successive calls write blocks 0 to 4, and restart at 0 when no stream
continues. Chains run in slot 0, one after another. Output is taken directly after the call that completes it.
The plan sign covers what precedes the first attempt; the loop of attempts is in c/mldsa.inc.
"""
import collections
import multiprocessing
from plan import HANDLING, POOLS, SEEDING, added, seeds, wipes, write

SETS = (44, 4, 4, 192), (65, 6, 5, 128), (87, 8, 7, 128)  # level, k, l, bytes of a row of w1
ROWS = 3     # rows of the matrix held at a time (ROW in c/mldsa.inc)
KEPT = 2000  # partial plans kept
SPLIT = 25   # extra cycles for a stream whose output wraps past block 4


class Job:
    """A stream has a seed (kind, source, tail) and one list of what it waits for. A chain has no seed and a
    list for each block; a block in breaks does not follow the previous block in memory. take is the macro
    that reads the output, with its first arguments."""

    def __init__(self, name, blocks, take, after, seed=None, secret=False, breaks=()):
        self.name, self.blocks, self.take, self.after = name, blocks, take, after
        self.seed, self.secret, self.breaks = seed, secret, breaks


def operations(k, l, w1):
    """Yields name, queues of streams, chains in their order, steps (name, macro, after), for FIPS 204,
    Algorithms 6 to 8. w1 is the length in bytes of a row of w1. A stream of kind _state starts from a whole
    Keccak state that the top level prepares, so that mu can follow a message of any length."""
    def matrix(after=(), whole=False):
        """ExpandA. Unless the whole matrix is stored, row r takes the place of row r - ROWS."""
        jobs = []
        for r in range(k):
            waits = list(after) + ([f'row{r - ROWS}'] if r >= ROWS and not whole else [])
            for c in range(l):
                seed = '4_168', 'RHO', c | r << 8 | 0x1f << 16
                jobs.append(Job(f'a{r}{c}', 5, ('ENTRIES', r * l + c, 1), waits, seed))
        return jobs

    def entries(r):
        return [f'a{r}{c}' for c in range(l)]

    def chain(name, head, each, take, rows=True, more=(), padded_apart=True):
        """A hash of head bytes and then each bytes for every row; with rows set, a block waits for the rows
        in it."""
        length = head + each * k
        ends = [min(136 * (b + 1), length) for b in range(length // 136 + 1)]
        after = [list(more) + [f'row{i}' for i in range(k) if rows and head + each * i < end] for end in ends]
        return Job(name, len(ends), (take,), after, breaks={len(ends) - 1} if padded_apart else ())

    def from_sigma(name, n, blocks, take, after):
        return Job(f'{name}{n}', blocks, (take, n), [after], ('8_136', 'SIGMA', n | 0x1f << 16), secret=True)

    def mu(after):
        return Job('mu', 1, ('TAKE_MU',), after, ('_state', 'MESSAGE', 0))

    h = Job('h', 1, ('TAKE_SEEDS',), [], ('4_136', 'XI', k | l << 8 | 0x1f << 16), secret=True)
    small = [from_sigma('s', n, 2, 'SMALL', 'h') for n in range(l + k)]
    steps = [(f'row{i}', f'KEY_ROW({i})' + (' PAD_PK()' if i == k - 1 else ''),
              entries(i) + [f's{n}' for n in range(l)] + [f's{l + i}']) for i in range(k)]
    yield 'keygen', [[h] + small, matrix(['h'])], [chain('PK', 32, 320, 'TAKE_TR')], steps

    yield 'matrix', [matrix(whole=True)], [], []

    masks = [from_sigma('y', n, 5, 'MASK', 'KEYED') for n in range(l)]
    keyed = Job('KEYED', 1, ('TAKE_SIGMA',), [['mu']], secret=True)
    yield 'sign', [[mu([])] + masks, matrix(whole=True)], [keyed], []

    ball = Job('c', 1, ('TAKE_C',), [], ('_state', 'BALL', 0))
    tr = chain('PK', 32, 320, 'TAKE_TR', rows=False)
    commitment = chain('COMMITMENT', 64, w1, 'TAKE_TILDE', more=['mu'], padded_apart=False)
    steps = [(f'row{i}', f'VERIFY_ROW({i})', ['c'] + entries(i)) for i in range(k)]
    yield 'verify', [[ball, mu(['PK'])], matrix()], [tr, commitment], steps
    steps = [(f'row{i}', f'VERIFY_ROW({i})', ['c']) for i in range(k)]
    yield 'verify_prepared', [[ball, mu([])]], [commitment], steps


def run_steps(done, steps):
    """Runs the steps that are ready; returns what is done then, and their macros."""
    macros = []
    for name, macro, after in steps:
        if name not in done and done.issuperset(after):
            done = done | {name}
            macros.append(macro)
    return done, macros


def chain_in(slots):
    """The chain in slot 0 and its next block, if there is one."""
    return slots[0] if slots[0] and not slots[0][0].seed else None


# started: streams begun from each queue. begun: chains begun. slots: (job, blocks done) or None. done: names.
# at: the block of output that the next call writes.
State = collections.namedtuple('State', 'started begun slots done at')
# serial, streamed: blocks of chains and of streams left. calls: a linked list, last first, of (width, or 0
# for chain1; block of output; slots). taken: whether output was taken after the last call.
Plan = collections.namedtuple('Plan', 'cost serial streamed calls taken')


class Search:
    """A beam search over the number of calls. Partial plans are ranked by cost plus a lower bound for the
    rest."""

    def __init__(self, pool, queues, chains, steps):
        self.widths, self.alone = pool[0], pool[1][1]
        self.queues, self.chains, self.steps = queues, chains, steps
        self.each = min(cost / w for w, cost in self.widths.items())  # the least cost of a block
        self.beside = min([(cost - self.alone) / (w - 1) for w, cost in self.widths.items() if w > 1],
                          default=self.alone)  # and of a block of a stream beside a chain
        self.tail = 0  # blocks of the last chain that wait for the last step, and so run alone
        if chains and steps:
            self.tail = sum(steps[-1][0] in after for after in chains[-1].after)

    def rank(self, item):
        plan = item[1]
        tail = min(plan.serial, self.tail)
        serial = plan.serial - tail
        rest = max((serial + plan.streamed) * self.each, serial * self.alone + plan.streamed * self.beside)
        return plan.cost + (tail * self.alone + rest)

    def cheapest(self):
        """Returns the cost and the calls of the cheapest plan found."""
        done, _ = run_steps(frozenset(), self.steps)
        start = State((0,) * len(self.queues), 0, (None,) * max(self.widths), done, 0)
        serial, streamed = sum(j.blocks for j in self.chains), sum(j.blocks for q in self.queues for j in q)
        level, best = {start: Plan(0, serial, streamed, None, True)}, None
        while level:
            following = {}
            for item in level.items():
                for state, plan in self.moves(*item):
                    if plan.serial + plan.streamed == 0:
                        if best is None or plan.cost < best.cost:
                            best = plan
                    elif state not in following or plan.cost < following[state].cost:
                        following[state] = plan
            groups = {}  # plans at different positions in the chains do not crowd one another out
            for item in sorted(following.items(), key=self.rank):
                if best is None or self.rank(item) < best.cost:
                    groups.setdefault(item[1].serial, []).append(item)
            kept = [item for group in groups.values() for item in group[:KEPT // 5]]
            level = dict(sorted(kept, key=self.rank)[:KEPT])
        calls, link = [], best.calls
        while link:
            call, link = link
            calls.insert(0, call)
        return best.cost, calls

    def may_begin(self, state, plan):
        """Whether the next chain can begin in this call. plan is for a variant in bench/ideas."""
        if state.slots[0] or state.begun == len(self.chains):
            return False
        return state.done.issuperset(self.chains[state.begun].after[0])

    def moves(self, state, plan):
        chain = chain_in(state.slots)
        if chain and not state.done.issuperset(chain[0].after[chain[1]]):
            return
        choices = [state]
        if self.may_begin(state, plan):
            slots = ((self.chains[state.begun], 0),) + state.slots[1:]
            choices.append(state._replace(begun=state.begun + 1, slots=slots))
        for state in choices:
            for width in self.widths:
                if any(state.slots[width:]):
                    continue
                for counts, fresh in self.fillings(state, [i for i in range(width) if not state.slots[i]]):
                    now = tuple((fresh[i], 0) if i in fresh else s for i, s in enumerate(state.slots))
                    if any(now):
                        yield self.call(state, plan, width, counts, fresh, now)

    def fillings(self, state, free):
        """Yields the ways to fill the free slots from the heads of the queues, with the number taken from
        each; the last queue gets either every remaining slot or none."""
        ready = []
        for queue, n in zip(self.queues, state.started):
            ready.append([])
            for job in queue[n:n + len(free)]:
                if not state.done.issuperset(job.after):
                    break
                ready[-1].append(job)
        two = len(ready) > 1
        for a in range(len(ready[0]) + 1 if two else 1):
            for b in sorted({0, min(len(ready[-1]), len(free) - a)}):
                counts = (a, b) if two else (b,)
                first, last = ready[0][:a], ready[-1][:b]
                yield counts, dict(zip(free, last + first))
                if a and b:
                    yield counts, dict(zip(free, first + last))

    def call(self, state, plan, width, counts, fresh, now):
        jobs = [s for s in now if s]
        serial = 1 if chain_in(now) else 0
        if serial == len(jobs):
            width = 0
        kinds = {j.seed[:2] if j.seed else 'clear' for j, b in jobs if b == 0}
        ended = {j.name for j, b in jobs if b + 1 == j.blocks}
        cost = (self.widths[width] if width else self.alone) + SEEDING * len(kinds)
        cost += SPLIT * sum(state.at + j.blocks > 5 for j in fresh.values())
        if plan.taken or kinds or plan.calls[0][0] != width or width and state.at == 0:
            cost += HANDLING  # the call does not merge with the one before
        later = tuple((s[0], s[1] + 1) if s and s[0].name not in ended else None for s in now)
        done = run_steps(state.done | ended, self.steps)[0] if ended else state.done
        at = (state.at + 1) % 5 if any(s and s[0].seed for s in later) else 0
        return (State(added(state.started, counts), state.begun, later, done, at),
                Plan(plan.cost + cost, plan.serial - serial, plan.streamed - (len(jobs) - serial),
                     ((width, state.at, now), plan.calls), bool(ended)))


class Calls:
    """RUN, or CHAIN1 (width 0), count times; at counts blocks of 168 bytes."""

    def __init__(self, width, at, source):
        self.width, self.at, self.source, self.count = width, at, source, 1

    def __str__(self):
        if self.width:
            return f'RUN({self.width}, {168 * self.at}, {self.count}, 168, {self.source}, ZEROS)'
        return f'CHAIN1({168 * self.at}, {self.count}, {self.source})'


class Take:
    """The macro of a job with slot and first block of its output."""

    def __init__(self, job, slot, at):
        self.name, *self.args = *job.take, slot, at

    def joins(self, other):
        """ENTRIES(n, count, slot, at) takes in the next entry if it lies in the next slot from the same block
        on."""
        if not self.name == other.name == 'ENTRIES':
            return False
        n, count, slot, at = self.args
        return other.args == [n + count, 1, slot + count, at]

    def __str__(self):
        return f'{self.name}({", ".join(map(str, self.args))})'


def text(calls, queues, chains, steps):
    """One line per group of calls. secret says which slots hold a secret state, dirty up to which byte their
    output was written while they did; that much is wiped."""
    order = [j for q in queues for j in q] + chains
    done, line = run_steps(frozenset(), steps)
    lines, secret, dirty = [line], {}, {}
    for width, at, slots in calls:
        jobs = [(i, s[0], s[1]) for i, s in enumerate(slots) if s]
        chain = chain_in(slots)
        setup = []
        for kind, mask, source, tails in seeds([(i, *j.seed) for i, j, b in jobs if b == 0 and j.seed]):
            setup.append(f'SEED({kind}, {mask}, {source}, {", ".join(hex(t or 0) for t in tails)})')
        if chain and chain[1] == 0:
            setup.append('CLEAR(1)')
        secret.update({i: j.secret for i, j, _ in jobs})
        for i in range(width or len(slots)):  # more than chain1 writes
            if secret.get(i):
                dirty[i] = max(dirty.get(i, 0), 168 * at + 168)

        last = line[-1] if line else None
        merges = isinstance(last, Calls) and last.width == width and not setup and \
            not (chain and chain[1] in chain[0].breaks)
        if merges and (last.at + last.count == at if width else last.count < 12):
            assert width or last.at == at  # with no stream going on, both are 0
            last.count += 1
        else:
            line = setup + [Calls(width, at, f'{chain[0].name}({chain[1]})' if chain else 'ZEROS')]
            lines.append(line)

        for i, j, b in sorted(jobs, key=lambda job: order.index(job[1])):
            if b + 1 == j.blocks:
                done |= {j.name}
                take = Take(j, i, (at - b) % 5 if j.seed else at)
                if isinstance(line[-1], Take) and line[-1].joins(take):
                    line[-1].args[1] += 1
                else:
                    line.append(take)
        done, macros = run_steps(done, steps)
        line += macros
    lines.append(wipes(dirty))
    return [' '.join(map(str, line)) for line in lines if line]


def plan(task):
    pool, level, k, l, w1, i = task
    name, queues, chains, steps = list(operations(k, l, w1))[i]
    cost, calls = Search(POOLS[pool], queues, chains, steps).cheapest()
    remark = f'{len(calls)} permutations deep, about {cost} cycles'
    return f'PLAN_{pool}_dsa{level}_{name}', remark, text(calls, queues, chains, steps)


if __name__ == '__main__':
    tasks = [(pool, *parameters, i) for pool in POOLS for parameters in SETS for i in range(5)]
    write('c/plans_dsa.h', 'plan_dsa.py', multiprocessing.Pool().map(plan, tasks, 1))
