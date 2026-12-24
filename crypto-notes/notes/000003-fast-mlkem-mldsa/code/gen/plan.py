"""Writes c/plans.h, the plans of ML-KEM: for every operation and pool, which hashes share which calls of
Keccak.

A stream is seeded, squeezed for a few blocks and taken. A chain absorbs blocks of 136 bytes in slot 0 or 1,
one in each call from its first block to its last. A step of arithmetic runs when everything it depends on is
done. On some targets a block of slot 0, or of a lone state outside the pool, can be interleaved (woven) with
a step; it is the rider.

mlkem lists the jobs and steps of each operation with their dependencies, Search finds a cheap order of calls,
and Writer turns it into the macros of c/pool.h and c/mlkem.inc, choosing where output goes and what is wiped.
A plan is right if the dependencies in mlkem are complete, Search keeps to them and Writer overwrites nothing
that is needed; the costs affect speed only.
"""
import collections
import itertools
import multiprocessing
import os
import re

STRIDE, SPARE = 896, 32  # bytes of output for each slot; the noise routines read up to 32 past their input
KEPT, ALIKE = 400, 4     # partial plans kept, and how many of them with the same progress
SEEDING, HANDLING = 30, 20  # cycles for each kind of seed in a call, and for loading and storing the states
# To measure the gains: any value disables weaving, and riding also keeps chains and streams in separate
# calls.
WITHOUT = os.environ.get('WITHOUT')

# For each pool: cycles of a call by width, and of a call on one or two states that writes 64 bytes (chain1,
# chain2). width2 is for tests; the target v2 takes the plans of sha3.
POOLS = {
    'portable': ({1: 900}, {1: 900}),
    'width2': ({1: 900, 2: 900}, {1: 880, 2: 880}),
    'avx2': ({1: 890, 4: 1240}, {1: 850}),
    'avx512y': ({1: 780, 4: 800}, {1: 765}),
    'avx512': ({1: 590, 4: 760, 8: 1140}, {1: 545}),
    'zen': ({1: 690, 4: 715, 8: 1100}, {1: 680}),  # eight states take 1450 cycles on Zen 4 and 760 on Zen 5
    'neon': ({1: 870, 3: 2000, 4: 2320}, {1: 840}),
    'sha3': ({1: 670, 3: 840}, {1: 640}),
    'apple': ({2: 510, 3: 590}, {1: 490}),
}
# Extra cycles of a step with a rider. Both tables are rough weights for the search; bench/results/keccak.tsv
# has the measured cycles.
WOVEN = {
    'neon': {'ROW_U': 290, 'ROW_V': 290, 'DECRYPT': 290},
    'sha3': {'ROW_U': 360, 'ROW_V': 360, 'DECRYPT': 360},
}


class Stream:
    """take is the macro that reads the output; without one, the step that names the stream in uses reads it.
    short: 64 bytes of one block are enough."""

    def __init__(self, name, kind, seed, tail, blocks, take=None, after=(), secret=True, short=False):
        self.name, self.kind, self.seed, self.tail, self.blocks = name, kind, seed, tail, blocks
        self.take, self.after, self.secret, self.short = take, set(after), secret, short


class Chain:
    """after[b] must be done before block b; a block in breaks does not follow the previous block in
    memory."""
    short = True

    def __init__(self, name, after, take, breaks, secret):
        self.name, self.take, self.breaks, self.secret = name, take, breaks, secret
        self.after, self.blocks = [set(a) for a in after], len(after)


class Step:
    def __init__(self, name, macro, after, uses=None):
        self.name, self.take, self.uses = name, macro, uses
        self.after = set(after) | ({uses} if uses else set())


# The operations

def names(things):
    return [thing.name for thing in things]


def chain(name, length, take, ready=lambda end: (), first=False, secret=True):
    """A chain over length bytes; ready(end) lists what the bytes up to end depend on. The last block, which
    is padded, is stored apart from the others, and so is the first if first is set."""
    blocks = length // 136 + 1
    after = [ready(min(136 * (b + 1), length)) for b in range(blocks)]
    return Chain(name, after, take, {blocks - 1} | ({1} if first else set()), secret)


def mlkem(k):
    """Yields the operations of ML-KEM (FIPS 203, Algorithms 13 to 18), each with a name, queues of streams,
    chains and steps. Within a queue, streams start in queue order."""
    rows = range(k)
    eta1_blocks = 2 if k == 2 else 1
    ek, ct = 384 * k + 32, {2: 768, 3: 1088, 4: 1568}[k]

    def entry(r, c, after=()):
        """SampleNTT(rho, r, c): entry (r, c) of the transposed matrix."""
        tail = r | c << 8 | 0x1f << 16
        return Stream(f'a{r}{c}', '4_168', 'RHO', tail, 3, f'ENTRY({r * k + c})', after, secret=False)

    def noise(name, n, blocks, take=None):
        """PRF(sigma, n)"""
        return Stream(name, '4_136', 'SIGMA', n | 0x1f << 8, blocks, take, ['g'])

    def rows_in(end):
        """What the first end bytes of ek depend on in key generation."""
        return [f'row{i}' for i in rows if 384 * i < end] + (['tail'] if end == ek else [])

    g = Stream('g', '4_72', 'D', k | 0x06 << 8, 1, 'TAKE_G()', short=True)
    s = [noise(f's{i}', i, eta1_blocks, f'SECRET({i})') for i in rows]
    e = [noise(f'e{i}', k + i, eta1_blocks, f'ERROR({i})') for i in rows]
    matrix = [entry(j, i, ['g']) for i in rows for j in rows]
    steps = [Step(f'row{i}', f'KEY_ROW({i})', names(s + [e[i]] + matrix[k * i:k * i + k])) for i in rows]
    steps.append(Step('tail', 'PAD_H()', names(steps)))
    yield 'keygen', [[g] + s + e, matrix], [chain('H', ek, 'TAKE_H()', rows_in, secret=False)], steps

    matrix = [entry(r, c) for r in rows for c in rows]
    h = chain('H', ek, 'TAKE_H()', secret=False)
    j = chain('J', 32 + ct, 'TAKE_J()', first=True)
    yield 'prepare', [matrix], [h], []

    decrypt = [Step(f'x{i}', f'EXPAND({i})', []) for i in rows]
    decrypt.append(Step('m', 'DECRYPT()', names(decrypt)))
    for name, entries, chains, first, before_g in (('encaps', matrix, [h], [], ['H']),
                                                   ('decaps', matrix, [h, j], decrypt, ['m']),
                                                   ('encaps_prepared', [], [], [], []),
                                                   ('decaps_prepared', [], [j], decrypt, ['m'])):
        g = Stream('g', '8_72', 'M', 0x06, 1, 'TAKE_G()', before_g, short=True)
        y = [noise(f'y{i}', i, eta1_blocks, f'FACTOR({i})') for i in rows]
        e = [noise(f'e{i}', k + i, 1) for i in range(k + 1)]
        steps = [Step(f'u{i}', f'ROW_U({i})', names(y + entries[k * i:k * i + k]), f'e{i}') for i in rows]
        steps.append(Step('v', f'ROW_V({k})', names(y), f'e{k}'))
        yield name, [[g] + y + e, entries], chains, first + steps


# The search

# started: streams begun from each queue. slots: (job, blocks done) or None; the last entry is the lone state.
# done: names. end: bytes of output since the first call of the streams now running. pending: the jobs whose
# output is to be taken and the steps to run before the next call, in order.
State = collections.namedtuple('State', 'started slots done end pending')
# blocks: how many the move computes. event: ('call', width, slots), with width 0 for chain1 or chain2, or
# ('do', job or step or None, rider or None), where a rider is (slot, job, block).
Move = collections.namedtuple('Move', 'state cost blocks event')


def added(a, b):
    return tuple(map(sum, zip(a, b)))


class Search:
    def __init__(self, widths, short, woven, queues, chains, steps):
        self.widths, self.short, self.woven = widths, short, woven
        self.queues, self.chains, self.steps = queues, chains, steps

    def cheapest(self):
        """Returns the cost and the events of the cheapest plan found. Partial plans with the same number of
        blocks left compete; those with other progress in the chains, which determine the end, are kept
        apart."""
        total = sum(j.blocks for j in self.chains + sum(self.queues, []))
        done, pending = self.after(frozenset(), (), [])
        start = State((0,) * len(self.queues), (None,) * (max(self.widths) + 1), done, 0, pending)
        levels = {total: {start: (0, None)}}  # the value is the cost and a linked list of events, last first
        for left in range(total, -1, -1):
            alike, kept = collections.Counter(), []
            for state, value in sorted(levels.pop(left, {}).items(), key=lambda item: item[1][0]):
                chains = sorted((j.name, b) for j, b in filter(None, state.slots) if isinstance(j, Chain))
                progress = tuple(chains), state.started, len(state.pending)
                alike[progress] += 1
                if alike[progress] <= ALIKE and len(kept) < (KEPT if left else 1):
                    kept.append((state, value))
            for state, (cost, events) in kept:  # kept grows by the moves that compute no block
                if left == 0 and not state.pending:
                    out = []
                    while events:
                        event, events = events
                        out.insert(0, event)
                    return cost, out
                for move in self.moves(state):
                    value = (cost + move.cost, (move.event, events))
                    if move.blocks == 0:
                        kept.append((move.state, value))
                        continue
                    level = levels.setdefault(left - move.blocks, {})
                    if move.state not in level or value[0] < level[move.state][0]:
                        level[move.state] = value

    def after(self, done, pending, ended):
        """Ended jobs with a macro become pending, placed before the rest, while the others are done; ready
        steps come after. The longest go first, since a sampler may need a further block from its state."""
        done = done | {j.name for j in ended if not j.take}
        pending = tuple(sorted((j for j in ended if j.take), key=lambda j: -j.blocks)) + pending
        ready = tuple(s for s in self.steps if s.name not in done and s not in pending and s.after <= done)
        return done, pending + ready

    def moves(self, state):
        lone = len(state.slots) - 1
        if state.pending:
            thing, rest = state.pending[0], state._replace(pending=state.pending[1:])
            done, pending = self.after(state.done | {thing.name}, rest.pending, [])
            yield Move(state._replace(done=done, pending=pending), 0, 0, ('do', thing, None))
            extra = self.woven.get(thing.take.split('(')[0])
            if extra:
                yield from self.rides(rest, thing, extra, (0, lone))
            return
        if self.woven:
            yield from self.rides(state, None, self.short[1], (lone,))
        for width, counts, fresh in self.fillings(state):
            yield self.call(state, width, counts, fresh)

    def waiting(self, state):
        """The chains that can start."""
        running = [s[0] for s in state.slots if s]
        unstarted = [c for c in self.chains if c.name not in state.done and c not in running]
        return [c for c in unstarted if c.after[0] <= state.done]

    def fillings(self, state):
        """Yields the possible next calls: width, streams taken from each queue, {slot: job that starts}."""
        slots, done = state.slots[:-1], state.done
        if any(isinstance(j, Chain) and not j.after[b] <= done for j, b in filter(None, slots)):
            return
        running, waiting = [s[0] for s in state.slots if s], self.waiting(state)
        for width in self.widths:
            if any(slots[width:]):
                continue
            heads = [i for i in range(min(2, width)) if not slots[i]]
            for begun in assignments(heads, waiting):
                free = [i for i in range(width) if not slots[i] and i not in begun]
                ready = [list(itertools.takewhile(lambda s: s.after <= done, queue[n:n + len(free)]))
                         for queue, n in zip(self.queues, state.started)]
                for counts in itertools.product(*(range(len(r) + 1) for r in ready)):
                    streams = [s for r, n in zip(ready, counts) for s in r[:n]]
                    if len(streams) > len(free) or not (streams or begun or any(slots)):
                        continue
                    if any(state.end + s.blocks * 168 + SPARE > STRIDE for s in streams):
                        continue
                    if WITHOUT == 'riding' and len({*map(type, [*streams, *begun.values(), *running])}) > 1:
                        continue
                    lowest, highest = tuple(free[:len(streams)]), tuple(free[len(free) - len(streams):])
                    for order in dict.fromkeys((tuple(streams), tuple(reversed(streams)))):
                        for places in dict.fromkeys((lowest, highest)):
                            yield width, counts, {**begun, **dict(zip(places, order))}

    def call(self, state, width, counts, fresh):
        now = tuple((fresh[i], 0) if i in fresh else s for i, s in enumerate(state.slots[:-1]))
        jobs = [s for s in now if s]
        top = 1 + max(i for i, s in enumerate(now) if s)
        short = top in self.short and all(j.short for j, _ in jobs)
        seeds = {(j.kind, j.seed) if isinstance(j, Stream) else 'clear' for j in fresh.values()}
        ended = [j for j, b in jobs if b + 1 == j.blocks]
        later = tuple((s[0], s[1] + 1) if s and s[0] not in ended else None for s in now)
        end = state.end + 168 if any(s and isinstance(s[0], Stream) for s in later) else 0
        done, pending = self.after(state.done, (), ended)
        cost = (self.short[top] if short else self.widths[width]) + SEEDING * len(seeds)
        if ended or fresh:
            cost += HANDLING
        following = State(added(state.started, counts), later + state.slots[-1:], done, end, pending)
        return Move(following, cost, len(jobs), ('call', 0 if short else width, now))

    def riders(self, state, places):
        """Yields the blocks that can be computed independently, of chains and of streams of one block: slot,
        job, block, streams taken from each queue."""
        none = (0,) * len(self.queues)
        for i in places:
            if state.slots[i]:
                j, b = state.slots[i]
                if isinstance(j, Chain) and j.after[b] <= state.done:
                    yield i, j, b, none
                continue
            for c in self.waiting(state):
                yield i, c, 0, none
            for n, (queue, head) in enumerate(zip(self.queues, state.started)):
                if head < len(queue) and queue[head].after <= state.done and queue[head].blocks == 1:
                    yield i, queue[head], 0, none[:n] + (1,) + none[n + 1:]

    def rides(self, state, thing, extra, places):
        """Moves that compute one block in one of the places, woven with thing, or unwoven if thing is
        None."""
        before = state.done | {thing.name} if thing else state.done
        for i, j, b, counts in self.riders(state, places):
            ends = b + 1 == j.blocks
            done, pending = self.after(before, state.pending, [j] if ends else [])
            slots = state.slots[:i] + (None if ends else (j, b + 1),) + state.slots[i + 1:]
            cost = extra + HANDLING + (SEEDING if b == 0 else 0)
            following = State(added(state.started, counts), slots, done, state.end, pending)
            yield Move(following, cost, 1, ('do', thing, (i, j, b)))


def assignments(slots, chains):
    """Yields the ways to start some of the chains in some of the slots."""
    for n in range(len(slots) + 1):
        for some in itertools.combinations(slots, n):
            for these in itertools.permutations(chains, n):
                yield dict(zip(some, these))


# The text

class Calls:
    """RUN, CHAIN1 or CHAIN2 (width 0), count times."""

    def __init__(self, width, at, inputs):
        self.width, self.at, self.inputs, self.count = width, at, inputs, 1

    def __str__(self):
        assert self.count <= 5 or 'ZEROS' not in self.inputs  # pool.h has five blocks of zeros
        if self.width:
            return f'RUN({self.width}, {self.at}, {self.count}, 168, {", ".join(self.inputs)})'
        return f'CHAIN{len(self.inputs)}({self.at}, {self.count}, {", ".join(self.inputs)})'


def seeds(started):
    """SEED for each kind and source among the streams that start: (slot, kind, source, tail)."""
    for kind, source in sorted({s[1:3] for s in started}):
        tail = {s[0]: s[3] for s in started if s[1:3] == (kind, source)}
        mask = sum(1 << i for i in tail)
        yield kind, hex(mask), source, [tail.get(i) for i in range(max(tail) + 1)]


def wipes(dirty):
    """WIPE per slot, in multiples of 64 bytes."""
    assert all(n <= STRIDE for n in dirty.values())
    return [f'WIPE({i}, {-(-n // 64) * 64})' for i, n in sorted(dirty.items()) if n]


def block(slot):
    """The input of a slot."""
    return f'{slot[0].name}({slot[1]})' if slot and isinstance(slot[0], Chain) else 'ZEROS'


def continues(call):
    """Whether a stream goes on in the call, in which case its output has to follow that of the call
    before."""
    return any(s and isinstance(s[0], Stream) and s[1] > 0 for s in call[2])


def size(job):
    return 64 if job.short else 168 * job.blocks


def joined(line):
    """Consecutive ENTRY macros sharing an offset become one ENTRIES, with a digit each for entry and slot +
    1, last first."""
    def entries(m):
        pairs = re.findall(r'\((\d+), (\d+)', m[0])
        return f'ENTRIES({m[2]}, 0x' + ''.join(f'{int(e):x}{int(s) + 1:x}' for e, s in reversed(pairs)) + ')'
    return re.sub(r'(ENTRY\(\d+, \d+, (\d+)\))( ENTRY\(\d+, \d+, \2\))*', entries, ' '.join(map(str, line)))


class Writer:
    """The plan as text, one line per group of calls. The spare area, numbered as the lone state, holds the
    output of riders and output that a call would overwrite while it is still needed."""

    def __init__(self, spare, events):
        self.spare = spare
        self.calls = [e for e in events if e[0] == 'call']  # those to come
        self.lines = [[]]
        self.place = {}   # job: (slot, offset) of output not yet taken
        self.secret = {}  # slot: whether its state is secret, also after its job has ended
        self.dirty = {}   # slot: up to which byte output was written while the state was secret
        self.at = 0       # the offset for the output of the next call
        for kind, a, b in events:
            if kind == 'call':
                self.call(a, b)
            elif b:
                self.ride(a, *b)
            else:
                self.lines[-1].append(self.macro(a))
        self.lines.append(wipes(self.dirty))

    def text(self):
        return [joined(line) for line in self.lines if line]

    def in_the_way(self, slots, at, n):
        """The jobs whose output lies in bytes at to at + n of one of the slots."""
        return [j for j, (i, p) in self.place.items() if i in slots and at < p + size(j) and p < at + n]

    def set_aside(self, job):
        """Gives the job the first free place in the spare area."""
        offsets = range(0, STRIDE - SPARE - size(job) + 1, 64)
        at = next(a for a in offsets if not self.in_the_way([self.spare], a, size(job)))
        self.place[job] = self.spare, at
        return at

    def soil(self, slot, end):
        self.dirty[slot] = max(self.dirty.get(slot, 0), end)

    def macro(self, thing, rider=None):
        """The macro of a job, with the place of its output, or of a step, with the output that it uses."""
        name, _, index = thing.take[:-1].partition('(')
        args = [index] if index else []
        source = thing.uses if isinstance(thing, Step) else thing.name
        for job in [j for j in self.place if j.name == source]:
            slot, at = self.place.pop(job)
            args.append(f'OUT({slot}, {at})' if isinstance(thing, Step) else f'{slot}, {at}')
        if rider:
            name += '_WITH'
            args.append(rider)
        return f'{name}({", ".join(args)})'

    def ride(self, thing, slot, job, b):
        line = []
        if b == 0 and isinstance(job, Chain):
            line.append(f'LONE_CLEAR({slot})')
        elif b == 0:
            line.append(f'LONE_SEED({job.kind}, {slot}, {job.seed}, {hex(job.tail)})')
        source = block((job, b))
        line.append(self.macro(thing, f'{slot}, {source}') if thing else f'LONE({source})')
        self.secret[slot] = job.secret
        if b + 1 == job.blocks:
            at = self.set_aside(job)
            line.append(f'COPY({slot}, {at}, {64 if job.short else 136})')
            if job.secret:
                self.soil(self.spare, at + 136)
        self.lines.append(line)

    def begin_group(self):
        """Calls through which streams go on write consecutive blocks, from the offset that overwrites
        least."""
        group = self.calls[:1] + list(itertools.takewhile(continues, self.calls[1:]))

        def clashes(at):
            return sum(len(self.in_the_way(range(width or 2), at + 168 * k, 168))
                       for k, (_, width, _) in enumerate(group))
        self.at = min(range(0, STRIDE - SPARE - 168 * len(group) + 1, 64), key=clashes)

    def call(self, width, slots):
        if not continues(self.calls[0]):
            self.begin_group()
        self.calls.pop(0)
        at, line = self.at, []
        jobs = [(i, s[0], s[1]) for i, s in enumerate(slots) if s]
        inputs = [block(s) for s in (slots + (None,))[:2]]
        if not width and jobs[-1][0] == 0:
            inputs.pop()
        for job in self.in_the_way(range(width or len(inputs)), at, 168):
            assert job.blocks == 1
            slot, old = self.place.pop(job)
            to = self.set_aside(job)
            line.append(f'MOVE({slot}, {old}, {to})')
            self.soil(self.spare, to + 168)
        started = [(i, j.kind, j.seed, j.tail) for i, j, b in jobs if b == 0 and isinstance(j, Stream)]
        for kind, mask, source, tails in seeds(started):
            tails = ', '.join('0' if t is None else hex(t) for t in tails)
            line.append(f'SEED({kind}, {mask}, {source}, {tails})')
        cleared = sum(1 << i for i, j, b in jobs if b == 0 and isinstance(j, Chain))
        if cleared:
            line.append(f'CLEAR({cleared})')
        self.secret.update({i: j.secret for i, j, _ in jobs})
        for i in range(width or self.spare):  # more than chain1 and chain2 write
            if self.secret.get(i):
                self.soil(i, at + 168)

        # A call that only continues the jobs of the call before adds to its count, within the limits of
        # machine.h.
        last = self.lines[-1][-1] if self.lines[-1] else None
        merges = isinstance(last, Calls) and last.width == width and not line and \
            not any(isinstance(j, Chain) and b in j.breaks for _, j, b in jobs)
        if merges and width and last.count < 5 and last.at + last.count * 168 == at:
            last.count += 1
        elif merges and not width and last.count < 12:
            last.count += 1
            last.at = at  # chain1 and chain2 write after the last block only
        else:
            self.lines.append(line + [Calls(width, at, inputs)])
        for i, j, b in jobs:
            if b + 1 == j.blocks:
                self.place[j] = i, at - 168 * b if isinstance(j, Stream) else at
        self.at += 168


def plan(task):
    pool, k, i = task
    name, queues, chains, steps = list(mlkem(k))[i]
    widths, short = POOLS[pool]
    woven = {} if WITHOUT else WOVEN.get(pool, {})
    cost, events = Search(widths, short, woven, queues, chains, steps).cheapest()
    return f'PLAN_{pool}_kem{k}_{name}', f'about {cost} cycles', Writer(max(widths), events).text()


def write(path, generator, plans):
    """plans: name, remark, lines. A plan with the text of an earlier one is defined as that one."""
    out, seen = [f'/* Written by gen/{generator}. One line for each call of Keccak. */'], {}
    for name, remark, lines in plans:
        same = seen.setdefault(tuple(lines), name)
        out.append(f'/* {remark} */')
        out.append(' \\\n  '.join([f'#define {name}'] + (lines if same == name else [same])))
    with open(path, 'w') as file:
        file.write('\n'.join(out) + '\n')


if __name__ == '__main__':
    tasks = itertools.product(POOLS, (2, 3, 4), range(6))
    write('c/plans.h', 'plan.py', multiprocessing.Pool().map(plan, tasks, 1))
