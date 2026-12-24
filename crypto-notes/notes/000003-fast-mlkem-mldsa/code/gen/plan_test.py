"""Checks c/plans.h and c/plans_dsa.h against the jobs and steps that plan.py and plan_dsa.py list, without
their searches and writers. Replay follows the macros of c/pool.h with names in place of bytes. Run from the
directory code."""
import pathlib
import re
import unittest

import plan
import plan_dsa
from plan import POOLS, STRIDE, WOVEN

MACRO = r'(\w+)\(((?:[^()]|\([^()]*\))*)\)'


class Job:
    """A job or step of either generator. after holds one set per block; a step has no blocks."""

    def __init__(self, name, take, after, blocks=0, seed=None, secret=False, breaks=(), size=64, uses=None):
        self.name, self.take, self.after, self.blocks = name, take, [set(a) for a in after], blocks
        self.seed, self.secret, self.breaks, self.uses = seed, secret, breaks, uses
        self.size = size  # bytes that are read of each block of output; a chain has one such block


def operations():
    """Yields the name and the jobs of each operation."""
    for k in 2, 3, 4:
        for name, queues, chains, steps in plan.mlkem(k):
            jobs = [Job(s.name, s.take, [s.after], s.blocks, (s.kind, s.seed, s.tail), s.secret,
                        size=64 if s.short else int(s.kind[2:])) for s in sum(queues, [])]
            jobs += [Job(c.name, c.take, c.after, c.blocks, None, c.secret, c.breaks) for c in chains]
            yield f'kem{k}_{name}', jobs + [Job(s.name, s.take, [s.after], uses=s.uses) for s in steps]
    for level, *sizes in plan_dsa.SETS:
        for name, queues, chains, steps in plan_dsa.operations(*sizes):
            def take(j):
                return f'{j.take[0].replace("IES", "Y")}({"".join(map(str, j.take[1:2]))})'
            jobs = [Job(s.name, take(s), [s.after], s.blocks, s.seed, s.secret,
                        size=168 if s.seed[0] == '4_168' else 136) for s in sum(queues, [])]
            jobs += [Job(c.name, take(c), c.after, c.blocks, None, c.secret, c.breaks) for c in chains]
            yield f'dsa{level}_{name}', jobs + [Job(n, macro, [after]) for n, macro, after in steps]


def macros(text):
    """Macro names and their arguments. ENTRIES is split; OUT(slot, at) becomes two arguments."""
    for name, inner in re.findall(MACRO, re.sub(r'OUT\((.*?)\)', r'\1', text)):
        args = [int(a, 0) if re.fullmatch(r'0x\w+|\d+', a) else a for a in inner.split(', ') if a]
        if name != 'ENTRIES':
            yield name, args
        elif len(args) == 4:
            yield from (('ENTRY', [args[0] + i, args[2] + i, args[3]]) for i in range(args[1]))
        else:
            pairs = [args[1] >> shift & 255 for shift in range(0, 64, 8)]
            yield from (('ENTRY', [b >> 4, b % 16 - 1, args[0]]) for b in pairs if b)


class Replay:
    """state: per slot the job and the number of its blocks computed, (None, 0) after CLEAR, or None. out:
    for each slot and byte the job, block and byte written there. A state stays secret until its slot starts
    a public job; dirty holds the bytes written from secret states."""

    def __init__(self, pool, jobs, text, rotates):
        (self.widths, self.short), self.jobs, self.rotates = POOLS[pool], jobs, rotates
        self.spare = max(self.widths)  # the number of the lone state and of the spare area
        self.state, self.secret, self.out = {}, {}, {}
        self.started, self.done, self.dirty = set(), set(), set()
        assert not re.sub(MACRO, '', text).strip(' \\\n')
        code = list(macros(text))
        while code:
            name, args = code.pop(0)
            if re.match('LONE|COPY|.*_WITH', name):  # these reach slot 0 and the lone state only
                slot = {'LONE': 0, 'LONE_SEED': args[1 % len(args)]}.get(name, args[-2 * ('_WITH' in name)])
                assert pool in WOVEN and slot in (0, self.spare)
            if code and code[0][0] == 'PAD_PK':
                self.take(f'{name}({args[0]}) {code.pop(0)[0]}()', [])
            elif name.lower() in vars(Replay):
                getattr(self, name.lower())(*args)
            elif name.endswith('_WITH'):
                self.permute(*args[-2:], 0)
                self.macro(name[:-5], args[:-2])
            else:
                self.macro(name, args)
        assert self.done == {j.name for j in jobs} and not self.dirty

    def start(self, slot, job):
        assert job.name not in self.started and slot <= self.spare
        self.started.add(job.name)
        self.state[slot], self.secret[slot] = (job, 0), job.secret

    def seed(self, kind, mask, source, *tails):
        assert not any(tail for i, tail in enumerate(tails) if not mask >> i & 1)
        for slot in (i for i in range(mask.bit_length()) if mask >> i & 1):
            assert slot < self.spare
            self.lone_seed(kind, slot, source, tails[slot])

    def lone_seed(self, kind, slot, source, tail):
        job, = (j for j in self.jobs if j.seed == (kind, source, tail))
        assert job.after[0] <= self.done
        self.start(slot, job)

    def clear(self, mask):
        assert mask < 4  # chains run in slots 0 and 1
        for slot in (i for i in range(self.spare) if mask >> i & 1):
            self.lone_clear(slot)

    def lone_clear(self, slot):
        assert self.state.get(slot) != (None, 0)
        self.state[slot] = None, 0

    def permute(self, slot, source, k):
        """Absorbs block k from source on, and permutes."""
        job, b = self.state.get(slot) or (False, 0)
        if source != 'ZEROS':
            name, first = re.fullmatch(r'(\w+)\((\d+)\)', source).groups()
            if job is None:
                job, = (j for j in self.jobs if j.name == name)
                self.start(slot, job)
            assert job.name == name and not job.seed and b == int(first) + k and job.after[b] <= self.done
            assert k == 0 or b not in job.breaks
        else:
            assert k < 5 and not (job and not job.seed and b < job.blocks)
        self.state[slot] = (job, b + 1) if job else None
        if job and not job.take and b + 1 == job.blocks:
            self.done.add(job.name)

    def write(self, slot, to, at, n):
        assert at % 8 == n % 8 == 0 and at + n <= STRIDE
        job, b = self.state.get(slot) or (None, 0)
        for i in range(n):
            self.out[to, at + i] = job, b - 1, i
            if self.secret.get(slot):
                self.dirty.add((to, at + i))

    def calls(self, slots, at, count, step, size, sources):
        for k in range(count):
            for slot in range(slots):
                self.permute(slot, sources[slot] if slot < len(sources) else 'ZEROS', k if slot < 2 else 0)
                self.write(slot, slot, at + k * step, size)

    def run(self, width, at, count, step, *sources):
        assert width in self.widths and count <= 5 and step == 168
        self.calls(width, at, count, step, 168, sources)

    def chain1(self, at, count, *sources):
        assert len(sources) in self.short and count <= 12
        self.calls(len(sources), at, count, 0, 64, sources)
        self.state.update(dict.fromkeys(range(len(sources), min(self.widths))))  # may be overwritten
    chain2 = chain1

    def lone(self, source):
        self.permute(self.spare, source, 0)

    def copy(self, slot, to, n):
        assert n <= 200
        self.write(slot, self.spare, to, n)

    def move(self, slot, at, to):
        assert to + 136 <= STRIDE
        for i in range(136):
            self.out[self.spare, to + i] = self.out[slot, at + i]
            if (slot, at + i) in self.dirty:
                self.dirty.add((self.spare, to + i))

    def wipe(self, slot, n):
        assert 0 < n <= STRIDE and n % 64 == 0 and slot <= self.spare
        for i in range(n):
            self.out.pop((slot, i), None)
            self.dirty.discard((slot, i))

    def macro(self, name, args):
        index = args[:len(args) % 2]  # a place has two numbers
        self.take(f'{name}({"".join(map(str, index))})', args[len(index):])

    def take(self, macro, place):
        """The macro's job or step may run; the output it reads is in the place."""
        job, = (j for j in self.jobs if j.take == macro)
        assert job.name not in self.done and job.after[-1] <= self.done
        source = next((j for j in self.jobs if j.name == job.uses), job)
        assert bool(place) == bool(source.blocks)
        for k in range(source.blocks if source.seed else min(1, source.blocks)):
            slot, at = place
            assert at < 5 or not self.rotates
            at = 168 * ((at + k) % 5) if self.rotates else at + 168 * k
            block = k if source.seed else source.blocks - 1
            assert all(self.out.get((slot, at + i)) == (source, block, i) for i in range(source.size))
        if re.match('ENTRY|SMALL|TAKE_C', macro):  # samplers may squeeze further blocks from the state
            assert self.state[place[0]] == (job, job.blocks)
        self.done.add(job.name)


def plans():
    """The text of each plan by name."""
    text = pathlib.Path('c/plans.h').read_text() + pathlib.Path('c/plans_dsa.h').read_text()
    found = dict(re.findall(r'#define (\w+) \\\n((?:.*\\\n)*.*)', text))
    return {name: found.get(body.strip(), body) for name, body in found.items()}


class Plans(unittest.TestCase):
    def test_all(self):
        texts, names = plans(), []
        for name, jobs in operations():
            for pool in POOLS:
                names.append(f'PLAN_{pool}_{name}')
                with self.subTest(names[-1]):
                    Replay(pool, jobs, texts[names[-1]], 'dsa' in name)
        self.assertEqual(sorted(names), sorted(texts))

    def test_faults(self):
        """In six plans, one macro after another is left out, is repeated or has a number changed."""
        texts, jobs = plans(), dict(operations())
        for pool, name in (('neon', 'kem3_decaps'), ('neon', 'kem2_keygen'), ('avx512', 'kem4_encaps'),
                           ('avx2', 'dsa44_sign'), ('sha3', 'dsa44_verify'), ('avx512', 'dsa65_keygen')):
            text = texts[f'PLAN_{pool}_{name}']
            for m in re.finditer(MACRO, text):
                for new in faults(m[0]):
                    with self.subTest((pool, name, m[0], new)), self.assertRaises(Exception):
                        Replay(pool, jobs[name], text[:m.start()] + new + text[m.end():], 'dsa' in name)


def faults(macro):
    """A copy may be repeated; a wipe may be repeated or cover more than it needs to."""
    yield ''
    if macro.startswith('WIPE'):
        yield re.sub(r'\d+\)', '56)', macro)
        yield re.sub(r'\d+\)', lambda n: f'{int(n[0][:-1]) + 8})', macro)
        return
    if not macro.startswith('COPY'):
        yield macro + ' ' + macro
    for n in re.finditer(r'\b(0x\w+|\d+)\b', macro):
        yield f'{macro[:n.start()]}{int(n[0], 0) ^ 1}{macro[n.end():]}'


if __name__ == '__main__':
    unittest.main()
