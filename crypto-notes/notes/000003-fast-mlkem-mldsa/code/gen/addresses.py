"""Checks that the order of a block keeps accesses to the same bytes under different base registers in order,
which Function.waits takes to be disjoint.

Each function that no other calls is run on its general registers, with the functions that it calls. A value
is a sum of unknowns and a number. The unknowns are the arguments and the results of instructions that are not
followed, for example loads of words that the function has not stored. Addresses with the same unknowns are
compared. Those sharing only some may overlap; those sharing none are assumed disjoint. A loop with an unknown
count runs twice. Unknown branches forward are not taken in one run and taken in another.
"""
import collections
import itertools

from core import Mem, reg_of

MOVES = set('mov movl movq movz vmovq'.split())
SUMS = {'add': 1, 'addq': 1, 'sub': -1, 'subq': -1, 'subs': -1}
STEPS = {'decl': -1, 'decq': -1, 'incq': 1}
WORDS = set('ldp ldr movq stp str vmovq'.split())  # these move whole addresses to and from memory
NUMBER = frozenset()  # of pairs (unknown, factor)
names = itertools.count()


def unknown():
    return frozenset([(next(names), 1)]), 0


def key(r):
    r = reg_of(r).whole
    return (r.kind, r.number) if r.fixed else r


def plus(a, b, factor=1):
    terms = collections.Counter(dict(a[0]))
    terms.update({x: factor * k for x, k in b[0]})
    return frozenset((x, k) for x, k in terms.items() if k), a[1] + factor * b[1]


class Run:
    def __init__(self, file, f, forward):
        self.forward = forward
        self.file, self.memory, self.seen, self.met = file, {}, set(), set()
        self.regs = collections.defaultdict(unknown)
        self.function(f)

    def value(self, a):
        if isinstance(a, int):
            return NUMBER, a
        if isinstance(a, str):
            return unknown()
        if not isinstance(a, Mem):
            return self.regs[key(a)]
        return plus(plus(self.value(a.base or 0), (NUMBER, a.offset)), self.value(a.index or 0), a.scale)

    def step(self, ins):
        """Returns the result, which a branch may test."""
        op, args, m = ins.op, ins.args, ins.load or ins.store
        at, result = m and self.value(m), unknown()
        words = [a for a in args if a is not m] if op in WORDS and m else []
        for i, a in enumerate(words if ins.store else []):
            self.memory[at[0], at[1] + 8 * i] = self.value(a)
        if op in MOVES and not m or op == 'leaq':
            result = self.value(args[1])
        elif op in STEPS and not m:
            result = plus(self.value(args[0]), (NUMBER, STEPS[op]))
        elif op in SUMS and reg_of(args[0]).kind == 'g' and not m:
            a, b, *shift = args if op[-1] == 'q' else args[1:]
            factor = 2 ** int(shift[0].removeprefix('lsl #')) if shift else 1
            result = plus(self.value(a), self.value(b), factor * SUMS[op])
        elif op == 'csel' or op.startswith('cmov'):  # may lie near either choice
            first, second = args[1:3] if op == 'csel' else args
            result = plus(plus(self.value(first), self.value(second)), result)
        moved = m and m.step is not None and plus(self.value(m.base), self.value(m.step))
        for n, r in enumerate(ins.writes):
            self.regs[key(r)] = unknown() if n else result
        for i, a in enumerate(words if ins.load else []):
            self.regs[key(a)] = self.memory.get((at[0], at[1] + 8 * i)) or unknown()
        if moved:
            self.regs[key(m.base)] = moved
        return result

    def function(self, f):
        place = {b.label: n for n, b in enumerate(f.blocks)}
        n, visits = 0, {}
        while n < len(f.blocks):
            block, result, accesses = f.blocks[n], unknown(), []
            visits[n] = visits.get(n, 0) + 1
            assert visits[n] <= 1024, f.name
            self.met.add(block)
            for group, first in enumerate(block.code + block.end):
                for ins in first.all():
                    m = ins.load or ins.store
                    if m and group < len(block.code):
                        accesses.append((group, m.region or m.base, *self.value(m), m.size, bool(ins.store)))
                    if ins.op == f.machine.call or f.machine.jumps(ins) and self.file.callee(ins):
                        self.function(self.file.callee(ins))
                    elif 'target' not in ins.options:
                        result = self.step(ins)
            check(f, block, f.arranged[0][n], accesses, self.seen)
            n = place[block.end[-1].options['target']] if self.taken(f, n, place, result, visits) else n + 1

    def taken(self, f, n, place, result, visits):
        if not f.blocks[n].end:
            return False
        branch = f.blocks[n].end[-1]
        if f.machine.jumps(branch):
            return visits[n] <= 2
        if branch.op in ('cbnz', 'cbz'):
            result = self.value(branch.args[0])
        counted = result[0] == NUMBER and result[1] >= 0
        if branch.op in ('b.ne', 'cbnz', 'cbz', 'jne') and counted:
            return (result[1] == 0) == (branch.op == 'cbz')
        return visits[n] % 2 == 1 if place[branch.options['target']] <= n else self.forward


def check(f, block, order, accesses, seen):
    if order == sorted(order) or (block, *accesses) in seen:
        return
    seen.add((block, *accesses))
    place = {group: p for p, group in enumerate(order)}
    for k, (j, base, terms, at, size, stores) in enumerate(accesses):
        for i, other, others, start, length, stored in accesses[:k]:
            if (stores or stored) and base is not other and place[j] < place[i]:
                apart = at + size <= start or start + length <= at
                assert apart if terms == others else not dict(terms).keys() & dict(others).keys(), \
                    f'{f.name}: {block.code[i].op} and {block.code[j].op} may touch the same bytes'


def check_file(file):
    called = {file.callee(i) for f in file.functions for b in f.blocks for i in b.sequence()}
    runs = [Run(file, f, forward) for f in file.functions if f not in called for forward in (False, True)]
    met = set().union(*(run.met for run in runs))
    for f in file.functions:
        assert all(b in met for b in f.blocks if b.code), f'{f.name}: code that no run reaches'
