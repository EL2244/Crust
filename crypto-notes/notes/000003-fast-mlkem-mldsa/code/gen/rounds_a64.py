"""Rounds of Keccak-f[1600] for AArch64, as instructions on values, in an order that is given as a list of
names.

One loop iteration has one round on two states in vector registers (pair is 1), or per rounds on one state in
general registers, or both interleaved. Lane (x, y) has the number p = x + 5y. The steps of a round on vectors
are named:

    sp Sp       add lane p to its column sum; S leaves it to the column's next s, which adds three (eor3)
    Dx          the word D of theta (rax1), or ax ix dx: double, insert the top bit, add
    Rp          add D to lane p and rotate it (xar), or ep lp rp: add, shift left, insert the rest
    Xp          lane p of chi (bcax), or np op: and-not, add
    kn j        load the round's constant through pointer n, add it

A + before a name means the next iteration's round. In general registers the names begin with the index of the
round in the iteration. Pp and Qp store lane p on the stack and load it back, as these orders need 31
registers. pn loads the address of the constants as pointer n, and mn advances it. ax and lp also rotate in
general registers where rotated operands are slow (apple). tools/search_rounds.c finds orders
(orders/keccak_*.names) by timing them; plain gives the order to read.

The rounds do not use the registers and orders of core.py: they fill every register, and a loop has to end
with each value where it began. Rounds rejects an order in which a step lacks an operand, adds a lane twice or
finds the wrong word on the stack, take_registers allocates registers to the results, close renames them so
that the loop needs no moves, and check confirms the outcome of both.
"""
import itertools
import random

import keccak
from core import PLAIN

RHO = [keccak.RHO[lane] for lane in keccak.LANES]
SOURCE = [keccak.LANES.index(keccak.SOURCE[lane]) for lane in keccak.LANES]  # the lane that pi moves here
TARGET = [SOURCE.index(p) for p in range(25)]

# Logical instructions on general registers can rotate their second operand, on Neoverse cores at no cost, so
# no rotation is carried out there: a register holds its value rotated right by a number of bits (turn), the
# same after each round. A result has the turn of the first operand. A lane takes the turn of its D, and rho
# adds to it. A result of chi can take the turn of any of its three operands. Lanes 0, 3 and 4 take that of
# lane 0, which is zero, and pass it on to the sums of their columns, and these to D.
TURN_D = [0, 0, 1, 1, 0]
TURN = [0 if p in (3, 4) else (TURN_D[s % 5] + RHO[s]) % 64 for p, s in enumerate(SOURCE)]
PARK, NEXT = 0, 8  # offsets on the stack: the lane stored by P, and the address of the next row of constants
GENERAL = list(range(18)) + list(range(19, 31))
CHI_ORDER = list(zip('nnnononooo', [0, 1, 2, 2, 3, 3, 4, 4, 0, 1]))  # a row, with at most three n live


class Value:
    """The result of an instruction. kind is g or v; a register assigned beforehand is a preference."""

    def __init__(self, kind, turn=0):
        self.kind, self.turn, self.reg = kind, turn, None


class Rounds:
    """Executes named steps. code has (mnemonic, result, operands, number). has keeps values by (kind of
    register, round, name, number): a lane before the round, c column sum, d, e lane plus D, b operand of chi,
    n and-not, z lane 0 before iota, k constant. A step that cannot run here raises KeyError."""

    def __init__(self, names, pair, per):
        self.pair, self.per, self.code = pair, per, []
        self.parked = None  # the lane on the stack
        rotates = any(name[0].isdigit() and name[1:] == 'l1' for name in names)
        self.turn = [0] * 25 if rotates else TURN
        # A row of the table has the pair's constant twice, the other constants, and last the flag to continue
        # the loop.
        self.size = (16 * pair + 8 * per + 8 + 15) // 16 * 16
        self.has = {}
        if pair:
            self.has.update({('v', 0, 'a', p): Value('v') for p in range(25)})
        if per:
            self.has.update({('g', 0, 'a', p): Value('g', self.turn[p]) for p in range(25)})

    def emit(self, op, kind, operands, number=None, turn=0):
        """kind is None for a store, and for sri, which changes its first operand."""
        result = Value(kind, turn) if kind else None
        self.code.append((op, result, operands, number))
        return result

    def logic(self, op, n, m, more=0):
        """n op (m rotated left by more), with the turn of n."""
        return self.emit(op, n.kind, [n, m], (n.turn - m.turn - more) % 64 or None, n.turn)

    def early(self, name):
        """Whether the step belongs to the next iteration's rounds."""
        return name[0] == '+' or self.per > 0 and name[0] == str(self.per)

    def run(self, names, t, row=0, advances=False):
        """Loop iteration t; returns its code. row is the offset of its constants from the address stored at
        NEXT."""
        start = len(self.code)
        for name in names:
            if name[0].isdigit():
                kind, r, name = 'g', self.per * t + int(name[0]), name[1:]
            elif name[0] == '+':
                kind, r, name = 'v', t + 1, name[1:]
            else:
                kind, r = 'v', t
            letter, p = name[0], int(name[1:] or 0)
            if letter in 'pkm':
                self.table(kind, r, letter, p, t, row, advances)
            else:
                self.step(kind, r, letter, p)
        return self.code[start:]

    def table(self, kind, r, letter, p, t, row, advances):
        has = self.has
        if r >= (self.per if kind == 'g' else 1) * (t + 1):
            raise KeyError("the row has the constants of this iteration's rounds only")
        if letter == 'p':
            if ('', t, 'm', 0) in has:
                raise KeyError('NEXT has changed')
            has['', t, 'p', p] = self.emit('ldr', 'g', ['sp'], NEXT)
        elif letter == 'k':
            at = 16 * self.pair + 8 * (r - self.per * t) if kind == 'g' else 0
            has[kind, r, 'k', 0] = self.emit('ldr', kind, [has['', t, 'p', p]], row + at)
        else:
            pointer = has['', t, 'p', p]
            has['', t, 'm', 0] = None
            if advances:
                self.more = self.emit('ldr', 'g', [pointer], row + self.size - 8)
                following = self.emit('add', 'g', [pointer], row + self.size)
                self.emit('str', None, [following, 'sp'], NEXT)

    def step(self, kind, r, letter, p):
        """Step letter of round r on lane or column p."""
        has, emit, logic = self.has, self.emit, self.logic
        deferred = kind == 'g' and any(self.turn)

        def get(what, i=p):
            return has[kind, r, what, i]

        def put(what, value, i=p):
            has[kind, r, what, i] = value

        if letter in 'sS':
            self.add_to_column(kind, r, p, letter == 'S')

        # theta: D[x] = C[x - 1] ^ rol(C[x + 1], 1)
        elif letter == 'D':
            put('d', emit('rax1', 'v', [get('c', (p - 1) % 5), get('c', (p + 1) % 5)]))
        elif letter == 'a' and kind == 'g':
            put('u', emit('ror', 'g', [get('c', (p + 1) % 5)], 63))
        elif letter == 'a':
            put('t', emit('add', 'v', [get('c', (p + 1) % 5)] * 2))
        elif letter == 'i':
            emit('sri', None, [get('t'), get('c', (p + 1) % 5)], 63)
            put('u', get('t'))
        elif letter == 'd' and not deferred:
            put('d', logic('eor', get('c', (p - 1) % 5), get('u')))
        elif letter == 'd':
            left, right = get('c', (p - 1) % 5), get('c', (p + 1) % 5)
            d = logic('eor', right, left, -1) if TURN_D[p] else logic('eor', left, right, 1)
            assert d.turn == 0
            d.turn = TURN_D[p]  # right ^ ror(left, 1) is D rotated right by 1
            put('d', d)

        # theta, rho and pi
        elif letter == 'R':
            put('b', emit('xar', 'v', [get('a'), get('d', p % 5)], 64 - RHO[p]), TARGET[p])
        elif letter == 'e':
            lane = get('q' if (kind, r, 'P', p) in has else 'a')
            e = logic('eor', get('d', p % 5), lane)
            if deferred:
                e.turn = (e.turn + RHO[p]) % 64
            if deferred or p == 0:
                put('b', e, TARGET[p])
            else:
                put('e', e)
        elif letter == 'l' and kind == 'g':
            put('b', emit('ror', 'g', [get('e')], 64 - RHO[p]), TARGET[p])
        elif letter == 'l':
            put('l', emit('shl', 'v', [get('e')], RHO[p]))
        elif letter == 'r':
            emit('sri', None, [get('l'), get('e')], 64 - RHO[p])
            put('b', get('l'), TARGET[p])

        # chi: b ^ (~u & v), and iota
        elif letter in 'noX':
            b, u, v = (get('b', p - p % 5 + (p + i) % 5) for i in range(3))
            if letter == 'n':
                # Lane 4 needs the turn of u, which is lane 0: u | ~v is the complement, and eon undoes it.
                put('n', logic('orn', u, v) if deferred and p == 4 else logic('bic', v, u))
                return
            if letter == 'X':
                lane = emit('bcax', 'v', [b, v, u])
            elif deferred and p in (3, 4):
                lane = logic('eon' if p == 4 else 'eor', get('n'), b)
            else:
                lane = logic('eor', b, get('n'))
            assert lane.turn == (self.turn[p] if kind == 'g' else 0)
            if p:
                has[kind, r + 1, 'a', p] = lane
            else:
                put('z', lane)
        elif letter == 'j':
            has[kind, r + 1, 'a', 0] = logic('eor', get('z'), get('k'))

        # the lane on the stack
        elif letter == 'P':
            if (kind, r, 'b', TARGET[p]) in has or self.parked:
                raise KeyError('the lane has been used, or the place on the stack is not free')
            self.parked = get('a')
            put('P', emit('str', None, [self.parked, 'sp'], PARK))
        elif letter == 'Q':
            if self.parked is not get('a'):
                raise KeyError('the lane is not on the stack')
            self.parked = None
            put('q', emit('ldr', 'g', ['sp'], PARK, turn=self.turn[p]))
        else:
            raise KeyError(letter)

    def add_to_column(self, kind, r, p, later):
        """A column keeps up to two terms, under s, until all five lanes are added."""
        has, x = self.has, p % 5
        if (kind, r, 'added', p) in has:
            raise KeyError('the lane has been added')
        keys = [(kind, r, 's', x), (kind, r, 's', x + 5)]
        terms = [has.pop(key) for key in keys if key in has] + [has[kind, r, 'a', p]]
        if later:
            if len(terms) > 2:
                raise KeyError('a third term is left')
        elif len(terms) == 3:
            terms = [self.emit('eor3', 'v', terms)]
        elif len(terms) == 2:
            terms.sort(key=lambda v: v.turn != 0)  # the sum keeps a turn of zero
            terms = [self.logic('eor', *terms)]
        has[kind, r, 'added', p] = None
        if len(terms) == 1 and all((kind, r, 'added', q) in has for q in range(x, 25, 5)):
            has[kind, r, 'c', x] = terms[0]
        has.update(zip(keys, terms))


def plain(pair, per, sha3, deferred):
    """The order without a search: theta, then row by row."""
    vector = vector_round(sha3)
    if not per:
        return ['p0', 'm0'] + vector[:-1] + ['k0', 'j']
    general = []
    for i in range(per):
        steps = [f'{i}{name}' for name in general_round(deferred)]
        general += steps[:-10] + [f'p{i}', f'{i}k{i}'] + steps[-10:] + [f'{i}j']  # k before chi on row 4
    general.insert(len(general) - 11, f'm{per - 1}')
    return weave(vector, general, per) if pair else general


def vector_round(sha3):
    """All steps but the load of the constant."""
    columns = (1, 3, 0, 2, 4)
    if sha3:
        names = ['sSsSs'[p // 5] + str(p) for p in range(25)] + [f'D{x}' for x in columns]
    else:
        names = [f's{p}' for p in range(25)] + [f'{c}{x}' for x in columns for c in 'aid']
        names += [f'e{p}' for p in range(25)]
    for y in range(5):
        row = range(5 * y, 5 * y + 5)
        if sha3:
            names += [f'R{SOURCE[p]}' if p else 'e0' for p in row] + [f'X{p}' for p in row]
        else:
            names += [f'{c}{SOURCE[p]}' for p in row if p for c in 'lr']
            names += [f'{c}{5 * y + x}' for c, x in CHI_ORDER]
    return names + ['j']


def general_round(deferred):
    """All steps but those for the constant. Lane 5 is on the stack during theta."""
    others = [p for p in range(25) if p != 5]
    names = ['P5', 's5'] + [f's{p}' for p in others]
    names += [f'{c}{x}' for x in (1, 4, 2, 0, 3) for c in ('d' if deferred else 'ad')]
    names += [f'e{p}' for p in others] + ['Q5', 'e5']
    if not deferred:
        names += [f'l{p}' for p in range(1, 25)]
    return names + [f'{c}{5 * y + x}' for y in range(5) for c, x in CHI_ORDER]


def weave(vector, general, per):
    """Interleaves both lists evenly; with PLAIN the round on vectors stays in one piece. Directly after the
    last pointer, which holds a general register, comes the load of the pair's constant, on which j waits."""
    pointer, k = f'p{per - 1}', f'k{per - 1}'
    if PLAIN:
        at = general.index(pointer)
        return general[:at] + vector[:-1] + [pointer, k, 'j'] + general[at + 1:]
    names = [n for _, n in sorted(((i + .5) / len(l), n) for l in (vector, general) for i, n in enumerate(l))]
    names.insert(names.index(pointer) + 1, k)
    assert names.index(k) < names.index('j')
    return names


def take_registers(code, start, end, pool):
    """Each result takes the register assigned beforehand if it is free, else the one that has been free
    longest. The values in start have theirs, and those in end stay live to the end. Returns for each result
    its position, its kind and the registers free there, or None if there are too few registers."""
    last_use = {v: len(code) for v in end}
    for i, (_, _, operands, _) in enumerate(code):
        for v in operands:
            last_use[v] = max(last_use.get(v, 0), i)
    taken = {(v.kind, v.reg) for v in start}
    free = {kind: [r for r in pool[kind] if (kind, r) not in taken] for kind in pool}
    idle = []
    for i, (_, out, operands, _) in enumerate(code):
        for v in dict.fromkeys(operands):
            if v != 'sp' and last_use[v] == i:
                free[v.kind].append(v.reg)
        if out:
            if not free[out.kind]:
                return None
            idle.append((i, out.kind, set(free[out.kind])))
            if out.reg not in free[out.kind]:
                out.reg = free[out.kind][0]
            free[out.kind].remove(out.reg)
    return idle


def close(code, idle, wanted, pool, tries):
    """Renames registers so that the values in wanted end in the registers named there. Two registers that are
    both free at some position can exchange every value they hold from that position onward. Exchanges of this
    kind undo the permutation from the registers at the end to those wanted. When none helps, random ones are
    tried."""
    for kind in pool:
        goal = {v.reg: r for v, r in wanted.items() if v.kind == kind}
        rest = [r for r in pool[kind] if r not in goal]
        goal |= zip(rest, [r for r in pool[kind] if r not in goal.values()])
        places = [(i, regs) for i, k, regs in idle if k == kind and len(regs) > 1]
        if len(rest) > 1:
            places.append((len(code), set(rest)))
        done, chance = [], random.Random(1)

        def exchange(n, a, b):
            goal[a], goal[b] = goal[b], goal[a]
            done.append((places[n][0], a, b))
            for _, regs in places[n + 1:]:
                if (a in regs) != (b in regs):
                    regs ^= {a, b}

        def cycles():
            """By register, the first one of its cycle under goal."""
            first = {}
            for a in goal:
                r = a
                while r not in first:
                    first[r], r = a, goal[r]
            return first

        for _ in range(tries):
            cycle = cycles()
            for n, (_, regs) in chance.sample(list(enumerate(places)), len(places)):
                while len({cycle[r] for r in regs}) < len(regs):  # an exchange within a cycle cuts it in two
                    pairs = itertools.combinations(sorted(regs), 2)
                    exchange(n, *next((a, b) for a, b in pairs if cycle[a] == cycle[b]))
                    cycle = cycles()
            if all(goal[r] == r for r in goal):
                break
            for n in chance.sample(range(len(places)), 3):
                exchange(n, *chance.sample(sorted(places[n][1]), 2))
        else:
            return False
        for i, a, b in done:
            for _, v, _, _ in code[i:]:
                if v and v.kind == kind and v.reg in (a, b):
                    v.reg = a + b - v.reg
    return True


def check(code, start, live, wanted):
    """Follows the registers through the code: every operand is in its register when it is read, the values in
    live are in theirs at the end, and these are the registers wanted."""
    holds = {(v.kind, v.reg): v for v in start}
    assert len(holds) == len(set(start))
    for _, out, operands, _ in code:
        assert all(v == 'sp' or holds[v.kind, v.reg] is v for v in operands)
        if out:
            holds[out.kind, out.reg] = out
    assert all(holds[v.kind, v.reg] is v for v in live)
    assert all(v.reg == r for v, r in wanted.items())


def allocate(code, start, live, wanted, pool, tries=3000):
    idle = take_registers(code, start, live, pool)
    if idle is None or not close(code, idle, wanted, pool, tries):
        raise KeyError('registers')
    check(code, start, live, wanted)


class Loop:
    """Two loop iterations, first and second, after which every value is back in its register; more is the
    value to branch on. If the first name is once, the order allows a loop of one iteration, and second is
    empty. registers may name those of all results, one digit in base 32 each.

    If some steps belong to the next iteration's rounds, entry code with these steps alone (before) jumps to
    second, and exit code with the other steps alone (after) follows the loop. Only then do the lanes at the
    start (lanes) and at the end (result) differ, and spare has the registers that stay free while input is
    added."""

    def __init__(self, names, pair, per, registers=''):
        iterations = 2
        if names[0] == 'once':
            iterations, names = 1, names[1:]
        self.per, self.pool = per, {'g': GENERAL if per else [8, 9, 10], 'v': list(range(32))}
        m = Rounds(names, pair, per)
        early, lanes = [n for n in names if m.early(n)], dict(m.has)
        m.run(early, -1)
        at_entry = dict(m.has)
        self.first = m.run(names, 0, 0, iterations == 1)
        between = dict(m.has)
        self.second = m.run(names, 1, m.size, True) if iterations == 2 else []
        self.more, self.size, self.turn = m.more, m.size, m.turn

        # The values that enter the loop, each under one key, and those that take their places at its end.
        needed = {v for _, _, operands, _ in self.first for v in operands}
        start = {k: v for v, k in {v: k for k, v in at_entry.items() if v in needed}.items()}
        end = {key: m.has[self.later(key, iterations)] for key in start}
        code = self.first + self.second
        for v, digit in zip([out for _, out, _, _ in code if out], registers):
            v.reg = int(digit, 32)
        for kind, pool in self.pool.items():
            for key, r in zip([key for key in start if key[0] == kind], pool[::-1]):
                start[key].reg = end[key].reg if registers else r
        wanted = {end[key]: start[key].reg for key in start}
        allocate(code, start.values(), [*end.values(), m.more], wanted, self.pool)

        self.lanes = self.result = lanes
        self.before, self.after, self.spare = [], [], []
        if early:
            self.after = m.run([n for n in names if not m.early(n)], iterations)
            self.result = {key: m.has[self.later(key, iterations + 1)] for key in lanes}
            at_second = {key: between[self.later(key, 1)].reg for key in start}
            self.outside(Rounds(names, pair, per), early, end.values(), at_second)

    def later(self, key, iterations):
        kind, r, what, p = key
        return kind, r + iterations * (self.per if kind == 'g' else 1), what, p

    def outside(self, m, early, end, at_second):
        """Allocates the code from the end of the loop to the jump to second in the next block: after, the
        addition of input (which may move lanes 0 to 16 to other registers and has three spares of each kind),
        and before."""
        self.lanes = {key: self.result[key] if key[3] > 16 else v for key, v in m.has.items()}
        self.spare = [Value('v') for _ in range(3 * m.pair)] + [Value('g') for _ in range(3 if m.per else 0)]
        absorbing = [('', v, [], None) for v in self.spare]
        absorbing += [('', v, [self.result[key]], None) for key, v in self.lanes.items() if key[3] <= 16]
        absorbing += [('', None, self.spare, None)]
        m.has = dict(self.lanes)
        self.before = m.run(early, -1)
        wanted = {m.has[key]: r for key, r in at_second.items()}
        allocate(self.after + absorbing + self.before, end, wanted, wanted, self.pool)
