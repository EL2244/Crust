#!/usr/bin/env python3
"""Searches the order of a routine's instructions and the names of its registers by timing candidates on this core.

    python3 tools/search.py SYMBOL [--minutes M] [--seed S] [--out FILE]     anneals, from the order in gen/orders
    python3 tools/search.py SYMBOL --within INNER                            the same for a function that SYMBOL calls
    python3 tools/search.py SYMBOL --compare FILE ...                        times orders against the listed one
    python3 tools/search.py SYMBOL --follow PORT                             on another core, for --also HOST:PORT

A step moves an instruction past neighbours that it does not depend on, renaming a register where only the register name
conflicts. The candidate is laid out in memory (trial.c, bench.py) and timed alternately with the current order, so that
changes of the clock frequency cancel out. gen/core.py checks every order that it reads, so nothing here has to be trusted.
"""
import argparse
import array
import ctypes
import hmac
import math
import mmap
import os
import platform
import random
import re
import socket
import struct
import subprocess
import sys
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'gen'))
import core
import main
from bench import ROOM, WORK, Bench, c

X86 = platform.machine() == 'x86_64'
PLAIN, CONSTANT, LABEL, ALIGN, BRANCH, CALL = range(6)
BASE = {'g': 0, 'v': 0, 'k': 7}
MARK = 0x7eadbeef  # placeholder for the displacement to a constant


class Piece(ctypes.Structure):
    _fields_ = [('length', ctypes.c_uint8), ('kind', ctypes.c_uint8), ('at', ctypes.c_uint8),
                ('bytes', ctypes.c_uint8 * 21), ('target', ctypes.c_uint64)]


def assemble(lines, known={}):
    """Returns the machine code of each line as encoded by the assembler, or None where the assembler rejects the line."""
    missing = list(dict.fromkeys(l for l in lines if l not in known))
    if missing:
        size = '.byte 2f-1f' if X86 else '.long 2f-1f'
        text = ('' if X86 else '.arch armv8.4-a+sha3\n') + ''.join(f'{size}\n1: {l}\n2:\n' for l in missing)
        start = 1 if X86 else 2
        errors = subprocess.run(['as', '-W', '-o', WORK + '/a.o'], input=text.encode(), capture_output=True).stderr.decode()
        if errors:  # the form does not exist, e.g. for registers that the encoding cannot address
            at = [int(n) - start for n in re.findall(r':(\d+): Error', errors)]
            assert at and min(at) >= 0, errors
            known.update({missing[n // 3]: None for n in at})
            return assemble(lines)
        elf = open(WORK + '/a.o', 'rb').read()
        sections, = struct.unpack_from('<Q', elf, 0x28)
        at, = struct.unpack_from('<Q', elf, sections + 64 + 0x18)  # .text is the first section
        for l in missing:
            n, at = elf[at], at + (1 if X86 else 4)
            known[l], at = elf[at:at + n], at + n
    return [known[l] for l in lines]


def goal(ins):
    return ins.args[-1] if ins.args and isinstance(ins.args[-1], str) else None


def family(file, f):
    """Returns f and the functions that it calls, directly or indirectly."""
    called = {goal(i) for b in f.blocks for g in b.code for i in g.all()}
    return list(dict.fromkeys([f] + [h for g in file.functions if g.name in called for h in family(file, g)]))


class Trial:
    """A function and its callees as groups of encoded pieces, with the instruction order of each block and the register numbers."""

    def __init__(self, file, f, fenced):
        self.f, self.functions, self.constants, data = f, family(file, f), {}, b''
        for label, (values, _) in file.constants.items():
            self.constants[label] = ROOM // 2 + len(data)
            data += values + bytes(-len(values) % 64)
        self.bench, self.code = Bench(f.name, data, fenced), mmap.mmap(-1, ROOM)
        self.load()
        for room in range(4):  # code slots: the current layout, the candidate, the best, the initial one
            self.lay(room)

    def load(self):
        """Loads the instruction order and the register numbers that the generator would emit."""
        self.number, self.owner, self.labels, self.blocks, out = {}, {}, {}, [], []
        groups, self.start, self.order = [], [], []
        for f in self.functions:
            orders, number = f.arrange()
            self.number.update(number)
            written = {(r.kind, number[r]) for b in f.blocks for g in b.code + b.end for i in g.all() for r in i.writes}
            live = {(r.kind, r.number) for r in f.result}
            frame = f.machine.frame(set() if f.inner else written, live)
            enter, leave = ([l.strip() for l in part if '.cfi' not in l] for part in frame)
            # Register numbers that would have to be saved (callee-saved), or whose values a caller may rely on, are excluded.
            f.barred = {(k, n) for k in 'gvk' for n in range(32) if (k, n) not in written and
                        (f is not self.f or f.machine.frame(written | {(k, n)}, live)[0] != frame[0])}
            groups.append([(ALIGN, 6), (LABEL, f.name)] + (['endbr64'][f.local:] if X86 else ['hint #34'] + ['nop'] * 7 * f.local) + enter)
            for b, o in zip(f.blocks, orders):
                label = f'L{f.name}_{b.label}'
                groups.append(([(ALIGN, b.align)] if b.label and b.align else []) + ([(LABEL, label)] if b.label else []))
                self.start.append(len(groups))
                self.order.append([len(groups) + k for k in o])
                groups += [g.all() for g in b.code] + [[i for g in b.end for i in g.all()]]
                self.blocks.append((f, b))
                self.owner.update((i, f) for g in b.code + b.end for i in g.all())
            groups.append(leave)
            out += f.live([[i for g in b.code + b.end for i in g.all()] for b in f.blocks])
        self.labels = {name: n for n, name in enumerate(x[1] for g in groups for x in g if isinstance(x, tuple) and x[0] == LABEL)}
        self.groups, self.first = groups, array.array('H', [0])
        for g in groups:
            self.first.append(self.first[-1] + len(g))
        self.pieces = (Piece * self.first[-1])()
        self.forms = {}
        assemble([l for g in groups for i in g if not isinstance(i, tuple) for l in self.probes(i, self.number)[2]])
        self.reads, self.needs, self.writes = ([0] * len(groups) for _ in range(3))
        for g in range(len(groups)):
            self.encode(g)
        self.sequence = array.array('H', range(len(groups)))
        self.waits = {s + i: {s + j for j in w} for (_, b), s in zip(self.blocks, self.start) for i, w in enumerate(b.waits)}
        # Registers whose live ranges lie within one block can be renamed.
        self.users, self.live, self.local, self.place = {}, [], [], {}
        for n, ((_, b), s) in enumerate(zip(self.blocks, self.start)):
            at_end = set(out[n])
            for i in reversed(groups[s + len(b.code)]):
                at_end = (at_end - set(i.writes)) | set(i.reads)
            self.live.append([0] * len(b.code) + [self.mask(at_end)])
            self.place.update((g, p) for p, g in enumerate(self.order[n]))
            self.relive(n, 0, len(b.code) - 1)
            for g in range(s, s + len(b.code) + 1):
                for r in {r for i in groups[g] for r in i.reads + i.writes}:
                    self.users.setdefault(r, []).append(g)
        crossing = set().union(*out)
        for (_, b), s in zip(self.blocks, self.start):
            self.local.append([r for r, u in sorted(self.users.items(), key=lambda x: x[0].name) if not r.fixed and not r.row and
                               r not in crossing and s <= u[0] and u[-1] < s + len(b.code)])
        self.renamed, self.named = [], [set(l) for l in self.local]

    def line(self, ins, number=None):
        if isinstance(ins, str):
            return ins
        text = self.owner[ins].machine.text(ins, (number or self.number).__getitem__)
        if goal(ins) in self.labels:
            return text.replace(goal(ins), '.' if 'target' in ins.options or not X86 else '.+999')
        if ins.op == 'FASTP_ADR':
            r = text.split()[1]
            return f'adr {r} .; add {r} {r} #0'
        return re.sub(r'L[\w+-]+\(%rip\)', f'{MARK}(%rip)', text)

    def probes(self, ins, number):
        """Each bit of a register number affects its own bits of an encoding. So a few lines of text determine all encodings
        of an instruction: one with all such registers at a base number, and one for each single bit of each register flipped."""
        if isinstance(ins, str):
            return [], (ins,), [ins]
        regs = [r for r in dict.fromkeys(core.regs_in(ins.args + [ins.options.get('mask')])) if not r.fixed and not r.row]
        prefixes = ['']
        if X86:
            op, memory = ins.op, core.regs_in([a for a in ins.args if isinstance(a, core.Mem)])
            plain = op[-1] == 'q' and op[:3] != 'mov' and not any(isinstance(a, int) for a in ins.args) or re.match('andn|rorx', op)
            if op[0] == 'k' or op[:4] == 'vmov' and not ins.load and not ins.store and op[-1] not in '2468':
                regs = []  # the assembler picks the encoding form depending on the registers
            regs = [r for r in regs if r not in memory and (r.kind != 'g' or op[0] == 'v' or plain)]
            prefixes = ['{vex3} ', '{evex} '] if op[0] == 'v' and regs else ['']
        others = tuple(number[r] for r in core.regs_in(ins.args + [ins.options.get('mask')]) if r not in regs)
        if (ins, others) in self.forms:
            return regs, (ins, others), []
        base = Instead(number, {r: BASE[r.kind] for r in regs})
        return regs, (ins, others), [p + self.line(ins, n) for p in prefixes for n in
                                     [base] + [Instead(base, {r: BASE[r.kind] ^ 1 << b}) for r in regs for b in range(5)]]

    def bytes(self, ins, number):
        """The encoding that the assembler would choose, or None."""
        regs, key, lines = self.probes(ins, number)
        if key not in self.forms:
            found, size = assemble(lines), 1 + 5 * len(regs)
            self.forms[key] = [found[k:k + size] for k in range(0, len(found), size)]
        for base, *changed in self.forms[key]:
            needed = [changed[5 * k + b] for k, r in enumerate(regs) for b in range(5) if (number[r] ^ BASE[r.kind]) >> b & 1]
            if base and None not in needed:
                value = first = int.from_bytes(base, 'little')
                for c in needed:
                    value ^= first ^ int.from_bytes(c, 'little')
                data = value.to_bytes(len(base), 'little')
                if regs and X86 and data[0] == 0xc4 and data[1] & 0x7f == 0x61 and data[2] < 0x80:  # the short form of VEX
                    data = bytes([0xc5, data[1] & 0x80 | data[2]]) + data[3:]
                return data

    def mask(self, regs):
        m = 0
        for r in regs:
            m |= 1 << (self.number[r] + 32 * 'gvk'.index(r.kind))
        return m

    def encode(self, g):
        reads = needs = writes = 0
        for k, ins in enumerate(self.groups[g]):
            piece = self.pieces[self.first[g] + k]
            if isinstance(ins, tuple):
                piece.kind = ins[0]
                piece.at, piece.target = (ins[1], 0) if ins[0] == ALIGN else (0, self.labels[ins[1]])
                continue
            data = self.bytes(ins, self.number)
            if not isinstance(ins, str):
                constant = [a for a in ins.args if isinstance(a, core.Mem) and isinstance(a.base, str)]
                if constant:
                    piece.kind, piece.target = CONSTANT, self.constants[constant[0].base] + constant[0].offset
                    piece.at = max(0, data.find(struct.pack('<I', MARK)))
                    data = data if X86 else data[:3] + b'\x90' + data[4:]  # adr to adrp
                if goal(ins) in self.labels:
                    piece.kind, piece.target, piece.at = BRANCH if 'target' in ins.options else CALL, self.labels[goal(ins)], 1
                reads |= self.mask(ins.reads)
                needs |= self.mask(ins.reads) & ~writes
                writes |= self.mask(ins.writes)
            piece.length = len(data)
            ctypes.memmove(piece.bytes, data, len(data))
        self.reads[g], self.needs[g], self.writes[g] = reads, needs, writes

    def relive(self, n, low, high):
        """Recomputes live[p], the mask of registers holding a live value before position p, for p from high down to low."""
        order, live = self.order[n], self.live[n]
        for p in range(high, low - 1, -1):
            live[p] = live[p + 1] & ~self.writes[order[p]] | self.needs[order[p]]

    # Steps

    def rename(self, n, r, rng):
        """Assigns r another register number that is free from its first to its last use; returns whether it did."""
        order, live, places = self.order[n], self.live[n], [self.place[g] for g in self.users[r]]
        low, high, taken, f = min(places), max(places), 0, self.blocks[n][0]
        for p in range(low, high):
            taken |= live[p + 1] | self.writes[order[p]]
        first, last = self.groups[order[low]], self.groups[order[high]]
        if len(first) > 1 or first[0].options.get('apart'):
            taken |= self.reads[order[low]]
        if len(last) > 1 or last[0].options.get('apart') or r in last[0].writes:
            taken |= self.writes[order[high]] | live[high + 1]
        shift, pool = 32 * 'gvk'.index(r.kind), sorted(set(f.allowed(r)) - {None})
        free = [m for m in pool if not taken >> (m + shift) & 1 and m != self.number[r] and (r.kind, m) not in f.barred]
        if not free:
            return False
        users, m = [i for g in self.users[r] for i in self.groups[g]], rng.choice(free)
        if any(self.probes(i, Instead(self.number, {r: m}))[2] for i in users):
            assemble([l for other in free for i in users for l in self.probes(i, Instead(self.number, {r: other}))[2]])
        if None in (self.bytes(i, Instead(self.number, {r: m})) for i in users):
            return False
        self.renamed.append((r, self.number[r]))
        self.name(r, m)
        self.relive(n, low, high)
        return True

    def name(self, r, number):
        self.number[r] = number
        for g in self.users[r]:
            self.encode(g)

    def slide(self, n, rng):
        """Moves one group up or down by a few positions; returns whether it moved."""
        order, reads, writes = self.order[n], self.reads, self.writes
        p = start = rng.randrange(len(order))
        g, step = order[p], rng.choice((-1, 1))
        for _ in range(1 + int(rng.expovariate(1 / rng.choice((1, 4, 16))))):
            if not 0 <= p + step < len(order):
                break
            h = order[p + step]
            if h in self.waits[g] or g in self.waits[h]:
                break
            if writes[g] & (reads[h] | writes[h]) or reads[g] & writes[h]:
                clash = writes[g] & (reads[h] | writes[h]) | reads[g] & writes[h]
                regs = [r for x in (g, h) for i in self.groups[x] for r in i.writes + i.reads if self.mask([r]) & clash and r in self.named[n]]
                self.relive(n, min(p, start), max(p, start))
                if not regs or not self.rename(n, rng.choice(regs), rng) or writes[g] & (reads[h] | writes[h]) or reads[g] & writes[h]:
                    break
            order[p], order[p + step] = h, g
            self.place[h], self.place[g] = p, p + step
            p += step
        self.relive(n, min(p, start), max(p, start))
        return p != start

    def keep(self, n):
        self.renamed = []
        return n, self.order[n][:], self.live[n][:]

    def undo(self, kept):
        n, self.order[n], self.live[n] = kept
        self.place.update((g, p) for p, g in enumerate(self.order[n]))
        for r, number in reversed(self.renamed):
            self.name(r, number)

    def lay(self, room):
        for s, o in zip(self.start, self.order):
            self.sequence[s:s + len(o)] = array.array('H', o)
        size = c.build(ctypes.byref(ctypes.c_char.from_buffer(self.code)), self.pieces, ctypes.c_void_p(self.first.buffer_info()[0]),
                       ctypes.c_void_p(self.sequence.buffer_info()[0]), len(self.sequence))
        self.bench.code[room] = self.code[:size]

    def text(self, blocks):
        out = []
        for n in blocks:
            digest, regs = self.blocks[n][0].identity(self.blocks[n][1])
            moves = [str(g - self.start[n] - p) for p, g in enumerate(self.order[n])]
            out.append('\n'.join([digest, ''.join(core.DIGITS[self.number[r]] for r in regs) or '-'] +
                                 [' '.join(moves[k:k + 40]) for k in range(0, len(moves), 40)]))
        return '\n\n'.join(out) + '\n'


class Instead:
    def __init__(self, number, other):
        self.number, self.other = number, other

    def __getitem__(self, r):
        return self.other[r] if r in self.other else self.number[r]


class Walk(Trial):
    """The steps of the search. Each step is determined by its seed, so a copy on another machine can take the same steps."""

    def begin(self, name):
        at = {f'L{f.name}_{b.label}': n for n, (f, b) in enumerate(self.blocks)}
        back = [(at[goal(b.end[-1])], n) for n, (_, b) in enumerate(self.blocks) if b.end]
        self.free = [n for n, (f, b) in enumerate(self.blocks) if f.name == name and len(b.code) > 3]
        self.weight = [len(self.order[n]) * (6 if any(a <= n <= z for a, z in back) else 1) for n in self.free]  # blocks inside loops are chosen more often
        self.remember()

    def propose(self, seed):
        rng = random.Random(seed)
        n = rng.choices(self.free, self.weight)[0]
        self.kept = self.keep(n)
        moved = [self.slide(n, rng) if rng.random() < 0.95 or not self.local[n] else self.rename(n, rng.choice(self.local[n]), rng)
                 for _ in range(rng.choice((1, 1, 2, 4)))]
        self.lay(1)
        return any(moved) or self.renamed

    def accept(self, _=0):
        self.bench.code[0] = self.bench.code[1]

    def reject(self, _=0):
        self.undo(self.kept)

    def remember(self, _=0):
        self.best = [o[:] for o in self.order], [l[:] for l in self.live], dict(self.number)
        self.lay(2)

    def return_to_best(self, _=0):
        self.order, self.live = [o[:] for o in self.best[0]], [l[:] for l in self.best[1]]
        for o in self.order:
            self.place.update((g, p) for p, g in enumerate(o))
        for r, number in self.best[2].items():
            if self.number[r] != number:
                self.name(r, number)
        self.lay(0)

    def candidate(self, rounds):
        return self.bench.compare(0, 1, min(rounds, 32))

    def current(self, times):
        return self.bench.fairly(2, 0, min(times, 99))

    def gain(self, times):
        return self.bench.fairly(3, 2, min(times, 99))

    def state(self, _=0):
        return zlib.crc32(self.text(self.free).encode())


STEPS = ['propose', 'accept', 'reject', 'remember', 'return_to_best', 'candidate', 'current', 'gain', 'state']


class Together:
    """The local walk and its copies on other cores, which are sent the steps as indices into STEPS. Ratios are averaged geometrically."""

    def __init__(self, walk, addresses):
        self.walk, self.later, self.peers = walk, b'', [connect(a) for a in addresses]
        for s in self.peers:
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            s.sendall(os.environ['TOKEN'].encode())
        self.ask('state')
        assert len(set(self.each)) == 1, 'the copies begin elsewhere'

    def tell(self, step, n=0):
        self.later += struct.pack('<BI', STEPS.index(step), n)

    def do(self, step):
        self.tell(step)
        getattr(self.walk, step)()

    def ask(self, step, n=0):
        self.tell(step, n)
        for s in self.peers:
            s.sendall(struct.pack('<H', len(self.later)) + self.later)
        self.later = b''
        self.each = [getattr(self.walk, step)(n)] + [struct.unpack('<d', s.recv(8, socket.MSG_WAITALL))[0] for s in self.peers]
        return math.prod(self.each) ** (1 / len(self.each))


def connect(address):
    for _ in range(300):
        try:
            return socket.create_connection(address.split(':'), 120)
        except OSError:
            time.sleep(1)
    sys.exit(f'no connection to {address}')


def follow(walk, port, minutes):
    """Performs the steps sent by the one peer that presents the token, and replies with the result of the last step of each batch."""
    server, token = socket.create_server(('', port)), os.environ['TOKEN'].encode()
    assert token, 'TOKEN is empty'
    server.settimeout(60 * minutes)
    s, _ = server.accept()
    server.close()
    s.settimeout(120)
    s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    if not hmac.compare_digest(s.recv(len(token), socket.MSG_WAITALL), token):
        return
    while size := s.recv(2, socket.MSG_WAITALL):
        steps = struct.iter_unpack('<BI', s.recv(int.from_bytes(size, 'little'), socket.MSG_WAITALL))
        s.sendall(struct.pack('<d', [getattr(walk, STEPS[step])(n) for step, n in steps][-1]))


def anneal(t, name, addresses, minutes, rng, out, hot, cold):
    everywhere, begin, steps, taken = Together(t, addresses), time.time(), 0, 0
    while (part := (time.time() - begin) / (60 * minutes)) < 1:
        heat, seed = hot * (cold / hot) ** part, rng.getrandbits(32)
        limit = 1 - heat * math.log(1 - rng.random())
        if t.propose(seed) and t.candidate(2) < limit + 0.004:  # close to the limit here: time it more precisely, on all cores
            everywhere.tell('propose', seed)
            good = everywhere.ask('candidate', 8) < limit
            everywhere.do('accept' if good else 'reject')
            taken += good
        else:
            t.reject()
        steps += 1
        if steps % 300 == 0:
            ratio = everywhere.ask('current', 5)
            if ratio < 0.9995 and everywhere.ask('current', 9) < 0.9998:
                everywhere.do('remember')
                open(out, 'w').write(t.text(t.free))
            elif ratio > 1 + 6 * heat + 0.001:
                everywhere.do('return_to_best')
    everywhere.ask('state')
    assert len(set(everywhere.each)) == 1, 'the copies went astray'
    code = [i for g in t.groups for i in g if not isinstance(i, tuple)]
    assert assemble([t.line(i) for i in code]) == [t.bytes(i, t.number) for i in code], 'the assembler encodes otherwise'
    gain = everywhere.ask('gain', 41)
    print(f'{name}: {steps} steps, {taken} taken, {gain:.4f} of {t.bench.ticks():.1f} ticks', *(f'{r:.4f}' for r in everywhere.each))


def run():
    p = argparse.ArgumentParser()
    p.add_argument('symbol')
    p.add_argument('--minutes', type=float, default=2)
    p.add_argument('--seed', type=int, default=1)
    p.add_argument('--hot', type=float, default=0.002)
    p.add_argument('--cold', type=float, default=0.0002)
    p.add_argument('--fence', type=int, default=0, help='1: no call overlaps the next')
    p.add_argument('--start', help='a file of orders to begin with')
    p.add_argument('--also', nargs='*', default=[], help='HOST:PORT of copies on other cores that the order has to suit')
    p.add_argument('--follow', type=int, help='be such a copy, at this port; TOKEN in the environment is the same for both')
    p.add_argument('--within', help='a function that SYMBOL calls, whose order is searched in place of its own')
    p.add_argument('--afresh', action='store_true', help='begin with the listed order; the gain is over the order in gen/orders')
    p.add_argument('--out')
    p.add_argument('--compare', nargs='*')
    a = p.parse_args()
    modules = [m for m in main.MODULES if m[:3] in a.symbol and m.endswith('x86' if X86 else 'a64')]
    file, f = next(((file, f) for _, file in main.files(modules) for f in file.functions if f.name == a.symbol), (None, None))
    if not f or f.local or 'edge' in f.name:
        p.error('SYMBOL names a routine of this architecture; a static function is searched by --within, from a routine that calls it')
    name = a.within or f.name
    own, found = os.path.join(core.HERE, 'orders', name + '.txt'), core.searched()
    mine = core.read_orders(own) if os.path.exists(own) else {}
    others = {d: o for d, o in found.items() if d not in mine}
    if a.compare is not None:
        found.clear()
        t = Trial(file, f, a.fence)
        for path in a.compare or [own]:
            found.clear()
            found.update(others, **core.read_orders(path))
            t.load()
            t.lay(1)
            print(f.name, path, '%.4f' % t.bench.fairly(0, 1, 41), '%.1f' % t.bench.ticks())
        return
    if a.start:
        found.update(core.read_orders(a.start))
    t = Walk(file, f, a.fence)
    if a.afresh:
        for digest in mine:
            del found[digest]
        t.load()
        t.lay(0)
    t.begin(name)
    if not t.free:
        sys.exit(f'{name} has no block of more than three instructions; --within names a function that it calls')
    if a.follow:
        follow(t, a.follow, a.minutes)
    else:
        anneal(t, name, a.also, a.minutes, random.Random(a.seed), a.out or own, a.hot, a.cold)


if __name__ == '__main__':
    run()
