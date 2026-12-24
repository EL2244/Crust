"""Scheduling for kem_a64.py. Since the cores look only a short way ahead, a loop iteration stalls on results
that it computed itself.

staged   software pipelining: writes the early part of each iteration between the instructions of the late
         part of the previous iteration. Correctness of the output rests on it, on copied and on woven.
paced    list scheduling within a budget of registers. It chooses among the orders that waits of core.py
         allows and affects speed alone.
"""
import re
from core import PLAIN, Ins, Mem, renamed

# Instructions issued per cycle on Neoverse V1
UNITS = {'load': 3, 'general': 4, 'product': 2, 'shift': 2, 'vector': 4, 'all': 6}
AHEAD = 60  # how many positions an instruction may move earlier


def vectors(regs):
    return {r.whole for r in regs if r.kind == 'v'}


def touched(code):
    """The registers that the code reads or writes, with the others of their rows."""
    return {q for i in code for r in i.reads + i.writes for q in r.row or [r]}


def cost(i):
    """Latency and execution unit. Loads are placed just before their use, since the cores issue them
    early."""
    if i.load:
        return 1, 'load'
    if not vectors(i.reads + i.writes):
        return 1, 'general'
    if re.match('[su]?m[ul]|sqr?dm', i.op):
        return 4, 'product'
    if re.match('[su]?q?r?sh[lr]|s[lr]i|[su]xt|[su]sra', i.op):
        return 4 if 'sra' in i.op else 2, 'shift'
    return 1 if i.store else 2, 'vector'


def values(code):
    """For each instruction the vector values that it reads and writes, as pairs of a register and the
    position at which the value began (None: before the block); and these positions at the end. A register
    that is written without being read begins a new value."""
    reads, writes, began = [], [], {}
    for n, group in enumerate(code):
        read = vectors(r for i in group.all() for r in i.reads)
        written = vectors(r for i in group.all() for r in i.writes)
        reads.append({(r, began.get(r)) for r in read})
        began.update({r: n for r in written - read})
        writes.append({(r, began.get(r)) for r in written})
    return reads, writes, began


def paced(f, block, room):
    """A list schedule that keeps at most room vector registers live, unless no other instruction can
    issue."""
    if PLAIN:
        return list(range(len(block.code)))
    code, waits = block.code, f.waits(block.code, whole=True)
    latencies, units = [cost(i)[0] for i in code], [cost(i)[1] for i in code]
    reads, writes, began = values(code)
    everything = [[i for g in b.code + b.end for i in g.all()] for b in f.blocks]
    live_out = {(r, began.get(r)) for r in vectors(f.live(everything)[f.blocks.index(block)])}
    uses = {r: sum(r in rs for rs in reads) for r in set().union(*reads)}  # reads still to come
    live = {r for r in live_out | uses.keys() if r[1] is None}

    def latency(j, i):
        """From instruction j to instruction i, which waits for it."""
        if not waits[i][j]:
            return 0
        accumulates = units[j] == units[i] == 'product' and writes[i] == writes[j]
        return 2 if accumulates else latencies[j]
    # path: cycles from here to the end
    path, later, ready = [0] * len(code), [[] for _ in code], [0] * len(code)
    for i in reversed(range(len(code))):
        for j in waits[i]:
            path[j] = max(path[j], path[i] + latency(j, i))
            later[j].append(i)
    waiting, done, cycle, idle = list(range(len(code))), {}, 0, 0

    def has_unit(i):
        return free[units[i]] and (free['vector'] or units[i] in ('load', 'general'))

    def fits(i):
        """The further an instruction moves ahead, the more registers it must leave free."""
        ending = sum(uses[r] == 1 and r not in live_out | writes[i] for r in reads[i])
        growth = len(writes[i] - live) - ending
        if growth <= 0 or i == waiting[0] and idle > 6:
            return True
        return len(live) + growth <= room - (i - waiting[0]) * 6 // AHEAD

    def wanted(i):
        """A load waits until an instruction that uses it lacks nothing but loads."""
        if not code[i].load or i == waiting[0]:
            return True
        return any(all(k in done or code[k].load for k in waits[j]) for j in later[i] if waits[j][i])
    while waiting:
        free = dict(UNITS)
        idle += 1
        while free['all']:
            can = [i for i in waiting[:AHEAD] if i < waiting[0] + AHEAD and ready[i] <= cycle and
                   waits[i].keys() <= done.keys() and has_unit(i) and fits(i) and wanted(i)]
            if not can:
                break
            i = min(can, key=lambda i: i - 4 * path[i])
            free['all'] -= 1
            free[units[i]] -= 1
            if units[i] in ('product', 'shift'):
                free['vector'] -= 1
            waiting.remove(i)
            done[i], idle = cycle, 0
            for r in reads[i]:
                uses[r] -= 1
            live = {r for r in live | writes[i] if uses.get(r) or r in live_out}
            for j in later[i]:
                ready[j] = max(ready[j], cycle + latency(i, j))
        cycle += 1
    return list(done)


def pace(f):
    """Makes the function order its blocks with paced. Function.arrange retries with a smaller reach when the
    registers do not suffice, which here means a smaller budget."""
    room = {64: 32, 48: 31, 24: 30, 12: 29, 6: 28}

    def listed(block, reach):
        if reach == 0 or block.ordered:
            return list(range(len(block.code)))
        return paced(f, block, room[reach])
    f.reach, f.listed = 64, listed


def copied(f, code, steps, shared):
    """A copy of the code with the offsets of addresses advanced by steps. The vector registers that it
    writes, except those in shared, get fresh names."""
    names, out = {}, []
    for r in dict.fromkeys(r for i in code for r in i.writes):
        if r.kind != 'v' or r in shared or r in names:
            continue
        if r.row:
            names.update(zip(r.row, f.row(len(r.row), r.among)))
        else:
            names[r] = f.fresh('v', r.among)
    for i in code:
        assert not i.then  # groups that pass flags are not copied
        args = [a + steps.get(a.base, 0) if isinstance(a, Mem) else a for a in i.args]
        copy = Ins(i.op, renamed(args, names), **i.options)
        f.machine.effects(copy)
        copy.reads, copy.origin = renamed(i.reads, names), i.origin
        out.append(copy)
    return out


def pressure(code, live, always):
    """The number of live vector registers at each instruction and after the last, where live are live at the
    end. Those in always are not counted."""
    count = [len(live)]
    for i in reversed(code):
        peak = len(live | vectors(i.writes))
        live = live - set(i.writes) | vectors(i.reads) - always
        count.append(max(len(live), peak))
    return count[::-1]


def woven(f, late, early, shared, always):
    """Interleaves the two parts in proportion to their lengths, as far as registers allow. An early
    instruction comes after all late ones on which it depends when the early part follows the late part."""
    room, waits = 30 - len(vectors(always)), f.waits(late + early)
    late_needs = pressure(late, set(), always)
    early_needs = pressure(early, vectors(r for i in early for r in i.writes) & shared, always)
    for i in reversed(range(len(late))):  # from here to the end
        late_needs[i] = max(late_needs[i], late_needs[i + 1])
    out, i, j = [], 0, 0
    while j < len(early):
        due = j * len(late) <= i * len(early) and late_needs[i] + early_needs[j + 1] <= room
        allowed = all(w < i or w >= len(late) for w in waits[len(late) + j])
        if i == len(late) or due and allowed:
            out.append(early[j])
            j += 1
        else:
            out.append(late[i])
            i += 1
    return out + late[i:]


def staged(f, before, count, steps, early):
    """The current block holds one iteration of a loop, and before the code that precedes the loop. Each
    iteration advances registers by steps. The early part consists of the first early instructions, without
    those that compute with an advancing register and those that wait for a late one. Writes

        before; early part of iteration 0
        count - 1 times: late part of iteration n, woven with the early part of iteration n + 1; steps
        late part of the last iteration

    or, with no early part, a loop of count iterations. Returns the block of the loop."""
    code, late = f.blocks[-1].code, set()
    for n, (i, waits) in enumerate(zip(code, f.waits(code))):
        computes_address = steps.keys() & set(i.reads) and not i.load and not i.store
        if n >= early or late & waits.keys() or computes_address:
            late.add(n)
    first = [i for n, i in enumerate(code) if n not in late]
    second = [i for n, i in enumerate(code) if n in late]
    shared = touched(first) & touched(second) | touched(before)  # these pass values between the parts
    constants = touched(code) - {r for i in code for r in i.writes}
    f.blocks[-1].code = before + copied(f, first, {}, shared)
    left = f.mov(f.g(), count - 1 if first else count)
    f.label('loop', 4)
    loop = f.blocks[-1]
    loop.code = woven(f, second, copied(f, first, steps, shared), shared, constants)
    for r, step in steps.items():
        f.add(r, r, step)
    f.subs(left, left, 1)
    f.branch('b.ne', 'loop')
    if first:
        f.blocks[-1].code = copied(f, second, {}, shared)
    return loop
