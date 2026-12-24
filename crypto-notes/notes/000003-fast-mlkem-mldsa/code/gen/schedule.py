"""Two schedulers for the blocks that have no searched order. Because each returns the indices of a block's
groups in an order that respects f.waits, they affect only speed. machine.cost gives a latency and the units
that can execute an instruction; machine.issue is the number of instructions per cycle."""


def longest_paths(waits, cost):
    """For each group, the cycles from its start to the start of the last group that depends on it."""
    path = [0] * len(waits)
    for i in reversed(range(len(waits))):
        for j, uses in waits[i].items():
            path[j] = max(path[j], path[i] + (cost[j][0] if uses else 0))
    return path


def listed(f, block, reach):
    """List scheduling: cycle by cycle, the ready group with the longest path. No group overtakes the first
    one still waiting by more than reach positions."""
    code = block.code
    if reach == 0 or len(code) < 3 or block.ordered:
        return list(range(len(code)))
    waits = f.waits(code, whole=True)
    cost = [f.machine.cost(i) for i in code]
    path = longest_paths(waits, cost)
    missing = [len(w) for w in waits]  # how many of its dependencies are still waiting
    ready = [0] * len(code)            # the cycle in which its operands arrive
    later = [[] for _ in code]
    for i, wait in enumerate(waits):
        for j in wait:
            later[j].append(i)
    waiting, order, cycle = list(range(len(code))), [], 0
    while waiting:
        busy = set()
        for _ in range(f.machine.issue):
            can = [i for i in waiting[:reach] if i < waiting[0] + reach and not missing[i]
                   and ready[i] <= cycle and not busy.issuperset(cost[i][1])]
            if not can:
                break
            i = max(can, key=lambda i: (path[i], -i))
            busy.add(next(unit for unit in cost[i][1] if unit not in busy))
            waiting.remove(i)
            order.append(i)
            for j in later[i]:
                missing[j] -= 1
                ready[j] = max(ready[j], cycle + (cost[i][0] if waits[j][i] else 0))
        cycle += 1
    return order


class Pressure:
    """The number of live vector registers after each waiting group if the rest kept its order. held[-1] is
    the number at the present point of the schedule."""

    def __init__(self, code, live_out):
        def vectors(regs):
            return {r.whole for r in regs if r.kind == 'v'}
        n = len(code)
        self.reads = [vectors(r for i in g.all() for r in i.reads) for g in code]
        self.writes = [vectors(r for i in g.all() for r in i.writes) for g in code]
        self.uses = {r: [n] for r in vectors(live_out)}  # the waiting groups that touch r; n: live at the end
        for i in reversed(range(n)):
            for r in self.touched(i):
                self.uses.setdefault(r, []).insert(0, i)
        self.start = {r: at[0] if at[0] < n and r not in self.reads[at[0]] else -1  # -1: live already
                      for r, at in self.uses.items()}
        self.held = [0] * (n + 1)
        for r in self.uses:
            for p in self.span(r):
                self.held[p] += 1

    def touched(self, i):
        return self.reads[i] | self.writes[i]

    def span(self, r):
        return range(self.start[r], max(self.uses[r][-1], self.start[r] + 1))

    def change(self, group, near):
        """How scheduling these groups now would change held, at the positions near."""
        change = {}
        for r in set().union(*map(self.touched, group)):
            rest = [p for p in self.uses[r] if p not in group]
            old, now = self.span(r), range(-1, rest[-1] if rest else -1)
            for p in near:
                d = (p in now) - (p in old)
                if d and p not in group:
                    change[p] = change.get(p, 0) + d
        return change

    def take(self, group, change):
        for p, d in change.items():
            self.held[p] += d
        for j in group:
            for r in self.touched(j):
                self.uses[r].remove(j)
                self.start[r] = -1


def packed(f, block, live_out):
    """As listed, but oldest first, with f.eager weighing the path against age. A group moves up only if the
    live vector registers stay within the pool less f.spare. A plain load, which does nothing but fill a
    vector register on a unit in machine.loads, goes directly before its first use."""
    if f.reach == 0 or block.ordered:
        return list(range(len(block.code)))
    code, waits = block.code, f.waits(block.code, whole=True)
    cost = [f.machine.cost(i) for i in code]
    path = longest_paths(waits, cost)
    room = len(f.machine.pool['v']) - f.spare
    pressure = Pressure(code, live_out)
    plain = [g.load and not g.then and not g.store and pressure.writes[i] and not pressure.reads[i]
             and cost[i][1][0] in f.machine.loads for i, g in enumerate(code)]
    waiting, order, done, cycle = list(range(len(code))), [], {}, 0

    def arrived(i):
        """Whether each dependency has its result, or is a plain load that can go now."""
        return all(done[j] + (cost[j][0] if uses else 0) <= cycle if j in done
                   else plain[j] and all(k in done for k in waits[j]) for j, uses in waits[i].items())
    while waiting:
        busy = set()
        for _ in range(f.machine.issue):
            can = [i for i in waiting[:f.reach] if (not plain[i] or i == waiting[0])
                   and not busy.issuperset(cost[i][1]) and arrived(i)]
            for i in sorted(can, key=lambda i: i - f.eager * path[i]):
                group = [j for j in waits[i] if j not in done] + [i]
                change = pressure.change(group, [-1] + waiting[:f.reach + 8])
                fits = (all(pressure.held[p] + d <= room for p, d in change.items() if d > 0)
                        and pressure.held[-1] + len(group) - 1 <= room)
                if i == waiting[0] or fits:
                    break
            else:
                break
            pressure.take(group, change)
            for j in group:
                waiting.remove(j)
                order.append(j)
                done[j] = cycle - (cost[j][0] if plain[j] else 0)
            busy.add(next(unit for unit in cost[i][1] if unit not in busy))
        cycle += 1
    return order
