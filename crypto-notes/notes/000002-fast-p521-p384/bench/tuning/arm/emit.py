"""Straight AArch64 code on named values: dependences, two ways to order the instructions, register allocation, text.
A function made here runs its body once or in a loop, on a state in memory at x0; constants lie at x1."""
import bisect, collections, re

ADDS = re.compile(r"(sqd|[su])ml[as]l2?$|[su]sra$")     # these add to their first operand
FORMS = dict(w="w{}", d2="v{}.2d", s4="v{}.4s", s2="v{}.2s", b16="v{}.16b", q="q{}")
SIZE = dict(x=8, v=16)


class V:
    """A value in a general (x) or vector (v) register.  home: (base, offset, how), where it can be loaded; after: the store that puts it there."""
    def __init__(self, cls, home=None, after=None, const=None): self.cls, self.home, self.after, self.const = cls, home, after, const
    def __getattr__(self, form): return self, FORMS[form]
    def lane(self, k): return self, "v{}.s[%d]" % k


class Ins:
    """out: the value written; tied: the value that out starts from; place: (offset, size) of a store; carry: the instruction whose flags are read."""
    def __init__(self, op, ops, tied=None, place=None, carry=None, sets=False):
        self.op, self.tied, self.place, self.carry, self.sets, self.task = op, tied, place, carry, sets, None
        self.ops = [(o, "x{}" if o.cls == "x" else "v{}.2d") if isinstance(o, V) else o for o in ops]
        values = [o[0] for o in self.ops if isinstance(o, tuple)]
        self.out = values[0] if not place and isinstance(self.ops[0], tuple) else None
        self.reads = values[bool(self.out):] + [tied] * bool(tied) + [self.out] * bool(ADDS.match(op) and not tied)
        self.adds = self.out if not tied and (ADDS.match(op) or re.match(r"([su](add|sub)w2?|add|sub)$", op) and values[1:2] == [self.out]) else None


class Code:
    def __init__(self, pool=None): self.ins, self.pool, self.task = [], pool, None

    def __call__(self, op, *ops, **k):
        i = Ins(op, ops, **k)
        i.task = self.task
        self.ins.append(i)
        return i

    def op(self, op, *ops, cls="x", form=None, **k):
        d = V(cls)
        self(op, getattr(d, form) if form else d, *ops, **k)
        return d

    def at(self, offset, cls, how=None, size=None):
        """The value at this place of the state; how: the instruction and register of a short load."""
        last = [i for i in self.ins if i.place and meets(i.place, (offset, size or SIZE[cls]))]
        return V(cls, ("x0", offset, how), last[-1] if last else None)

    def store(self, values, offset):
        n = 2 if values[0].cls == "x" else 1
        for k in range(0, len(values), n):
            v = values[k:k + n]
            self("stp" if len(v) == 2 else "str", *[x if x.cls == "x" else x.q for x in v], f"[x0, #{offset + SIZE[v[0].cls] * k}]", place=(offset + SIZE[v[0].cls] * k, SIZE[v[0].cls] * len(v)))

    def trim(self):
        """Drops what nothing reads, flags included."""
        live, flags, out = set(), set(), []
        for i in reversed(self.ins):
            if i.sets and i not in flags:
                i.sets, i.op = False, i.op[:3]
            if i.place or i.sets or i.out in live:
                live.update(i.reads); flags.add(i.carry); out.append(i)
        self.ins = out[::-1]


meets = lambda a, b: a[0] < b[0] + b[1] and b[0] < a[0] + a[1]
extent = lambda v: (v.home[1], 4 if v.home[2] and v.home[2][0] == "ldrsw" else 8 if v.home[2] else SIZE[v.cls])


def needs(ins):
    """For each instruction {earlier one: whether its result is read}.  Additions to one value with no other use between them form a group, free in
    order, except that those which saturate stay before later additions other than signed multiply-adds."""
    at, before, writers, readers, group, members = {i: k for k, i in enumerate(ins)}, [], {}, collections.defaultdict(list), {}, {}
    for k, i in enumerate(ins):
        d = {}
        for v in dict.fromkeys(i.reads + [i.out] * bool(i.out)):
            if v is i.adds and i.reads.count(v) == 1 and v in group:
                d.update(group[v])
                d.update((m, True) for m in members[v] if ins[m].op[:3] == "sqd" and not re.match("sqd|sml", i.op))
                continue
            group.pop(v, None)
            mine = {j: v in i.reads for j in writers.get(v, [])} | ({j: False for j in readers[v]} if v is i.out else {})
            if v.after in at:
                mine[at[v.after]] = True
            if v is i.adds and i.reads.count(v) == 1:
                group[v], members[v], writers[v] = mine, [], []
            for j, r in mine.items():
                d[j] = d.get(j, False) or r
        if i.tied:                                       # after the others that read what it overwrites
            d.update((j, False) for j in readers[i.tied] if j not in d)
        if i.carry:
            d[at[i.carry]] = True
        if i.place:                                      # after earlier stores to the place and the readers of what lay there
            d.update((j, False) for j, e in enumerate(ins[:k]) if j not in d and (e.place and meets(e.place, i.place) or
                     any(v.home and v.home[0] == "x0" and meets(extent(v), i.place) for v in e.reads)))
        for v in i.reads:
            readers[v].append(k)
        if i.out in group:
            members[i.out].append(k); writers[i.out].append(k)
        elif i.out:
            writers[i.out], readers[i.out] = [k], []
        i.group = id(members[i.out]) if i.out in group else None
        d.pop(k, None)
        before.append(d)
    return before


def weave(ins, plan, lead, ahead):
    """By rule, for code with flags.  A carry chain stays whole.  plan lists phases, each a list of tasks whose chains alternate in proportion.  Other
    instructions stand lead links before the link that needs them, word products up to ahead links earlier, spread evenly; stores follow their values."""
    need, chain, chains = needs(ins), {}, []
    at = {i: k for k, i in enumerate(ins)}
    for k, i in enumerate(ins):
        if i.carry or i.sets:
            chain[k] = chain[at[i.carry]] if i.carry else len(chains)
            chains[chain[k]].append(k) if i.carry else chains.append([k])
    above = []
    for k in range(len(ins)):
        above.append(frozenset().union(*({chain[j]} if j in chain else above[j] for j in need[k])))
    links, placed = [], set()
    for phase in plan:
        todo = []
        for task in phase:
            mine = [c for c, ks in enumerate(chains) if ins[ks[0]].task == task]
            total, n = sum(len(chains[c]) for c in mine), 0
            for c in mine:
                todo.append(((n + len(chains[c]) / 2) / total, c)); n += len(chains[c])
        todo = [c for _, c in sorted(todo)]
        while todo:
            c = next(c for c in todo if set().union(*(above[k] for k in chains[c])) - {c} <= placed)
            todo.remove(c); placed.add(c); links += chains[c]
    assert len(placed) == len(chains)
    due = {k: p for p, k in enumerate(links)}
    users = collections.defaultdict(list)
    for k in reversed(range(len(ins))):
        due.setdefault(k, min((due[u] - (u not in chain) for u in users[k]), default=len(links)))
        for j in need[k]:
            users[j].append(k)
    heavy = lambda k: ins[k].op in ("mul", "umulh", "smulh")
    rest, out, done, credit = sorted((k for k in due if k not in chain), key=lambda k: (due[k], k)), [], set(), 0
    rate = sum(map(heavy, rest)) / len(links)

    def emit(k):
        for j in sorted(set(need[k]) - done):
            emit(j)
        done.add(k); out.append(ins[k])
    for p, link in enumerate(links + [None]):
        credit = min(credit + rate, 4)
        for k in rest:
            if set(need[k]) <= done and (ins[k].place or due[k] <= p + lead or link is None or heavy(k) and credit >= 1 and due[k] <= p + ahead):
                credit -= heavy(k)
                emit(k)
        if link is not None:
            emit(link)
        rest = [k for k in rest if k not in done]
    assert len(out) == len(ins)
    return out


# kind: latency, latency through the sum, pipes, cycles that it holds one; after ../../uarch/results/prices-neoverse-*.csv
MODELS = {"n1": (4, dict(alu=(1, 1, "S0 S1 M0", 1), madd=(2, 1, "M0", 1), mul=(2, 1, "M0", 1), slow=(2, 2, "M0", 1), store=(1, 1, "L0 L1", 1), vstore=(1, 1, "V1 V0", 1),
                         valu=(2, 2, "V1 V0", 1), vmul=(4, 1, "V0", 1), vshift=(2, 2, "V1", 1), vsra=(4, 1, "V1", 1))),
          "v2": (6, dict(alu=(1, 1, "S0 S1 S2 S3 M0 M1", 1), madd=(2, 1, "M0", 1), mul=(2, 2, "M0 M1", 1), slow=(2, 2, "M0 M1", 1), store=(1, 1, "L0 L1", 1), vstore=(1, 1, "V1 V3 V0 V2", 1),
                         valu=(2, 2, "V1 V3 V0 V2", 1), vmul=(4, 1, "V0 V2", 1), vshift=(2, 2, "V1 V3", 1), vsra=(4, 1, "V1 V3", 1)))}


def kind(i):
    vector = i.ops[0][0].cls == "v"
    if i.place: return "v" * vector + "store"
    if vector: return "vmul" if re.match("(sqd|[su])m", i.op) else "vsra" if "sra" in i.op else "vshift" if re.match("[su]?sh|sli", i.op) else "valu"
    shift = re.match(r"(lsl|asr) #(\d+)", str(i.ops[-1]))
    return "mul" if i.op == "smull" else "madd" if i.op[:2] == "sm" else "slow" if shift and (shift[1] == "asr" or int(shift[2]) > 4) else "alu"


def arrange(ins, core, hand, slack, reach, rounds=6, keep=3):
    """List scheduling on a model of a core, backwards and forwards in turn, for code without flags: the order after each round.  hand: cycles between multiply-adds to one sum;
    slack: how early an instruction may go (reach for a vector multiplication); scalar multiplications stay within keep places of their written order."""
    (width, kinds), before, n = MODELS[core], needs(ins), len(ins)
    kd = [kind(i) for i in ins]
    scalar = [k for k in range(n) if kd[k] in ("mul", "madd", "slow")]
    for j, k in zip(scalar, scalar[keep:]):
        before[k].setdefault(j, False)
    through = lambda j, k: (hand if kd[j] == "vmul" else kinds[kd[j]][1]) if kd[j] == kd[k] or kd[j] == "mul" else kinds[kd[j]][0]
    summed = lambda j, k: ins[k].adds is ins[j].out or kd[k] == "madd" and ins[k].ops[3][0] is ins[j].out and kd[j] in ("mul", "madd")
    pre = [[(j, 0 if not r else 8 if ins[j].place else through(j, k) if summed(j, k) else kinds[kd[j]][0]) for j, r in d.items()] for k, d in enumerate(before)]
    post = [[] for _ in ins]
    for k, d in enumerate(pre):
        for j, l in d:
            post[j].append((k, l))

    def run(key, back=False, gate=None):
        a, b = (post, pre) if back else (pre, post)
        wait, start, at, order, busy, last, cycle = [len(d) for d in a], [0] * n, [None] * n, [], {}, {}, 0
        ready = [k for k in range(n) if not wait[k]]
        while len(order) < n:
            slots, idle = width, all(start[k] <= cycle for k in ready)
            for k in sorted(ready, key=key):
                g = ins[k].group
                if not slots or start[k] > cycle or gate and not idle and not gate(k, cycle, at) or g in last and cycle < last[g][0] + through(*(k, last[g][1])[::1 if back else -1]):
                    continue
                pipe = next((p for p in kinds[kd[k]][2].split() if busy.get(p, 0) <= cycle), None)
                if pipe:
                    busy[pipe], slots, idle, at[k] = cycle + kinds[kd[k]][3], slots - 1, False, cycle
                    if g: last[g] = cycle, k
                    ready.remove(k); order.append(k)
                    for j, l in b[k]:
                        start[j] = max(start[j], cycle + l); wait[j] -= 1
                        if not wait[j]: ready.append(j)
            cycle += 1
        return at, order
    at, orders = list(range(n)), []
    for _ in range(rounds):
        back, _ = run(lambda k: -at[k], True)
        due = [max(back) - t for t in back]
        lines = [sorted((k for k in range(n) if kd[k] in names), key=lambda k: -due[k]) for names in (("vmul",), ("mul", "madd", "slow"))]

        def gate(k, cycle, at):                          # time is told by the first multiplication that is left
            line = lines[kd[k][0] != "v"]
            while line and at[line[-1]] is not None:
                line.pop()
            return due[k] - (reach if kd[k] == "vmul" else slack) <= (min(cycle, due[line[-1]]) if line else cycle) or kd[k] == "vstore"
        at, order = run(lambda k: (due[k], k), gate=gate)
        orders.append([ins[k] for k in order])
    return orders


def allocate(ins, window=40):
    """Lines of text and the bytes of stack.  The value whose next use is furthest leaves its register; one that lies in memory counts twice as far."""
    pool = dict(x=[*range(2, 18), *range(19, 29), 30], v=list(range(32)))
    uses, born = collections.defaultdict(list), collections.defaultdict(list)
    for p, i in enumerate(ins):
        for v in i.reads:
            uses[v].append(p)
    for v in uses:
        born[v.after].append(v) if v.home else None
    home, reg, holder, out, slots, frame = {v: v.home for v in born[None]}, {}, {}, [], dict(x=[], v=[]), [0]
    nxt = lambda v, p: uses[v][k] if (k := bisect.bisect_left(uses[v], p)) < len(uses[v]) else None
    whole = lambda v: ("x" if v.cls == "x" else "q") + str(reg[v])

    def forget(v):
        if (h := home.pop(v, None)) and h[0] == "sp":
            slots[v.cls].append(h[1])

    def take(v, p, avoid):
        free = [r for r in pool[v.cls] if (v.cls, r) not in holder]
        if not free:
            u = max((u for u in reg if u.cls == v.cls and u not in avoid), key=lambda u: (nxt(u, p) - p) * (1 + (u in home or u.const is not None)))
            if u not in home and u.const is None:
                if not slots[u.cls]:
                    slots[u.cls] += [frame[0] + 8, frame[0]] if u.cls == "x" else [frame[0]]; frame[0] += 16
                home[u] = "sp", slots[u.cls].pop(), None
                out.append(f"str {whole(u)}, [sp, #{home[u][1]}]")
            free = [reg.pop(u)]
        reg[v], holder[v.cls, free[0]] = free[0], v

    def load(v, p, avoid):
        take(v, p, avoid)
        if v not in home:
            return out.append(f"mov x{reg[v]}, #{v.const}")
        base, at, how = home[v]
        for u, h in home.items():                        # a neighbour that is needed soon comes along
            if u.cls == v.cls and u not in reg and not how and not h[2] and h[0] == base and abs(h[1] - at) == SIZE[v.cls] and min(h[1], at) < 64 * SIZE[v.cls] and nxt(u, p) <= p + window and \
                    (u in avoid or sum(c == u.cls for c, _ in holder) < len(pool[u.cls]) or any(w.cls == u.cls and w in home and w not in avoid and w is not v and nxt(w, p) > 2 * nxt(u, p) - p + 4 for w in reg)):
                take(u, p, avoid | {v})
                lo, hi = sorted((u, v), key=lambda w: home[w][1])
                return out.append(f"ldp {whole(lo)}, {whole(hi)}, [{base}, #{home[lo][1]}]")
        out.append(f"{how[0]} {how[1]}{reg[v]}, [{base}, #{at}]" if how else f"ldr {whole(v)}, [{base}, #{at}]")

    for p, i in enumerate(ins):
        mine = set(i.reads)
        lost = [v for v, h in home.items() if i.place and h[0] == "x0" and meets((h[1], SIZE[v.cls]) if not h[2] else extent(v), i.place)]
        for v in i.reads + lost:                         # what a store overwrites and is still wanted goes to a register first
            if v not in reg:
                load(v, p, mine | set(lost))
        for v in lost:
            forget(v)
        name = dict(reg)
        ending = [v for v in dict.fromkeys(i.reads) if nxt(v, p + 1) is None and v is not i.out]
        if i.tied and i.tied not in ending:
            take(i.out, p, mine)
            out.append(f"mov v{reg[i.out]}.16b, v{name[i.tied]}.16b")
        for v in ending:
            forget(v)
            del holder[v.cls, reg.pop(v)]
        if i.tied in ending:
            reg[i.out], holder["v", name[i.tied]] = name[i.tied], i.out
        dead = i.out and nxt(i.out, p + 1) is None
        if i.out and i.out not in reg and not dead:
            take(i.out, p + 1, mine)
        if i.out:
            forget(i.out)
        text = ["xzr" if k == 0 and dead else o[1].format(reg[o[0]] if k == 0 and i.out else name[o[0]]) if isinstance(o, tuple) else f"#{o}" if isinstance(o, int) else o for k, o in enumerate(i.ops)]
        out.append(i.op + " " + ", ".join(text))
        if i.place:
            home.update((v, v.home) for v in born[i] if nxt(v, p + 1) is not None)
            home.update((o[0], ("x0", i.place[0] + SIZE[o[0].cls] * k, None)) for k, o in enumerate(i.ops[:-1]) if o[0] in reg and o[0] not in home and o[1] != "w{}")
    return out, frame[0]


def function(name, ins, turns):
    """name runs the body turns times, name_once once."""
    body, frame = allocate(ins)
    saved = [f"x{k}, x{k + 1}" for k in range(19, 31, 2)] + [f"d{k}, d{k + 1}" for k in range(8, 16, 2)]
    return "\n".join([f".globl {name}, {name}_once", f"{name}_once: mov x9, #1", "b 1f", f"{name}: mov x9, #{turns}", "1:"] + [f"stp {r}, [sp, #-16]!" for r in saved] +
                     [f"sub sp, sp, #{frame}", "mov x29, x9", "adrp x1, pool", "add x1, x1, :lo12:pool", ".p2align 6", "2:", *body, "sub x29, x29, #1", "cbnz x29, 2b", f"add sp, sp, #{frame}"] +
                     [f"ldp {r}, [sp], #16" for r in reversed(saved)] + ["ret", ""])
