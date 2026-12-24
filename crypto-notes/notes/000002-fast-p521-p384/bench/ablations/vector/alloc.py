"""Registers for a straight text in its own order: the value needed furthest ahead is spilled. For tests; timed kernels are allocated by ../search."""
import re

V = re.compile(r"%([xyz]mm)(\d+)")
READS_DEST = ("vpmadd52", "vpternlog", "vpermt2", "vpermi2", "vpshrdv", "vfmadd", "vfnmadd", "vfmsub", "vfnmsub")


def allocate(lines, count, mov, base, size, room):
    steps = []
    for l in lines:
        name, rest = l.split(None, 1)
        regs = [int(m.group(2)) for m in V.finditer(rest)]
        last = rest.split(",")[-1]
        d = int(V.search(last).group(2)) if V.search(last) else None
        if name in ("vpxorq", "vpxor") and len(set(regs)) == 1:
            reads = []
        else:
            reads = regs if d is None or name.startswith(READS_DEST) or ("{%k" in last and "{z}" not in last and not name.startswith(("vpblendm", "vblendm"))) else regs[:-1]
        steps.append((l, reads, d))
    nxt, ahead = {}, []
    for l, reads, d in reversed(steps):             # the next read of each value, after each step
        ahead.append(dict(nxt))
        if d is not None:
            nxt.pop(d, None)
        for r in reads:
            nxt[r] = len(steps) - len(ahead)
    ahead.reverse()
    kind = {32: "ymm", 16: "xmm", 64: "zmm"}[size]
    where, free, slot, spare, out = {}, list(range(count))[::-1], {}, list(range(room))[::-1], []

    def take(keep, after):
        if not free:
            v = max((v for v in where if v not in keep), key=lambda v: after.get(v, 10**9))
            if v in after and v not in slot:
                slot[v] = spare.pop()
                out.append(f"\t{mov} %{kind}{where[v]}, {base + size * slot[v]}(%rdi)")
            free.append(where.pop(v))
        return free.pop()
    for (l, reads, d), after in zip(steps, ahead):
        for r in reads:
            if r not in where:
                where[r] = take(reads, after)
                out.append(f"\t{mov} {base + size * slot[r]}(%rdi), %{kind}{where[r]}")
        now = dict(where)
        for r in set(reads):
            if r not in after and r != d:
                free.append(where.pop(r))
                if r in slot:
                    spare.append(slot.pop(r))
        if d is not None:
            if d in slot:
                spare.append(slot.pop(d))
            if d not in where:
                where[d] = take((), after)
            dest = where[d]
        head, _, tail = l.rpartition(",")
        sub = lambda t, m: V.sub(lambda x: f"%{x.group(1)}{m(int(x.group(2)))}", t)
        if d is None:
            out.append(sub(l, now.get))
        else:
            out.append(sub(head, lambda r: now.get(r, dest)) + "," + sub(tail, lambda r: dest))
            if d not in after:
                free.append(where.pop(d))
    return out
