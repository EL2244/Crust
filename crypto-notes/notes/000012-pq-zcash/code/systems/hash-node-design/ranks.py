"""Theorem R(c) of notes/systems/hash-node-design.md: each workflow fits the ranks.

A step takes the least rank of its band above its children, or the fixed rank
of the rank table when its object leaves its maker. The script builds the
longest chain of each workflow, and fails if a step leaves its band, takes a
child that its slot refuses, or misses its fixed rank.
"""
from math import ceil, log2

SHAPE_C = {"null", "arr", "pay", "cell2", "co", "sigf", "mlw"}
SYNC = {"flat", "mg", "tail"}
WIDE = {"wr", "ws", "wm", "wc", "wa"}
SLOTS = {  # the ids that a step takes as children
    "null": set(), "flat": set(), "sigf": set(),
    "mg": SYNC, "tail": SYNC, "arr": {"j", "tail"},
    "j": SHAPE_C, "pay": SHAPE_C, "cell2": SHAPE_C, "co": SHAPE_C, "ml": SHAPE_C, "mlw": {"ml"},
    "wr": {"pay"}, "ws": {"pay"}, "wm": WIDE, "wc": WIDE, "wa": {"rel"},
    "dn": WIDE, "dr": {"pay"}, "da": {"rel"},
    "rel": {"dn", "dr", "da"}, "top": {"dn", "dr", "da"}, "seal": {"top"},
}


class Registry:
    def __init__(self, mldsa=False):
        a, b = (30, 26) if mldsa else (0, 0)
        self.notes, self.ok, self.part, self.walk = 55, 72 + a, 84 + a, 93
        self.padded, self.b, self.handoff = 94 + a, 102 + a, 103 + a
        self.version = lambda rung: 168 + b + 4 * rung
        self.aggregate = lambda n: 188 + b + 5 * int(log2(n))
        self.top = 255 + b
        last = self.version(4)
        self.band = {"null": (0, 0), "arr": (1, last),
                     "rel": (self.aggregate(2), self.aggregate(2048)),
                     "top": (self.top - 1,) * 2, "seal": (self.top,) * 2}
        self.band.update({i: (1, 54) for i in SYNC})
        self.band.update({i: (56, last) for i in ("j", "pay", "cell2", "co", "sigf", "ml", "mlw")})
        self.band.update({i: (last + 1, self.top - 2) for i in WIDE | {"dn", "dr", "da"}})

    def step(self, id, *children, rank=None):
        """One step. Record the least rank that its children allow, for report."""
        lo, hi = self.band[id]
        assert all(c[0] in SLOTS[id] for c in children), (id, children)
        least = max([lo] + [c[1] + 1 for c in children])
        assert least <= hi and (rank is None or least <= rank <= hi), (id, least, rank)
        self.least = max([0] + [c[1] + 1 for c in children])
        return (id, least if rank is None else rank)

    def chain(self, id, count, obj):
        for _ in range(count):
            obj = self.step(id, obj)
        return obj

    def pick(self, *objs, rank=None):
        """A join of one or two objects, and the hiding step above it."""
        return self.step("arr", self.step("j", *objs), rank=rank)

    def gather(self, obj, count):
        """Join count objects like obj in a binary tree, up to the last join."""
        for _ in range(ceil(log2(count)) - 1):
            obj = self.pick(obj, obj)
        return obj


def page(reg, units, unit):
    """The highest last prefix of a cache page, over a chain of that many units."""
    stack, worst = [], ("flat", 0)
    for n in range(units):
        block = unit()
        while n & 1 and stack:
            block = reg.step("mg", stack.pop(), block)
            n >>= 1
        stack.append(block)
        prefix = stack[0]
        for later in stack[1:]:
            prefix = reg.step("mg", prefix, later)
        worst = max(worst, prefix, key=lambda o: o[1])
    return worst


def report(label, reg, obj):
    print(f"  {label:58} {obj[0]:5} needs {reg.least:3}, has {obj[1]:3}")
    return obj


def sync(reg, un):
    cache = page(reg, 8192 // un, lambda: reg.step("flat"))
    for _ in range(3):                                   # join eight pages
        cache = reg.step("mg", cache, cache)
    return reg.step("arr", reg.chain("tail", 16, cache), rank=reg.notes)


for mldsa in (False, True):
    reg = Registry(mldsa)
    print("With the ML-DSA circuits" if mldsa else "The default registry")
    for un in (13, 10):
        notes = report(f"sync, 8,192 epochs, un = {un}", reg, sync(reg, un))
    signed = reg.chain("co", 15, notes)
    if mldsa:
        signed = notes
        for left in range(15, 0, -2):                    # a Co imports two SIG facts
            for _ in range(min(2, left)):
                signed = reg.step("mlw", reg.step("ml", signed))
            signed = reg.step("co", signed)
    ok = report("15 signatures, one after another", reg, reg.pick(signed, rank=reg.ok))
    part = report("a walk over 60 cells, six to a step", reg,
                  reg.pick(reg.chain("co", 10, ok), rank=reg.part))
    walk = report("the facts of 60 cells, from two objects of NOTEs", reg,
                  reg.pick(reg.chain("cell2", 30, reg.pick(notes, notes)), rank=reg.walk))
    four = reg.step("co", reg.pick(*[reg.gather(part, 4)] * 2))
    padded = report("16 masks, merged four at a time and padded", reg,
                    reg.step("co", reg.pick(*[reg.gather(four, 4)] * 2), rank=reg.padded))
    b = report("Close over 16 parties", reg, reg.pick(*[reg.gather(padded, 16)] * 2, rank=reg.b))
    report("b exported again", reg, reg.step("pay", b, rank=reg.handoff))
    facts = report("a union of own hand-offs", reg,
                   reg.step("pay", reg.pick(part, walk), rank=reg.handoff))
    obj = reg.gather(facts, 32)
    obj = reg.pick(obj, obj)                             # this join runs the first Asm
    for _ in range(24):
        obj = reg.pick(obj)
    version = report("25 Asm steps over 32 objects, then b", reg,
                     reg.step("pay", reg.pick(obj, facts), rank=reg.version(0)))
    for rung in range(1, 5):
        version = reg.step("pay", reg.pick(version, facts), rank=reg.version(rung))
    report("a change of fee to the next rung, with a join", reg, version)
    report("an aggregate of 2 versions", reg,
           reg.step("rel", reg.step("dr", version), rank=reg.aggregate(2)))
    wide = reg.step("wc", reg.step("wm", reg.step("wr", version)))
    report("an aggregate from versions, through wr, wm, wc", reg,
           reg.step("rel", reg.step("dn", wide), rank=reg.aggregate(2)))
    for g in range(1, 11):
        lower = ("rel", reg.aggregate(2**g))
        wide = reg.step("wc", reg.step("wm", reg.step("wa", lower)))
        agg = reg.step("rel", reg.step("dn", wide), rank=reg.aggregate(2**(g + 1)))
    report("a merge into the next grade, through 64 wide objects", reg, agg)
    for label, first, child, depth in (("a block of 2^18 versions", "wr", version, 6),
                                       ("a block from aggregates, trees of depth 8", "wa", agg, 8),
                                       ("a block from aggregates, trees of depth 11", "wa", agg, 11)):
        merges = min(4, (20 - depth) // 3)               # levels of eight under Canon's slots
        wide = reg.step("wc", reg.chain("wm", merges - 1, reg.step(first, child)))
        wide = reg.chain("wm", 3, wide)                  # merge up to 128 slices of 2,048
        top = report(f"{label}, {8**merges} wide objects", reg,
                     reg.step("top", reg.step("dn", wide)))
        reg.step("seal", top)
        print(f"    a chain of {1 + merges + 3 + 3} steps")

print("The clocked profile")
version = lambda rung, s: 168 + 4 * rung + s
aggregate = lambda g, s: 202 + 5 * (g + s)
assert all(version(4, s) + 5 <= aggregate(1, s) for s in range(15))
assert all(aggregate(g, s) + 5 <= min(aggregate(g + 1, s), aggregate(g, s + 1))
           for g in range(1, 12) for s in range(15))
print(f"  versions up to {version(4, 14)}, aggregates up to {aggregate(11, 14)},"
      f" TOP = {aggregate(11, 14) + 12}")
