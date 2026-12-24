#!/usr/bin/env python3
"""mutants.py PROGRAM : altered programs, each of which the check must refuse."""

import sys

from check import Refused, check
from validator import NOL, load


def first(items, test):
    return next(i for i, x in enumerate(items) if test(x))


def drop_wire_constraints(C, test):
    C.zero = [x for x in C.zero if not test(C.wires[x])]


def names(w, x):
    return w[0] == 'sum' and (x in [y for y, _ in w[2]] or any(x in p for p in w[3]))


def hint(C, kind):
    return first(C.wires, lambda w: w[0] == 'view' and w[3] and w[3][0] == kind)


def padding(C):
    del C.halves[first(C.halves, lambda h: h[0] == [48])]


def wrong_constant(C):
    i = first(C.halves, lambda h: h[0] == [40])
    C.halves[i] = [40], C.halves[i][1] ^ 1


def chain(C):
    del C.halves[first(C.halves, lambda h: len(h[0]) == 2 and sum(h[0]) % 2)]


def statement(C):
    drop_wire_constraints(C, lambda w: names(w, first(C.wires, lambda v: v[0] == 'public')))


def path(C):
    d = C.ops[first(C.ops, lambda o: o[0] == 3)][1]
    out = next(o[2] for o in C.ops if o[0] == 1 and o[1] == d)
    reads = []  # the wires that depend on the child's digest
    for w in C.wires:
        reads.append(
            out in w[2]
            if w[0] == 'view'
            else w[0] == 'sum' and any(reads[x] for x in [x for x, _ in w[2]] + [x for p in w[3] for x in p])
        )
    C.zero = [x for x in C.zero if not reads[x]]


def swap_on_other_bit(C):
    C.ops[first(C.ops, lambda o: o[0] == 3)][4] ^= 1


def third_swap_bit(C):
    i = first(C.ops, lambda o: o[0] == 3)
    C.ops.insert(i, C.ops[i][:4] + [63])


def bit_field(C):
    C.ops[first(C.ops, lambda o: o[0] == 5)][3] += 1


def read_twice(C):
    reads = [o for o in C.ops if o[0] == 0]
    reads[-1][2] = reads[-2][2]


def overwritten_read(C):
    i = max(i for i, o in enumerate(C.ops) if o[0] == 0)
    l = C.ops[i][1]
    C.ops.insert(i + 1, [1, l, NOL, NOL, 0])
    C.halves.append(([l], 0))


def late_write(C):
    C.ops.append([1, 48, NOL, NOL, 0])


def early_read(C):
    i = first(C.ops, lambda o: o[0] == 1 and o[2] != NOL and o[2] % 2)
    C.ops.insert(0, C.ops.pop(i))


def unwritten(C):
    del C.ops[first(C.ops, lambda o: o[:2] == [1, 48])]


def call_twice(C):
    C.ops.append([2, 0, 0, 0, 0])


def comparison(C):
    C.ops.append([4, 0, 1, C.rec - 8, 0])


def write_to_hint(C):
    C.ops.append([1, C.hint_lane(0), NOL, NOL, 0])


def no_constraint(kind):
    def f(C):
        ln = C.wires[hint(C, kind)][2]
        views = [i for i, w in enumerate(C.wires) if w[0] == 'view' and w[2][0] == ln[0]]
        x = first(C.zero, lambda x: any(names(C.wires[x], v) for v in views))
        del C.zero[x]

    f.__name__ = 'no constraint on a hint of kind %d' % kind
    return f


def hint_read_early(C):
    i = hint(C, 0)
    j = first(C.wires, lambda w: w[0] == 'view' and not w[3])
    C.wires[j] = ('view', C.wires[j][1], list(C.wires[i][2]), None)


def hint_set_twice(C):
    C.wires.append(C.wires[hint(C, 0)])


def constants_not_a_basis(C):
    old = C.maps[C.emap][5]
    C.maps = [tuple(C.maps[C.emap][4] if c == old else c for c in m) if old in m else m for m in C.maps]


def powers_out_of_order(C):
    x0 = C.wires[hint(C, 2)][3][3]
    a, b = C.X[x0 + 2], C.X[x0 + 3]
    C.X[x0 + 2], C.X[x0 + 3] = b, a
    coordinates = {w[2][0] for w in C.wires if w[0] == 'view' and w[3] and w[3][0] == 2}
    for x in C.zero:
        w = C.wires[x]
        if w[0] == 'sum' and any(C.wires[q][0] == 'view' and C.wires[q][2][0] in coordinates for _, q in w[3]):
            C.wires[x] = w[:3] + ([({a: b, b: a}.get(p, p), q) for p, q in w[3]],)


def subfield_allowed(C):
    x1 = C.X[C.wires[hint(C, 2)][3][3] + 1]
    x = next(w[3][2] for w in C.wires if w[0] == 'view' and w[3] and w[3][0] == 1 and names(C.wires[w[3][2]], x1))
    C.wires[x] = ('sum', 0, [(x1, 1)], [])


sys.setrecursionlimit(100000)
print('unaltered: passes, %d defining bits' % check(load(sys.argv[1]))[0])
for alter in [
    call_twice, late_write, unwritten, early_read, read_twice, write_to_hint, third_swap_bit, comparison, padding,
    wrong_constant, chain, statement, path, swap_on_other_bit, bit_field, overwritten_read, no_constraint(0),
    no_constraint(1), no_constraint(2), hint_read_early, hint_set_twice, constants_not_a_basis, powers_out_of_order,
    subfield_allowed,
]:
    C = load(sys.argv[1])
    alter(C)
    try:
        check(C)
        result = 'PASSES'
    except Refused as e:
        result = 'refused, %s' % e
    print('%s: %s' % (alter.__name__.replace('_', ' '), result))
    if result == 'PASSES':
        raise SystemExit(1)
