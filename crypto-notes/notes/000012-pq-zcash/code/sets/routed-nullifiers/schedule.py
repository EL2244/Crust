"""Binomial write/read schedule. A node is named by its closing epoch b (one node closes at every b >= 1)."""

from math import comb
from functools import lru_cache
from collections import namedtuple

# interval [a,b); slot 0..Wi-1 inner (= w-1), slot Wi = era
Node = namedtuple("Node", "a b slot id", defaults=[0])
U = 1 << 24  # id of the unit node [b-1,b) is U+b when the node closing at b is longer than one epoch


def T(w, k):
    return comb(w + k, k)


class Schedule:
    def __init__(s, Wi, Ki):
        s.Wi, s.Ki, s.P, s.W = Wi, Ki, T(Wi, Ki), Wi + 1
        s._n = {}

        def rec(a, w, k):
            if w == 0 or k == 0:
                return
            m = a + T(w - 1, k)
            s._n[m] = Node(a, m, w - 1)
            rec(a, w - 1, k)
            rec(m, w, k - 1)

        rec(0, Wi, Ki)
        s._n[s.P] = Node(0, s.P, Wi)
        assert sorted(s._n) == list(range(1, s.P + 1))
        s._A = [[n.b for n in s._n.values() if n.a <= e < n.b] for e in range(s.P)]

    def unit(s, x):
        n = s.node(x + 1)
        return n if n.slot == 0 else Node(x, x + 1, n.slot - 1, U + x + 1)

    def node(s, b):
        if b > U:
            return s.unit(b - U - 1)
        j = (b - 1) // s.P
        n = s._n[b - j * s.P]
        return Node(n.a + j * s.P, b, n.slot, b)

    def A(s, e):
        j = e // s.P
        return [s.node(b + j * s.P) for b in s._A[e % s.P]] + [u for u in [s.unit(e)] if u.id > U]

    def canon(s, f):
        "whole-node tiling of [0,f), oldest first"
        out = []
        while f > 0:
            n = s.node(f)
            out.append(n)
            f = n.a
        return out[::-1]

    def slot_max(s):
        return [max(n.b - n.a for n in s._n.values() if n.slot == j) for j in range(s.W)]

    def avgW(s):
        return sum(len(s.A(e)) for e in range(s.P)) / s.P


if __name__ == "__main__":
    for Wi in range(1, 8):
        for Ki in range(1, 8):
            s = Schedule(Wi, Ki)
            for e in range(2 * s.P):
                A = s.A(e)
                c = s.canon(e)
                assert len(A) <= s.W and len({n.slot for n in A}) == len(A)
                assert len([n for n in c if n.slot < Wi]) <= Ki
                assert not {n.b for n in A} & {n.b for n in c}
    s = Schedule(4, 5)
    print(s.P, s.slot_max(), s.avgW())
