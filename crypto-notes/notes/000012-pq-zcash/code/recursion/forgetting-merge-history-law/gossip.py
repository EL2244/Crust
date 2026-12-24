#!/usr/bin/env python3
"""Bytes on chain per distinct surviving leaf, for the table of typical histories in Section K.

An object is a forest of merges. It has room for k node bodies and 3 raw leaves, folds by the policy LEX
when it overflows, and puts no bound on the fan-in. Leaf i is the vertex -(i + 1), and nodes are numbered from 0."""

import heapq
import random

LEAF_BYTES, NODE_BYTES, TOKEN_BYTES, RAW_ROOM = 46, 72, 32, 3


class World:
    """The children and the depth at birth of every node ever made."""

    def __init__(self):
        self.children, self.rank = [], []

    def new_node(self, kids, rank):
        self.children.append(kids)
        self.rank.append(rank)
        return len(self.children) - 1


class Object:
    def __init__(self):
        self.tops = []  # nodes whose bodies are carried
        self.raw = set()  # leaves whose bodies are carried
        self.parent = {}  # every active vertex; None for tops and raw leaves

    def leaves(self):
        return {v for v in self.parent if v < 0}

    def nodes(self):
        return sum(v >= 0 for v in self.parent)


def prune(parent, keep):
    """The part of a forest that lies on the paths above the leaves in keep."""
    out = {}
    for v in keep:
        while v is not None and v not in out:
            out[v] = parent[v]
            v = parent[v]
    return out


def compact(world, obj, k, spare):
    """LEX: on overflow, fold the raw leaves with every top that is no deeper than the k-th.
    An unused node slot holds `spare` more raw leaves."""
    if len(obj.tops) <= k and len(obj.raw) <= RAW_ROOM + (k - len(obj.tops)) * spare:
        return
    tops = sorted(obj.tops, key=lambda t: -world.rank[t])
    folded = [t for t in tops if world.rank[t] <= world.rank[tops[k - 1]]] if len(tops) >= k else []
    kids = folded + list(obj.raw)
    v = world.new_node(kids, 1 + max([world.rank[t] for t in folded] + [0]))
    for c in kids:
        obj.parent[c] = v
    obj.parent[v] = None
    obj.tops = [t for t in tops if t not in folded] + [v]
    obj.raw = set()


def union(world, a, b):
    """Keep the forest of a, and reach each new leaf of b along a path that adds the fewest nodes."""
    known = set(a.parent) | set(b.parent)
    dist = {v: 0 for v in a.parent}
    parent = dict(a.parent)
    for v in b.raw:
        if v not in a.parent:
            dist[v], parent[v] = 0.5, None
    heap = [(0, v) for v in a.parent if v >= 0]
    for t in b.tops:
        if t not in a.parent:
            dist[t], parent[t] = 2, None
            heap.append((2, t))
    heapq.heapify(heap)
    while heap:
        d, v = heapq.heappop(heap)
        if d > dist[v]:
            continue
        for c in world.children[v]:
            if c in known and c not in a.parent and d + (c >= 0) < dist.get(c, float('inf')):
                dist[c], parent[c] = d + (c >= 0), v
                if c >= 0:
                    heapq.heappush(heap, (dist[c], c))
    out = Object()
    out.parent = prune(parent, a.leaves() | (b.leaves() - a.leaves()))
    for v in list(out.parent):  # an item that already lies under an active node needs no body
        if v >= 0:
            for c in world.children[v]:
                if c in out.parent and out.parent[c] is None:
                    out.parent[c] = v
    out.tops = [v for v, p in out.parent.items() if v >= 0 and p is None]
    out.raw = {v for v, p in out.parent.items() if v < 0 and p is None}
    return out


def merge(world, a, b, k, spare):
    out = min(union(world, a, b), union(world, b, a), key=lambda o: o.nodes() + len(o.tops) + len(o.raw) / 4)
    compact(world, out, k, spare)
    return out


def collect(n, parties, copies, lone, k, spare, seed):
    """Each leaf reaches `copies` parties, or one with probability `lone`. The parties then merge in pairs."""
    random.seed(seed)
    world, objs = World(), [Object() for _ in range(parties)]
    for i in range(n):
        for j in random.sample(range(parties), 1 if random.random() < lone else copies):
            objs[j].parent[-(i + 1)] = None
            objs[j].raw.add(-(i + 1))
            compact(world, objs[j], k, spare)
    while len(objs) > 1:
        objs = [merge(world, a, b, k, spare) for a, b in zip(objs[::2], objs[1::2])]
    assert len(objs[0].leaves()) == n
    return world, objs[0]


def bytes_per_leaf(world, parent):
    """With names only; with a token for each child that is not active; and with one for each repeat as well."""
    leaves = sum(v < 0 for v in parent)
    names = LEAF_BYTES + NODE_BYTES * (len(parent) - leaves) / leaves
    slots = [(v, c) for v in parent if v >= 0 for c in world.children[v]]
    absent = sum(c not in parent for v, c in slots)
    unused = sum(parent.get(c) != v for v, c in slots)
    return names, names + TOKEN_BYTES * absent / leaves, names + TOKEN_BYTES * unused / leaves


def main():
    # the reference merge holds seven raw leaves when it holds no node
    rooms = (1, 4), (2, 0), (3, 0), (10, 0)
    rows = []
    for name, copies, lone in (
        ('each leaf reaches one party', 1, 0),
        ('each leaf reaches four', 4, 0),
        ('95% reach every party, 5% only one', 16, 0.05),
    ):
        row = []
        for k, spare in rooms:
            runs = [collect(1024, 16, copies, lone, k, spare, seed) for seed in (0, 1)]
            costs = [bytes_per_leaf(world, obj.parent) for world, obj in runs]
            row.append([sum(x) / 2 for x in zip(*costs)])
        rows.append((name, row))
    n, shares, columns = 4096, (2, 10, 100), []
    for k, spare in rooms:
        world, chain = collect(n, 1, 1, 0, k, spare, 0)
        leaves = sorted(chain.leaves(), reverse=True)
        columns.append([bytes_per_leaf(world, prune(chain.parent, random.sample(leaves, n // s))) for s in shares])
    for i, s in enumerate(shares):
        rows.append(('%d%% of one chain survive' % (100 // s), [c[i] for c in columns]))

    for j, title in enumerate(
        (
            'Names only',
            'With 32-byte tokens, if a slot may point to a child that is active elsewhere',
            'With 32-byte tokens, if each repeat of a child is cut',
        )
    ):
        print('\n' * (j > 0) + title)
        print('%-40s' % 'room for nodes' + ''.join('%8d' % k for k, _ in rooms))
        for name, row in rows:
            print('%-40s' % name + ''.join('%8.0f' % x[j] for x in row))


if __name__ == '__main__':
    main()
