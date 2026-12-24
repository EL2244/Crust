"""One binary tree with L leaves, and the sketch that replaces its nodes in a compact table.

Nodes are numbered as in a heap: the root is 1, node v has the children 2v and
2v + 1, the inner nodes are 1 to L - 1 and the leaves are L to 2L - 1. The
values of all nodes form an array of shape (2L, 16) whose row 0 is unused.
A challenge hides some leaves. These leaves and their ancestors are the hidden
nodes, and the cover lists the children of hidden nodes that are not hidden.
"""
import numpy as np

from . import field


def hidden_nodes(leaves):
    """The set of the given leaf nodes and their ancestors."""
    hidden = set()
    for v in leaves:
        while v and v not in hidden:
            hidden.add(v)
            v //= 2
    return hidden


def cover(leaves):
    """The open children of hidden nodes, in increasing order."""
    hidden = hidden_nodes(leaves)
    return sorted(v ^ 1 for v in hidden if v > 1 and v ^ 1 not in hidden)


def fill(values, known, expand):
    """Expand the known nodes down to the leaves, in place.

    known is a boolean array that marks the rows of values that are set, and
    expand(nodes, parents) returns the values of the left and the right children.
    """
    leaf_count = len(values) // 2
    start = 1
    while start < leaf_count:
        level = np.arange(start, min(2 * start, leaf_count))
        nodes = level[known[level]]
        if len(nodes):
            values[2 * nodes], values[2 * nodes + 1] = expand(nodes, values[nodes])
            known[2 * nodes] = known[2 * nodes + 1] = True
        start *= 2


class Sketch:
    """A short table from which the cover of any tau leaves is recovered.

    The inner nodes are sorted into layers by height, the greatest distance to
    a leaf below. A layer J has at most min(|J|, tau) hidden nodes. Node number
    i of a layer gets the point i + 1 of K. For each layer and each j below
    min(|J|, tau), the sketch holds the sum over the layer of point^j times
    the left child, and the same sum for the right child.

    In a half-tree the right child is the left child plus the parent. Then
    the sketch holds the root and the sums for left children only.
    """

    def __init__(self, leaf_count, tau, half):
        self.leaf_count, self.half = leaf_count, half
        height = np.zeros(2 * leaf_count, int)
        for v in range(leaf_count - 1, 0, -1):
            height[v] = 1 + height[2 * v]  # the left subtree is never the lower one
        self.height = height
        inner = np.arange(1, leaf_count)
        self.layers = {h: inner[height[1:leaf_count] == h] for h in range(height[1], 0, -1)}
        self.point = np.zeros(leaf_count, np.int64)
        self.sides = (0,) if half else (0, 1)
        self.offset = {}
        position = 1 if half else 0
        for h, layer in self.layers.items():
            self.point[layer] = 1 + np.arange(len(layer))
            for side in self.sides:
                self.offset[h, side] = position
                position += min(len(layer), tau)
        self.tau, self.length = tau, position

    def _power_sums(self, nodes, children, count):
        """The sums over i of point(nodes[i])^j children[i], for j < count."""
        sums = np.zeros((count, 16), np.uint8)
        for j in range(count):
            sums[j] = field.total(children)
            children = field.scale_each(self.point[nodes], children)
        return sums

    def compress(self, values):
        """The sketch of a tree."""
        x = np.zeros((self.length, 16), np.uint8)
        if self.half:
            x[0] = values[1]
        for (h, side), start in self.offset.items():
            layer = self.layers[h]
            count = min(len(layer), self.tau)
            x[start:start + count] = self._power_sums(layer, values[2 * layer + side], count)
        return x

    def _weights(self, hidden):
        """For each hidden inner node v, the coefficients of the polynomial that is 1
        at the point of v and 0 at the points of the other hidden nodes of its layer."""
        weights = {}
        for h in self.layers:
            members = [v for v in hidden if v < self.leaf_count and self.height[v] == h]
            for v in members:
                poly, value = [1], 1
                for other in members:
                    if other != v:
                        point = int(self.point[other])
                        poly = [a ^ field.mul(b, point) for a, b in zip([0] + poly, poly + [0])]
                        value = field.mul(value, point ^ int(self.point[v]))
                scale = field.inverse(value)
                weights[v] = [field.mul(scale, c) for c in poly]
        return weights

    def _terms(self, node):
        """The pairs (parent, side) whose children add up to node (with the root, if
        the second value is true)."""
        if not self.half:
            return [(node // 2, node & 1)], False
        terms = []
        while node > 1:
            terms.append((node // 2, 0))
            if node & 1 == 0:
                return terms, False
            node //= 2
        return terms, True

    def _combine(self, leaves, sums, root):
        """One value for each node of the cover: sums[h, side] is weighted by the
        polynomial of each parent in _terms."""
        weights = self._weights(hidden_nodes(leaves))
        result = []
        for node in cover(leaves):
            terms, with_root = self._terms(node)
            value = root if with_root else 0
            for parent, side in terms:
                w = weights[parent]
                value ^= field.inner(w, sums[self.height[parent], side][:len(w)])
            result.append(value)
        return result

    def pick(self, leaves, x):
        """The K-linear map of the challenge. On a sketch, entry i is node i of the
        cover plus a combination of children of open nodes."""
        entries = field.to_ints(x)
        sums = {key: entries[start:start + self.tau] for key, start in self.offset.items()}
        return field.from_ints(self._combine(leaves, sums, entries[0]))

    def recover(self, leaves, z, expand):
        """All open nodes from z = pick(leaves, sketch), from the root down.

        Returns the array of values and the array that marks the open nodes.
        """
        hidden = hidden_nodes(leaves)
        weights = self._weights(hidden)
        values = np.zeros((2 * self.leaf_count, 16), np.uint8)
        known = np.zeros(2 * self.leaf_count, bool)
        picked = dict(zip(cover(leaves), field.to_ints(z), strict=True))
        open_sums = {}
        for h, layer in self.layers.items():
            # Every open node of this layer is known: it is in the cover or below it,
            # and its parent lies in a higher layer.
            nodes = layer[known[layer]]
            assert len(nodes) + sum(int(v) in hidden for v in layer) == len(layer)
            if len(nodes):
                values[2 * nodes], values[2 * nodes + 1] = expand(nodes, values[nodes])
                known[2 * nodes] = known[2 * nodes + 1] = True
            for side in self.sides:
                count = min(len(layer), self.tau)
                sums = self._power_sums(nodes, values[2 * nodes + side], count)
                open_sums[h, side] = field.to_ints(sums)
            for node, value in picked.items():
                if self.height[node // 2] == h:
                    for parent, side in self._terms(node)[0]:
                        w = weights[parent]
                        value ^= field.inner(w, open_sums[self.height[parent], side][:len(w)])
                    values[node] = field.from_ints([value])[0]
                    known[node] = True
        return values, known
