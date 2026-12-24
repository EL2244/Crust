"""Blocks and a node that adopts, finalizes and counts substitutes. Difficulty is fixed, so work is height."""


class Block:
    """line[h] is the ancestor at height h; blocks of one branch share the list."""

    def __init__(self, parent=None, honest=True, valid=True):
        self.parent, self.honest, self.valid = parent, honest, valid
        self.height = parent.height + 1 if parent else 0
        if parent is None:
            self.line = []
        elif len(parent.line) == self.height:
            self.line = parent.line
        else:
            self.line = parent.line[:self.height]
        self.line.append(self)

    def anc(self, h):
        return self.line[h]

    def above(self, other):
        """True if other is this block or an ancestor."""
        return other.height <= self.height and self.line[other.height] is other


def fork_height(a, b):
    lo, hi = 0, min(a.height, b.height)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if a.line[mid] is b.line[mid] else (lo, mid - 1)
    return lo


class Node:
    """finality: 'depth' (fin blocks under the tip) or 'heaviest' (and on the heaviest known header chain).
    substitutes: 'headers', 'count-then-adopt' or 'atomic'. skip: evidence is not checked under that many headers."""

    def __init__(self, start, fin, finality="heaviest", substitutes="atomic", skip=None):
        self.fin, self.finality, self.substitutes, self.skip = fin, finality, substitutes, skip
        self.tops = [start]                 # known headers with no known child
        self.bodies, self.proofs, self.refused = set(), set(), set()
        self.passed = set(start.line[:start.height + 1])
        self.offered, self.counted = [], []  # substitutes, each a pair (first, last)
        self.tip, self.final, self.deepest = start, start.anc(max(0, start.height - fin)), 0
        self.front = {}

    def header(self, b):
        if any(t.above(b) for t in self.tops):
            return
        self.tops = [t for t in self.tops if not b.above(t)] + [b]

    def body(self, b, proof=True):
        self.header(b)
        self.bodies.add(b)
        if proof:
            self.proofs.add(b)

    def allowed(self):
        """Tops of the header chains above the final block, cut below a refused block."""
        out = []
        for t in self.tops:
            for r in self.refused:
                if t.above(r):
                    t = r.parent
            if t.above(self.final):
                out.append(t)
        return out

    def heaviest(self):
        best = self.tip
        for t in self.allowed():
            if t.height > best.height or (t.height == best.height and t.above(self.tip)):
                best = t
        return best

    def covered(self, b, subs):
        return any(first.height <= b.height and last.above(b) for first, last in subs)

    def advance(self, top, passed, subs):
        """Extend passed along the chain of top; return the highest passed block."""
        h = self.front.get(id(top.line), 0) if passed is self.passed else self.reach
        h = min(h, top.height)
        while h < top.height:
            b = top.line[h + 1]
            if b not in passed:
                buried = self.skip is not None and top.height - b.height >= self.skip
                if b not in self.bodies or not (buried or b in self.proofs or self.covered(b, subs)):
                    break
                if not b.valid and not buried:
                    self.refused.add(b)
                    break
                passed.add(b)
            h += 1
        if passed is self.passed:
            self.front[id(top.line)] = max(h, self.front.get(id(top.line), 0))
        return top.line[h]

    def count(self):
        top = self.heaviest()
        for s in self.offered:
            first, last = s
            if s in self.counted or first.parent not in self.passed:
                continue
            if self.substitutes == "headers":
                if any(t.above(last) and t.height >= last.height + self.fin for t in self.allowed()):
                    self.counted.append(s)
                continue
            if not top.above(last) or top.height < last.height + self.fin:
                continue
            trial, self.reach = set(), first.height - 1
            end = self.advance(top, trial, self.counted + [s])
            if end.height < last.height + self.fin:
                continue
            if self.substitutes == "count-then-adopt" or end.height > self.tip.height:
                self.counted.append(s)
                if self.substitutes == "atomic":
                    self.passed |= trial
                    self.adopt(end)
                return True
        return False

    def adopt(self, b):
        self.deepest = max(self.deepest, self.tip.height - fork_height(self.tip, b))
        self.tip = b
        self.finalize()

    def finalize(self):
        h = self.tip.height - self.fin
        if self.finality == "heaviest":
            h = min(h, fork_height(self.tip, self.heaviest()))
        if h > self.final.height:
            self.final = self.tip.anc(h)

    def update(self):
        while self.offered and self.count():
            pass
        best = self.tip
        for t in self.allowed():
            b = self.advance(t, self.passed, self.counted)
            if b.height > best.height:
                best = b
        if best is not self.tip:
            self.adopt(best)
        self.finalize()

    def hole(self):
        """A block of the node's chain whose only evidence speaks of a block that is gone."""
        kept = [s for s in self.counted if self.tip.above(s[1])]
        for first, last in self.counted:
            for h in range(first.height, fork_height(self.tip, last) + 1):
                b = last.anc(h)
                if b not in self.proofs and not self.covered(b, kept):
                    return True
        return False
