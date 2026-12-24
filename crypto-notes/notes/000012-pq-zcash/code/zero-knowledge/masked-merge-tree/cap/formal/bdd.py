# bdd.py: reduced ordered binary decision diagrams. Two functions are equal exactly when their nodes are.
class BDD:
    def __init__(s, order):
        s.level = {v: i for i, v in enumerate(order)}
        s.node, s.unique, s.memo = [(1 << 30, 0, 0), (1 << 30, 1, 1)], {}, {}
    def make(s, l, a, b):
        if a == b: return a
        k = l, a, b
        if k not in s.unique:
            if len(s.node) > 1 << 22: raise MemoryError
            s.unique[k] = len(s.node); s.node.append(k)
        return s.unique[k]
    def var(s, v): return s.make(s.level[v], 0, 1)
    def apply(s, op, f, g):      # op: '&', '|' or '^'
        if f > g: f, g = g, f
        if f == g: return 0 if op == '^' else f
        if f == 0: return 0 if op == '&' else g
        if f == 1 and op != '^': return g if op == '&' else 1
        k = op, f, g
        if k not in s.memo:
            (l, a, b), (m, c, d) = s.node[f], s.node[g]
            if l > m: a = b = f
            if m > l: c = d = g
            s.memo[k] = s.make(min(l, m), s.apply(op, a, c), s.apply(op, b, d))
        return s.memo[k]
    def no(s, f): return s.apply('^', f, 1)
    def all(s, fs):      # lowest first, so that each step touches only the top of what is built
        r = 1
        for f in sorted(fs, key=lambda f: -s.node[f][0]): r = s.apply('&', r, f)
        return r
    def exists(s, f, vs):
        levels, memo = {s.level[v] for v in vs}, {0: 0, 1: 1}
        def go(f):
            if f not in memo:
                l, a, b = s.node[f]
                memo[f] = s.apply('|', go(a), go(b)) if l in levels else s.make(l, go(a), go(b))
            return memo[f]
        return go(f)
    def zero(s, terms):      # the sum over F_2 of these products is 0
        r = 1
        for t in terms: r = s.apply('^', r, s.all(map(s.var, t)))
        return r
    def same(s, f, g): return s.no(s.apply('^', f, g))
    def implies(s, f, g): return s.apply('|', s.no(f), g)
    def weight(s, vs, on):      # exactly one of vs is 1 if on, and none if not
        none, one = 1, 0
        for v in sorted(vs, key=lambda v: -s.level[v]): none, one = s.make(s.level[v], none, 0), s.make(s.level[v], one, none)
        return s.apply('|', s.apply('&', on, one), s.apply('&', s.no(on), none))
    def less(s, x, y):      # integers, lowest bit first: the highest bit in which they differ decides
        r = 0
        for a, b in zip(x, y): r = s.apply('|', s.apply('&', s.no(a), b), s.apply('&', s.same(a, b), r))
        return r
