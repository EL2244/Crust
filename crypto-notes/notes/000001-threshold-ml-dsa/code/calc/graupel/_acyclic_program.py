"""The keyed list for Graupel with no key cycle: the calls, the shape of each switch, and their text.

A shape is a level, a list of special primes and the first prime of each digit. Chain primes above the level may serve as special primes,
so each modulus divides the product of all primes. Switches that are summed before one division share the first primes of their lists.
"""
import functools
import hashlib
from collections import defaultdict

from _acyclic_low import *

N, SUB = 61440, 15360
PRIMES = list(BASE)


class Unit:
    """Switches that one division closes: a call, or the shifts and sums that share shifts."""
    def __init__(u, calls): u.calls, u.keys, u.at, u.drop = calls, {k for c in calls for k in c.keys}, calls[0].at, min(c.drop for c in calls if c.op != "shift")


def units(B):
    root, by = {}, {c.out: c for c in B.calls}
    find = lambda x: x if root.setdefault(x, x) == x else find(root[x])
    for c in B.calls:
        if c.op == "mixsum":
            for x in c.ins:
                root[find(x)] = find(c.out)
    got = defaultdict(list)
    for c in B.calls:
        if c.op in ("apply", "mulsum", "shift", "mixsum"):
            got[find(c.out)].append(c)
    return [Unit(v) for v in got.values()]


def shapes(B, want):
    q, lg = B.q, [math.log2(p) for p in B.q]
    bits = lambda l: sum(q[i].bit_length() for i in l)

    @functools.cache
    def cut(l, d):
        """Starts of d digits on l primes with the least largest digit."""
        if d == 1:
            return sum(lg[:l]), (0,)
        return min((max(cut(a, d - 1)[0], sum(lg[a:l])), cut(a, d - 1)[1] + (a,)) for a in range(d - 1, l))

    us, level, root = units(B), defaultdict(int), {}
    find = lambda x: x if root.setdefault(x, x) == x else find(root[x])
    for u in us:
        for k in u.keys:
            level[k] = max(level[k], u.at)
            root[find(k)] = find(min(u.keys))
    groups, shape, count = defaultdict(list), {}, {}
    for k in B.switch:
        groups[find(k)].append(k)
    for g in groups.values():
        mine = [u for u in us if u.keys & set(g)]
        if B.switch[g[0]][2] == "ok":
            shape.update({k: (6, (29, 30), tuple(range(6))) for k in g})
            count.update({id(u): 2 for u in mine})
            continue
        top = max(level[k] for k in g)
        free = sorted(range(top, len(q)), key=lambda i: (i < 29, -q[i]))
        kinds = {(u.at, u.drop, want(u), tuple(sorted(u.keys))) for u in mine}

        def plan(D):
            held, need = defaultdict(int), {}
            for at, drop, m, keys in kinds:
                starts = [[a for a in cut(level[k], D[k])[1] if a < at] + [at] for k in keys]
                gap = max(sum(lg[a:b]) for s in starts for a, b in zip(s, s[1:])) + m - sum(lg[at - drop:at])
                gap += math.log2(sum(len(s) - 1 for s in starts)) * (at > 6)
                s = next((s for s in range(1, len(free) + 1) if sum(lg[i] for i in free[:s]) >= gap), None)
                if s is None:
                    return math.inf, None, None
                need[at, drop, m, keys] = s
                for k in keys:
                    held[k] = max(held[k], s)
            return sum(D[k] * (bits(range(level[k])) + bits(free[:held[k]])) for k in g), held, need

        best = min(({k: min(d, level[k]) for k in g} for d in range(1, 9)), key=lambda D: plan(D)[0])
        more = True
        while more:
            tries = [{**best, k: best[k] + s} for k in g for s in (1, -1) if 1 <= best[k] + s <= level[k]]
            tries += [{k: max(1, best[k] - (level[k] == l)) for k in g} for l in {level[k] for k in g}]
            new = min(tries, key=lambda D: plan(D)[0])
            more = plan(new)[0] < plan(best)[0]
            best = new if more else best
        cost, held, need = plan(best)
        assert cost < math.inf, g
        shape.update({k: (level[k], tuple(free[:held[k]]), cut(level[k], best[k])[1]) for k in g})
        for u in mine:
            count[id(u)] = min(held[k] for k in u.keys) if u.at == 6 else need[u.at, u.drop, want(u), tuple(sorted(u.keys))]
    return shape, {c.out: count[id(u)] for u in us for c in u.calls}


kind = lambda u: next("%s %d %d %d" % (c.ct.key, c.ct.e, u.at, u.drop) for c in u.calls if c.keys)
MARGIN = """A1 1 29 0 -6, K0 1 29 0 -8, K1 1 28 1 17, K2 1 27 1 17, K4 1 25 0 -3, K5 1 24 0 -3, K6 1 23 0 -3, K7 1 22 0 -3, K1 1 26 0 -8, K2 1 25 0 -8,
K3 1 24 0 -8, K2 1 24 0 -3, K3 1 23 0 -3, K9 1 19 0 13, L0 1 19 1 17, L2 4 18 0 11, L3 4 16 1 13, L3 4 16 0 11, L3 4 15 0 17, L5 4 13 1 13, L5 4 12 0 17,
L7 4 10 1 12, K1 1 28 0 -5, K2 1 27 0 -4, K3 1 26 0 -3, L1 1 18 0 -3, L1 1 17 0 15, L3 1 16 0 17, L8 1 12 0 5, M1 1 12 0 5, M2 1 12 0 4, M3 1 12 0 2,
M4 1 12 0 1, M5 1 12 0 1, M7 1 9 0 16, L7 4 14 0 17, L8 4 9 0 11, M1 4 9 0 11, M2 4 9 0 11, M3 4 9 0 10, M4 4 9 0 8, M5 4 9 0 7, M7 4 9 0 6, M7 4 10 0 17,
T1 4 7 0 15, T2 4 7 0 15, T3 4 7 0 -13, W 4 7 0 -14, U 4 7 1 13, S1 4 6 0 20, S2 4 6 0 12, S3 4 6 0 12, S4 4 6 0 12, S5 4 6 0 12, T1 4 6 0 12, U 4 6 0 12"""
MARGIN = {x.strip().rsplit(" ", 1)[0]: int(x.split()[-1]) for x in MARGIN.split(",")}
BOUNDS = 650, 2255000, 231800000


def want(u):
    """Bits by which the special and dropped primes exceed the largest digit times the count of digits. At level 6 the count is left out.
    A kind is the target, the power of pi, the level and the drop. Few bits serve where the value is large, as before a drop.
    The figures are chosen to keep the term on the errors of rows under about a twelfth of the bound."""
    return MARGIN.get(kind(u), 18)


class Program:
    def __init__(p, q=None, want=want):
        p.q = list(q or PRIMES)
        p.B = B = Build(p.q, ORDER)
        p.out, p.ends, p.F, p.H = block(B)
        p.shape, p.sp = shapes(B, want)
        rank = ORDER.index
        p.names = sorted(B.switch, key=lambda k: (rank(B.switch[k][2]), rank(B.switch[k][0])))

    def keys(p):
        j = lambda l: ",".join(map(str, l))
        return ["primes " + " ".join(map(str, p.q)), "chain 29", "bounds %d %d %d" % BOUNDS, "unit nonce %d" % p.F, "unit hot %d" % p.H] + \
               ["secret %s %s" % (k, "small" if k == "ok" else "large") for k in ORDER] + \
               ["row signing-key 0 under=ok lvl=6"] + ["row zero %d under=ok lvl=6" % i for i in range(3)] + \
               ["row lock %d under=ok lvl=6 sp=29,30" % i for i in range(20)] + \
               ["switch %s from=%s by=%s to=%s lvl=%d sp=%s digits=%s" % (k, *p.B.switch[k], p.shape[k][0], j(p.shape[k][1]), j(p.shape[k][2])) for k in p.names] + \
               ["row seed %d under=A0 lvl=29" % b for b in range(48)] + ["row sbar %d under=W lvl=8" % i for i in range(5)] + ["row gamma 0 under=U lvl=6"]

    def calls(p):
        line, j = lambda c: text(c, p.sp.get(c.out, 0), True), lambda l: " ".join(str(x.wire) for x in l)
        part = lambda n: [line(c) for c in p.B.calls if c.part == n]
        return front() + part("block") + ["outputs " + j(p.out)] + part("last") + ["strands %s %s" % (k, j(v)) for k, v in p.ends.items() if k[0] in "uh"] + \
            ["packed " + j(p.ends["packed"]), "load"] + part("load") + ["strands gamma " + j(p.ends["gamma"])]

    def text(p): return "\n".join(p.keys() + p.calls()) + "\n"
    def digest(p): return hashlib.sha3_512(p.text().encode()).hexdigest()

    def row_bytes(p, l, sp=(), n=N): return sum(-(-n * p.q[i].bit_length() // 8) for i in (*range(l), *sp))
    def switch_bytes(p): return sum(len(d) * p.row_bytes(l, sp) for l, sp, d in p.shape.values())
    def table_bytes(p):
        return 64 + 32 + 4 * p.row_bytes(6, n=SUB) + 20 * p.row_bytes(6, (29, 30), SUB) + p.switch_bytes() + 48 * p.row_bytes(29) + 5 * p.row_bytes(8) + p.row_bytes(6)


if __name__ == "__main__":
    import sys
    p = Program()
    open(sys.argv[1], "w").write(p.text())
    if sys.argv[2:]:
        open(sys.argv[2], "w").write("# The keys and rows of Graupel with no key cycle, in the order of the table. _acyclic_program.py writes this file and the calls.\n"
                                     "# The digest is SHA3-512 of the lines between primes and digest and of all calls, each with its line end.\n" +
                                     "\n".join(p.keys()) + "\ndigest %s\n" % p.digest())
