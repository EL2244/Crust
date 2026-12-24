# Exhaustive check, over all layouts of small rings into lists of size N (N stands for 1,024), that every ring link
# the border rule accepts is forced (union-find over link endpoints); dead words are free.
import itertools, sys


class UF(dict):
    def f(s, a):
        while s.setdefault(a, a) != a:
            a = s[a]
        return a

    def u(s, a, b):
        s[s.f(a)] = s.f(b)


def comps(C, N):
    if C <= N:
        yield [(0, C)]
        return
    for m in range(2 ** (C - 1)):
        c = [0] + [g for g in range(1, C) if m >> (g - 1) & 1] + [C]
        p = list(zip(c, c[1:]))
        if all(t - s <= N for s, t in p):
            yield p


DEAD = [[(0, 1)], [(0, 2)], [(1, 2)], [(1, 3)], [(0, 2), (1, 2)], [(1, 9), (2, 9)], [(2, 3)], [(0, 9)]]


def layouts(runs, N):
    for perm in itertools.permutations(range(len(runs))):
        for m in range(2 ** (len(runs) - 1)):
            L = [[]]
            for k, i in enumerate(perm):
                if k and m >> (k - 1) & 1:
                    L.append([])
                L[-1] += runs[i]
            if all(len(x) <= N and any(o for o, _, _ in x) for x in L) and L == sorted(L):
                yield L


def pieces(x):
    i = 0
    while i < len(x):
        j = i
        while j + 1 < len(x) and x[j + 1][0] == x[i][0] and x[j + 1][1] == x[j][1] + 1:
            j += 1
        yield i, j
        i = j + 1


# rd: 'rule' is the border rule; 'no-placement-test' omits the test that split pieces sit at the ends of a list;
# 'closing-by-carry' closes a ring iff its first group lies in the same list (an equivalent rule); 'first-end-open'
# (control) leaves the first end of a list open.
def test(L, Cs, N, rd):
    u = UF()
    for n, x in enumerate(L):
        B = lambda i: ('B', x[i][0], x[i][1]) if x[i][0] else ('dB', n, i)
        P = lambda i: ('P', x[i][0], x[i][1]) if x[i][0] else ('dP', n, i)
        b2 = None
        off = set()
        for i, j in pieces(x):
            o, g, C = x[i]
            e = x[j][1]
            if not o:
                continue
            if C <= N and (g or e < C - 1):
                return None
            if rd != 'no-placement-test' and ((g and i) or (e < C - 1 and j < len(x) - 1)):
                return None
            if g == 0 and e < C - 1:
                b2 = ('B', o, C - 1)
            if g and e == C - 1:
                off.add(j)
        b1 = x[0][1] > 0
        carry = None
        used = 0
        for i, (o, g, C) in enumerate(x):
            if g == 0:
                carry = P(i)
            elif i == 0:
                if o:
                    u.u(P(0), ('B', o, g - 1))
            else:
                u.u(P(i), B(i - 1))
            if g == C - 1:
                byx = carry is not None
                if rd == 'first-end-open':
                    on = not (b1 and not used)
                    used = 1
                elif rd == 'closing-by-carry':
                    on = byx
                else:
                    on = (i not in off) if o else False
                if o and rd == 'rule':
                    assert on == byx
                if on and carry is not None:
                    u.u(carry, B(i))
        if b2 and carry is not None:
            u.u(carry, b2)
    return all(u.f(('P', o, g)) == u.f(('B', o, (g - 1) % C)) for o, C in Cs for g in range(C))


for rd in ('no-placement-test', 'rule', 'closing-by-carry', 'first-end-open'):
    n = bad = 0
    ex = None
    for N in (2, 3, 4):
        for C1, C2 in itertools.product(range(1, 7), (0, 1, 2, N + 1)):
            for p1 in comps(C1, N):
                for p2 in (comps(C2, N) if C2 else [[]]):
                    for d in [()] + [(a,) for a in DEAD] + list(itertools.combinations(DEAD, 2)):
                        runs = (
                            [[(1, g, C1) for g in range(s, t)] for s, t in p1]
                            + [[(2, g, C2) for g in range(s, t)] for s, t in p2]
                            + [[(0, g, C) for g, C in a] for a in d]
                        )
                        if len(runs) > 5:
                            continue
                        for L in layouts(runs, N):
                            r = test(L, [(1, C1)] + ([(2, C2)] if C2 else []), N, rd)
                            if r is None:
                                continue
                            n += 1
                            if not r:
                                bad += 1
                                ex = ex or (N, L)
    print(rd, 'accepted', n, 'with a free ring link', bad, ex, flush=True)
