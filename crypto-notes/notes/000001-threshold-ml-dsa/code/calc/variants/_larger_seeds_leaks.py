"""Reads of records, keys and secrets in a window on pair keys.

All parties follow steps 1 to 7 on a written schedule, and the adversary sees every message. A corrupt party differs only in that the adversary has all its secrets. The base is given.
Pads, masks, values of coins, blinds and streams are linear forms over one prime field, and a seed opens if it follows by rank from what the adversary has. The weights u and gamma and the coins are numbers.
Hashes and ML-KEM are ideal. A key sigma follows from any f + 1 of its shares, and fewer show nothing. Signatures, trees and tags hide nothing and are left out.
"""
from _hash_seeds_parts import *

L = 2


class Window:
    """late maps a dealer to its set J, the parties that have not taken its dealing. Silent parties are late for all and send nothing. Other late parties of the base's dealers ask for pieces."""

    def __init__(w, n, N, base, late={}, silent=(), keys=None, name=0):
        f = (N - 1) // 3; w.n, w.N, w.f, w.T, w.all = n, N, f, 2 * f + 1, range(1, N + 1)
        on = [i for i in w.all if i not in silent]; J = {p: sorted(set(late.get(p, ())) | set(silent)) for p in on}
        assert len(base) == w.T and set(base) <= set(on) and all(len(J[p]) <= f and p not in J[p] for p in on)
        w.kem = keys or {i: n.pair("kem") for i in w.all}; w.lasting = {i: n.rng.bytes(32) for i in w.all}; w.fresh = {i: n.rng.bytes(32) for i in on}
        w.nu, w.mu = ({i: flow(32, kind, name, i, w.lasting[i], w.fresh[i]) for i in on} for kind in ("nu", "mu"))
        for i in on: n.rule((w.lasting[i], w.fresh[i]), w.nu[i]); n.rule((w.lasting[i], w.fresh[i]), w.mu[i])
        w.short = {(i, x): n.F(w.nu[i], "key", name, i, x) for i in on for x in range(L)}; w.record = {i: [w.nu[i], w.mu[i]] for i in on}
        Q, share = {}, {}  # Q[p][a] holds the points of dealer p at a: pads, values of coins and a blind, then masks and a blind
        for p in on:
            I = (J[p] + [j for j in w.all if j != p and j not in J[p]])[:f] if silent else [(p + k) % N + 1 for k in range(f)]
            own = [n.stream(w.short[p, x], 2, "pad", name, p, x) for x in range(L)]; c = list(n.stream(w.mu[p], N + 2, "values", name, p, I))
            sigma, flows = {}, {}
            for j in w.all:
                if j != p:
                    ct, k = n.encaps(w.kem[j][1], n.F(w.mu[p], "deal coins", name, p, I, j)); n.show(ct); sigma[j] = n.F(k, "pair", name, p, j, I, ct)
                    flows[j] = [list(n.stream(sigma[j], size, "stream", name, p, j, b)) for b, size in enumerate((L + N + 1, L + 1))]
                    if j not in J[p]: w.record[j].append(sigma[j])
            zero = [[a for a, _ in own] + c[:N + 1], [b for _, b in own] + c[N + 1:]]
            Q[p] = {a: [[through([(0, v)] + [(j, flows[j][b][s]) for j in I], a) for s, v in enumerate(zero[b])] for b in (0, 1)] for a in [0, *w.all]}
            n.show([x - y for j in flows if j not in I for b in (0, 1) for x, y in zip(flows[j][b], Q[p][j][b])])
            u = num("weight", name, p); n.show([Q[p][a][b][-1] + batch(Q[p][a][b][:-1], u) for a in [0, *I] for b in (0, 1)])
            for j in J[p]:
                for h in w.all:
                    share[p, h, j] = s = n.F(w.mu[p], "share", name, p, j, h)
                    if h != p: n.show(n.x(s, n.F(sigma[h], "spread pad", name, p, h, j)))
                    if h not in J[p]: w.record[h].append(s)
                for S in itertools.combinations(w.all, f + 1): n.rule([share[p, h, j] for h in S], sigma[j])
        for p in base:
            for j in set(J[p]) - set(silent):
                for h in set(on) - set(J[p]):
                    ct, k = n.encaps(w.kem[j][1], n.F(w.mu[h], "serve coins", name, h, j)); n.show([ct, n.x(share[p, h, j], n.F(k, "serve pad", name, h, j, p, ct))])
        for i in on:
            ready = [v for v in on if v != i and v not in J[i]]; delta, gamma = num("coin", name, i), num("gamma", name, i); lam = weights(base, i)
            n.show([sum((Q[p][a][0][L + i - 1] for p in base), Lin()) for a in range(f + 1)])
            both = lambda a: [Q[i][a][1][x] + Q[i][a][0][x] * delta for x in range(L)]
            offs = lambda a: [sum((Q[p][a][0][x] * t for p, t in zip(base, lam)), Lin()) - Q[i][a][0][x] for x in range(L)]
            n.show(both(0) + [batch(both(a) + ([] if i in base else offs(a)), gamma) for a in range(f + 1)])
            if i not in base: n.show([y for a in [0] + ready[:f] for y in offs(a)] + [batch([Lin()] * L + offs(a), gamma) for a in ready])
        w.seeds = [through([(p, Q[p][0][0][x]) for p in base]) for x in range(L)]

    def corrupt(w, S): return [x for i in S for x in (w.lasting[i], w.fresh[i], w.kem[i][0])]
    def records(w, S): return [x for i in S for x in w.record[i]]
    def marks(w, S): return [w.nu[i] for i in S]
    def kems(w, S): return [w.kem[i][0] for i in S]
    def secrets(w, S): return [x for i in S for x in (w.lasting[i], w.fresh[i])]
    def opens(w, read, control=False):
        """All seeds of the window follow with no vote. In a control, the seed of the first view follows once all short keys of the other views are out."""
        old = set(w.n.known); w.n.tell(*read, *(k for (i, x), k in w.short.items() if control and x))
        out = all(w.n.learns(s) for s in w.seeds[:1 if control else L]); w.n.known = old
        return out
    def count(w, kind, size, control=False, among=None):
        sets = list(itertools.combinations(among or w.all, size))
        return sum(w.opens(kind(w, S), control) for S in sets), len(sets)


def calm(n, N=7, **k): return Window(n, N, list(range(1, 2 * ((N - 1) // 3) + 2)), **k)
def every(kind, size, text, **k):
    """All sets of this size open a window among seven parties."""
    def run(n): a, b = calm(n, **k).count(kind, size); print("%s: %d of %d sets open" % (text, a, b)); return a == b
    return run
def some(kind, size, **k): return lambda n: calm(n, **k).count(kind, size, True)[0] > 0
def beside(marks, control):
    def run(n): w = calm(n); return (any if control else all)(w.opens(w.corrupt((1, 7)) + w.marks(S), control) for S in itertools.combinations(range(2, 7), marks))
    return run
def three_windows(size, control):
    """One listing serves a calm window, one with another base and late parties, and one with a silent party."""
    def run(n):
        v = calm(n); W = (v, Window(n, 7, [3, 4, 5, 6, 7], {p: (1, 2) for p in range(3, 8)}, keys=v.kem, name=1), calm(n, silent=(7,), keys=v.kem, name=2))
        if control: return any(w.count(Window.kems, size, True)[0] for w in W)
        got = [w.count(Window.kems, size) for w in W]; print("%d ML-KEM keys of 7, calm, two parties late, one party silent: %s sets open" % (size, ", ".join("%d of %d" % g for g in got))); return all(a == b for a, b in got)
    return run
def served(short):
    """Parties 1 to c are corrupt, the next f + 1 - c have known secrets, and the last f + 1 - c are late for each dealer of the base."""
    def run(n):
        out = []
        for N in (4, 7, 10):
            f = (N - 1) // 3
            for c in range(1, f + 1):
                w = calm(SeedNet(N), N, late={p: range(N - f + c, N + 1) for p in range(1, 2 * f + 2)}, name=c)
                out.append(w.opens(w.corrupt(range(1, c + 1)) + w.secrets(range(c + 1, f + 2 - short)), short))
        return any(out) if short else all(out)
    return run
def cycle(short, spread=True):
    """Parties 1 to 2f stand on a cycle, and the others have known secrets. The base holds 1 to f + 1 and all of the others but the last."""
    def run(n):
        out = []
        for N in (4, 7, 10):
            f = (N - 1) // 3; S = range(2 * f + 1, N + 1)
            w = Window(SeedNet(N), N, [*range(1, f + 2), *S[:-1]], {p: [(p + k) % (2 * f) + 1 for k in range(f)] for p in range(1, f + 2)} if spread else {})
            out += [w.opens(w.secrets(R), short or not spread) for R in itertools.combinations(S, f + 1 - short)]
        return any(out) if short or not spread else all(out)
    return run


LATE = {p: (6, 7) for p in range(1, 6)}
LIMITS = [
    ("f + 1 records open a calm window that is not closed (control: f records)", every(Window.records, 3, "3 records of 7, calm"), some(Window.records, 2)),
    ("f + 1 records of parties on time open a window with late parties (control: one or two of the records are those of late parties)",
     lambda n: calm(n, late=LATE).count(Window.records, 3, among=range(1, 6)) == (10, 10), lambda n: any(w.opens(w.records(S), True) for w in [calm(n, late=LATE)] for S in itertools.combinations(w.all, 3) if S[-1] > 5)),
    ("T marks open a window that was closed on all rows (control: T - 1 marks)", every(Window.marks, 5, "5 marks of 7"), some(Window.marks, 4)),
    ("f + 1 marks beside f corrupt parties open it (control: f marks)", beside(3, False), beside(2, True)),
    ("f + 1 ML-KEM keys open windows in which a party outside the base has rows (control: f keys)", three_windows(3, False), three_windows(2, True)),
    ("f + 2 ML-KEM keys open a window in which the f parties outside the base are silent (control: f + 1 keys)", every(Window.kems, 4, "4 ML-KEM keys of 7, two parties silent", silent=(6, 7)), some(Window.kems, 3, silent=(6, 7))),
    ("T secrets with their fresh bytes open a calm window (control: T - 1 secrets)", every(Window.secrets, 5, "5 secrets of 7, calm"), some(Window.secrets, 4)),
    ("f + 1 - c secrets beside c corrupt parties, with f + 1 - c late parties, at N = 4, 7, 10 and c = 1 to f (control: one secret fewer)", served(0), served(1)),
    ("f + 1 secrets with late parties on a cycle, at N = 4, 7, 10 (control: f secrets)", cycle(0), cycle(1)),
    ("the same (control: the same secrets in a calm window)", cycle(0), cycle(0, False)),
]
