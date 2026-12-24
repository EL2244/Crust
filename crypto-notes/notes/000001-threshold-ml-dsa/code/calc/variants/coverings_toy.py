"""A toy of proofs/seed-engine-coverings.md: seeds on a covering, a second family for the signers, and parts of a reply that some parties do not see.

Run:  python3 coverings_toy.py      (under a minute)

Parts 1 to 3 have nine holders, two corrupt, and seeds on the twelve lines of the affine plane of order three, so degree three and three slots. Five of the nine sign.
Points lie in GF(32) and the check in GF(2^320). Inputs, packed places under covers, parts, the chain, weights, folds, Open, Verdict and a release by blinds run on streams of keys.
The set-up is ideal: each key is a fixed string. There is no Join, link or tag, and no test on the profile: a bad family or part runs as it is.
All holders follow the code. The coordinator changes replies, from the sums that it has added and the digest. Stores reads hidden values from the keys of a set of holders and these sums only.
Part 4 runs one bundle among 25 holders on the family of 39,468 sets and a second family for 17 signers.
"""
import sys
from functools import cache
from itertools import permutations

import numpy as np

import _coverings as CV
from _seed_packed import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


M, f, d, k, S = 9, 2, 3, 3, (0, 1, 3, 4, 8)
LINES = sorted({tuple(sorted(3 * ((x + t * u) % 3) + (y + t * v) % 3 for t in range(3))) for x in range(3) for y in range(3) for u, v in ((0, 1), (1, 0), (1, 1), (1, 2))})
HELP = tuple(j for j in range(M) if j not in S)
LOW = [tuple(sorted(A + tuple(h for h in HELP if h != HELP[i % 4]))) for i, A in enumerate(combinations(S, f))]
L = Layout(M, f, k)
key = cache(lambda use, who: stream("key", use, who, n=32))
zero = lambda U, a, j: EM[eprod(L.x[j] ^ L.x[u] for u in U)][EI[eprod(a ^ L.x[u] for u in U)]]
holds = lambda fam: all(any(set(C) <= set(U) for U in fam) for C in combinations(range(M), f))
check("each pair lies on one of %d lines, in place of 36 pairs or 84 triples, and in one of the %d sets of the second family" % (len(LINES), len(LOW)), holds(LINES) and holds(LOW))


class Run:
    """Dealers enter a private bit at each position in round 1, and each of three rows of a code sums the bits of some dealers. Unless a code is given, three dealers have a row each.
    Rounds 2 and 3 form the majority of the rows and a product, and round 4 moves the result under a mask of the second family."""

    def __init__(s, tag, n=1, drop=(), lines=LINES, low=LOW, dealers=(0, 1, 3), code=((0,), (1,), (2,))):
        s.drop, s.rid, s.lines, s.low, s.dealers, s.code = drop, chain("name", tag), lines, low, dealers, code
        s.pos, s.g, s.B, s.alive, s.sums, s.om = [(i, t, b) for i in range(n) for t in range(k) for b in range(5)], [s.rid] * M, L.sets(L.groups(k)), [True] * M, {}, {}
        free = tuple(j for j in range(M) if j not in dealers)
        s.Z = {1: [dealers[1:2] + free[:2] if "U1" in drop else free[:3], free[3:6]]} | {r: [(0, 1, 5), (3, 4, 6), (2, 7, 8)] for r in (2, 3, 4)}

    def bits(s, name, owner=None, fam=None, among=None):
        """Points at all holders (or in the form of the signers), and values."""
        pc = [(U, stream(key("seed", U), s.rid, name, n=len(s.pos))) for U in fam or s.lines if owner not in U]
        cut = lambda U: U if among is None else tuple(u for u in U if u in among)
        return ([{p: xor(zero(cut(U), L.a[p[1]], j) for U, v in pc if v[i] & 1) for i, p in enumerate(s.pos)} for j in range(M)], {p: xor(v[i] & 1 for _, v in pc) for i, p in enumerate(s.pos)})

    def whole(s, name, t, owner=None, fam=None, among=None):
        pc = [(U, ks(key("seed", U), s.rid, name, n=1)[0]) for U in fam or s.lines if owner not in U]
        cut = lambda U: U if among is None else tuple(u for u in U if u in among)
        return [xor(ke(zero(cut(U), L.a[t], j), v) for U, v in pc) for j in range(M)], xor(v for _, v in pc)

    def pad(s, j, who, *label): return xor(ks(key("pair", (min(j, l), max(j, l))), *label, n=1)[0] for l in who if l != j)

    def tell(s, r, reply, lie):
        out = [lie(s, r, j, reply) for j in range(M)]
        s.g = [chain(s.g[j], r, out[j]) for j in range(M)]
        return out

    # A place is (bundle, slot, coordinate), and an input has the rank of its dealer in front. These four rules are public.
    def part(s, r, p): return (sum(p) - p[-2]) % len(s.Z[r])
    def hash(s, r, g, i, e): return chain("part", r, g, i, [v for p, v in e.items() if s.part(r, p) == i])
    def step(s, r, g, hashes): return chain(g, r, [] if "hashes" in s.drop else hashes)

    def weights(s, g):
        """A pair (a, b) of its own for each row, over all slots."""
        if g not in s.om:
            rows = [(r, p) for r in range(3) for p in s.pos]
            side = next(z for z in range(99) if z * z >= len(rows))
            al = ks("coin", g, 0, n=2 * side)
            s.om[g] = {row: kmul(al[n // side], al[side + n % side]) for n, row in enumerate(rows)}
        return s.om[g]

    def parts(s, r, reply, lie):
        """A member of Z_i gets the hash of part i, as the first party outside Z_i forms it. Gives what each party was told, and the points that the reply adds to a wire."""
        Z, told = s.Z[r], [lie(s, r, j, reply) for j in range(M)]
        by = lambda j, i: next(l for l in range(M) if l not in Z[i]) if j in Z[i] else j
        s.g = [s.step(r, s.g[j], [s.hash(r, s.g[by(j, i)], i, told[by(j, i)]) for i in range(len(Z))]) for j in range(M)]
        s.sums[r] = reply
        return told, lambda j, p, among=None: told[j][p] * zero([u for u in Z[s.part(r, p)] if among is None or u in among], L.a[p[-2]], j)

    def bundle(s, r, form, mu, lie):
        reply = {}
        for i in sorted({p[0] for p in s.pos}):
            msg = [xor(EM[L.lam[j][t]][EM[1 << b][form(j, (i, t, b)) ^ mu[j][i, t, b]]] for t in range(k) for b in range(5))
                   ^ xor(EM[es(key("cover", B), "cover", r, s.g[j], i, n=1)[0]][L.alpha(B, j)] for B in s.B if j in B) for j in range(M)]
            reply.update({(i, t, b): v >> b & 1 for t, v in enumerate(L.slots(msg)) for b in range(5)})
        add = s.parts(r, reply, lie)[1]
        return [{p: mu[j][p] ^ add(j, p) for p in s.pos} for j in range(M)], add

    def show(s, r, who, terms, lie):
        msg = [[v ^ s.pad(j, who, "pad", r, s.g[j], i) for i, v in enumerate(terms(j))] for j in who]
        return s.tell(r, [xor(c) for c in zip(*msg)], lie)

    def run(s, lie=lambda s, r, j, e: e):
        """Gives the number of holders that pass."""
        pos = s.pos
        own = [{p: v & 1 for p, v in zip(pos, stream(key("own", p0), s.rid, n=len(pos)))} for p0 in s.dealers]
        s.x = [{p: xor(own[q][p] for q in row) for p in pos} for row in s.code]
        mu = [s.bits(("in", p0), p0) for p0 in s.dealers]
        sent = {(q,) + p: own[q][p] ^ mu[q][1][p] for q in range(len(own)) for p in pos}
        told, add = s.parts(1, sent, lie)
        for q, p0 in enumerate(s.dealers):      # a dealer tests its list in each part that it sees
            s.alive[p0] = all(told[p0][p] == v for p, v in sent.items() if p[0] == q and p0 not in s.Z[1][s.part(1, p)])
        a, b, c = s.wires = [[{p: xor(mu[q][0][j][p] ^ add(j, (q,) + p) for q in row) for p in pos} for j in range(M)] for row in s.code]
        rows = []
        plus = lambda u, v: [{p: u[j][p] ^ v[j][p] for p in pos} for j in range(M)]
        u = s.bits("u", fam=s.low if "L1" in s.drop else None)
        m, _ = s.bundle(2, lambda j, p: EM[a[j][p] ^ c[j][p]][b[j][p] ^ c[j][p]] ^ c[j][p], s.bits(("mask", 2))[0], lie)
        rows.append((plus(a, c), plus(b, c), plus(c, m)))
        w, _ = s.bundle(3, lambda j, p: EM[m[j][p]][u[0][j][p]], s.bits(("mask", 3))[0], lie)
        rows.append((m, u[0], w))
        s.high = plus(w, plus(a, plus(b, c)))
        out, add = s.bundle(4, lambda j, p: s.high[j][p], s.bits(("mask", 4), fam=s.low)[0], lie)
        mine = s.bits(("mask", 4), fam=s.low, among=S)[0]
        s.W = {j: {p: mine[j][p] ^ add(j, p, S) for p in pos} for j in S}
        most = {p: sum(x[p] for x in s.x) >> 1 for p in pos}
        s.true = {2: most, 3: {p: most[p] & u[1][p] for p in pos}, 4: {p: most[p] & u[1][p] ^ xor(x[p] for x in s.x) for p in pos}}      # on plain bits, for the judges
        each = [[p for p in pos if p[1] == t] for t in range(k)]
        n, x0, X, Y, Zs = 2 * len(each[0]) + 1, [s.whole(("last", t), t)[0] for t in range(k)], [], [], []
        levels = next(z for z in range(1, 9) if 8 ** z >= n)
        size = next(z for z in range(2, 9) if z ** levels >= n)
        for j in range(M):
            om = s.weights(s.g[j])
            X.append([[ke(rows[r][0][j][p], om[r, p]) for r in range(2) for p in each[t]] + [x0[t][j]] + [0] * (size ** levels - n) for t in range(k)])
            Y.append([[UP[rows[r][1][j][p]] for r in range(2) for p in each[t]] + [0] * (size ** levels - n + 1) for t in range(k)])
            Zs.append([xor(ke(rows[r][2][j][p], om[r, p]) for r in range(2) for p in each[t]) ^ xor(ke(s.high[j][p] ^ out[j][p], om[2, p]) for p in each[t]) for t in range(k)])
        panel = list(range(2 * d + 1))
        Lp = {j: [weight(t, L.x[j], [L.x[l] for l in panel]) for t in L.a] for j in panel}
        fold = lambda v, co, n: [xor(kmul(co[m], v[m * n + i]) if co[m] > 1 and v[m * n + i] else co[m] * v[m * n + i] for m in range(size)) for i in range(n)]
        for level in range(levels):
            n = size ** (levels - 1 - level)
            mu = [s.whole(("level", level, m), 0)[0] for m in range(1, 2 * size - 1)]
            G = {j: [xor(ke(Lp[j][t], xor(map(kmul, fold(X[j][t], small_basis(size, m), n), fold(Y[j][t], small_basis(size, m), n)))) for t in range(k)) ^ ke(Lp[j][0], mu[m - 1][j])
                     for m in range(1, 2 * size - 1)] for j in panel}
            e, memo = s.show(5 + level, panel, lambda j: G[j], lie), {}
            for j in range(M):
                z = ks("coin", s.g[j], 2, n=1)[0]
                if z not in memo:
                    memo[z] = basis(size, z), basis(2 * size - 1, z)
                lo, hi = memo[z]
                X[j], Y[j] = [fold(v, lo, n) for v in X[j]], [fold(v, lo, n) for v in Y[j]]
                Zs[j] = [kmul(hi[0], v) for v in Zs[j]]
                Zs[j][0] ^= xor(kmul(hi[m] ^ (hi[0] if m < size else 0), mu[m - 1][j] ^ e[j][m - 1]) for m in range(1, 2 * size - 1))
        few = list(range(d + 1))
        x, passed = s.show(5 + levels, few, lambda j: [ke(weight(L.a[t], L.x[j], [L.x[l] for l in few]), X[j][t][0]) for t in range(k)], lie), 0
        for v in range(M):      # a party that has stopped sends nothing, so each sum lacks its pad
            own, all_ = [s.whole(("blind", v, t), t)[0] for t in range(k)], [s.whole(("blind", v), t)[0] for t in range(k)]
            m = [xor(ke(L.L[j][t], kmul(own[t][j], X[j][t][0] ^ x[j][t]) ^ kmul(all_[t][j], kmul(x[j][t], Y[j][t][0]) ^ Zs[j][t])) for t in range(k)) ^ s.pad(j, range(M), "verdict", s.g[j], v) for j in range(M) if s.alive[j]]
            passed += s.alive[v] and xor(m) == 0
        return passed

    def held(s):
        """Whether the points of the signers lie on polynomials of degree f, and their values."""
        at_ = lambda p, who: at(L.a[p[1]], [L.x[j] for j in who], [s.W[j][p] for j in who])
        return all(len({at_(p, who) for who in combinations(S, f + 1)}) == 1 for p in s.pos), {p: at_(p, S[:f + 1]) for p in s.pos}

    def false(s): return sum(v != s.true[4][p] for p, v in s.held()[1].items())

    def shifted(s, q):
        """The positions at which the wire of a row does not hold the bits of its dealers."""
        return sum(at(L.a[p[1]], L.x[:d + 1], [s.wires[q][j][p] for j in range(d + 1)]) != s.x[q][p] for p in s.pos)

    def release(s, claim, high=False):
        """Keys of f + 1 keepers, each plus a blind times the tested wire, summed over the five signers. Gives the keys that open."""
        view, fam, among, wire = chain(s.g[0], claim), None if high else s.low, None if high else S, s.high if high else s.W
        chi, got = dict(zip(s.pos, ks("chi", view, n=len(s.pos)))), 0
        for i in S[:f + 1]:
            lock, blind = s.whole(("key", view, i), 0, i, fam, among), [s.whole(("release", view, i), t, None, fam, among)[0] for t in range(k)]
            wt = lambda t, j: weight(L.a[t], L.x[j], [L.x[l] for l in S])
            got += lock[1] == xor(ke(wt(0, j), lock[0][j]) ^ xor(ke(wt(t, j), kmul(blind[t][j], xor(ke(wire[j][p] ^ claim[p], chi[p]) for p in s.pos if p[1] == t))) for t in range(k))
                                  ^ s.pad(j, S, "release", view, i) for j in S)
        return got


class Stores:
    """What a set C of holders reads with the coordinator: it adds the pieces of all seeds that it holds to the sum that the coordinator saw."""

    def __init__(s, x, C, more=()):
        s.rid, s.pos, s.lines, s.low, s.dealers, s.sums = x.rid, x.pos, x.lines, x.low, x.dealers, x.sums
        s.seed, s.own = {U: key("seed", U) for U in [*x.lines, *x.low, *more] if set(C) - set(U)}, {j: key("own", j) for j in C}

    def mask(s, name, fam, owner=None):
        pc = [stream(s.seed[U], s.rid, name, n=len(s.pos)) for U in fam if U in s.seed and owner not in U]
        return {p: xor(v[i] & 1 for v in pc) for i, p in enumerate(s.pos)}

    def kept(s, r): return {p: v ^ s.sums[r][p] for p, v in s.mask(("mask", r), s.low if r == 4 else s.lines).items()}

    def entered(s, q):
        p0 = s.dealers[q]
        if p0 in s.own:
            return {p: v & 1 for p, v in zip(s.pos, stream(s.own[p0], s.rid, n=len(s.pos)))}
        return {p: v ^ s.sums[1][(q,) + p] for p, v in s.mask(("in", p0), s.lines, p0).items()}

    def owned(s, name, fam, owner): return xor(ks(s.seed[U], s.rid, name, n=1)[0] for U in fam if U in s.seed and owner not in U)


flip = lambda r, places, to=None: lambda s, rr, j, e: {p: v ^ (p in places) for p, v in e.items()} if rr == r and (to is None or j in to) else e
print("1. Honest runs, lies and degrees")
x = Run("a"); n = x.run(); fit, val = x.held()
check("all nine pass, the signers' points fit degree two, and the values are true", n == M and fit and val == x.true[4])
wrong = dict(val); wrong[0, 1, 2] ^= 1
check("three keys open on the true values among five signers, and %d on a false one" % x.release(wrong), x.release(val) == 3 and x.release(wrong) == 0)
check("control: on wires and blinds of degree three, %d keys open on the true values" % x.release(val, True), x.release(val, True) == 0)
for name, lie in (("a false reply to a gate", flip(2, [(0, 0, 0)])), ("a false reply to the move", flip(4, [(0, 2, 3)])), ("a part that is split among those who see it", flip(4, [(0, 2, 3)], (2, 3))),
                  ("a split input", flip(1, [(1, 0, 0, 0)], (3,)))):
    check("nobody passes after " + name, Run("b").run(lie) == 0)
check("control: a source of the second family as a factor fails an honest run", Run("c", drop=("L1",)).run() == 0)
check("control: so do sets of six in the second family", Run("c", low=[tuple(sorted(set(V) | set(HELP))) for V in LOW]).run() == 0)

print("2. Rules on unseen parts")
unseen, seen = [(1, 0, t, b) for t in range(k) for b in (1, 3)], [(1, 0, 0, 0)]      # places of holder 1 in parts 0 and 1
x = Run("d", drop=("U1",)); n = x.run(flip(1, unseen))
check("without (U1), holder 1 gets only the hash of part 0: %d pass, with %d of its inputs shifted and %d false outputs" % (n, x.shifted(1), x.false()), n == M and x.shifted(1) == len(unseen) and x.false() > 0)
check("control: a shift in part 1, which it sees: %d pass" % (n := Run("d", drop=("U1",)).run(flip(1, seen))), n == 0)
n, m = Run("d").run(flip(1, unseen)), Run("d").run(flip(1, unseen, [j for j in range(M) if j != 1]))
check("under the rule %d pass after the same shift, and %d if holder 1 alone is told its true list" % (n, m), n == m == 0)


def ahead(s, r, j, e, memo={}):
    """In round 4 the coordinator forms the weights from the digest that the true reply gives, and flips places whose weights add to zero."""
    if r != 4:
        return e
    if s not in memo:
        om, n = s.weights(s.step(4, s.g[j], [s.hash(4, s.g[j], i, e) for i in range(len(s.Z[4]))])), len(s.pos)
        row = next(v for h, v in reduce((om[2, p] << n) | 1 << i for i, p in enumerate(s.pos)).items() if h <= n)
        memo[s] = {p for i, p in enumerate(s.pos) if row >> i & 1}
    return {p: v ^ (p in memo[s]) for p, v in e.items()}


x = Run("e", 23, ("hashes",)); n = x.run(ahead)
check("no hashes of parts in the chain: the weights are known ahead, and %d pass with %d false outputs of %d" % (n, x.false(), len(x.pos)), n == M and x.false() > 0)
x = Run("e", 23); n = x.run(ahead)
check("under the rule the same move changes the weights: %d pass after %d false replies" % (n, x.false()), n == 0 and x.false() > 0)

print("3. What cheaters read from their seeds and the sums")
pairs, triples = list(combinations(range(M), f)), list(combinations(range(M), f + 1))
hits = lambda got, true: sum(got[p] == true[p] for p in true)
gates = lambda x, C: sum(hits(Stores(x, C).kept(r), x.true[r]) for r in (2, 3))
inputs = lambda x, C: min(hits(Stores(x, C).entered(q), x.x[q]) for q in range(3))
moved = lambda x, C: hits(Stores(x, C).kept(4), x.true[4])
full = Run("f", 4); n, P = full.run(), len(full.pos)
x = Run("f", 4, lines=LINES[:-1]); m = x.run(); who = [C for C in pairs if gates(x, C) == 2 * P and inputs(x, C) == P]
check("one line left out: %d pass, and %d pairs read all %d gates and %d inputs, those on this line" % (m, len(who), 2 * P, 3 * P), m == M and not holds(x.lines) and who == list(combinations(LINES[-1], f)))
check("under the rule %d pass, and the same sums give a pair at most %d of %d" % (n, best := max(gates(full, C) for C in pairs), 2 * P), n == M and best < 1.5 * P)
x = Run("f", 4, lines=LINES + LINES[-1:]); m = x.run(); who = [C for C in pairs if gates(x, C) == 2 * P and inputs(x, C) == P]
check("one line twice, so that its pieces cancel: %d pass, and %d pairs read all %d gates and %d inputs, those on this line" % (m, len(who), 2 * P, 3 * P), m == M and holds(x.lines) and who == list(combinations(LINES[-1], f)))
x = Run("f", 4, dealers=LINES[0]); m = x.run(); who = [C for C in pairs if inputs(x, C) == P]
check("three dealers on a line: %d pass, and %d pairs read all %d inputs, those on this line" % (m, len(who), 3 * P), m == M and who == list(combinations(LINES[0], f)))
check("under the rule they lie on no line, and each pair gets at most %d of %d inputs of one dealer" % (best := max(inputs(full, C) for C in pairs), P), best < 0.75 * P)
CODE = ((0, 4, 5), (1, 3, 5), (2, 3, 4))      # each sum of rows has three or four of the six dealers, so the rank stays without any two
short = lambda D: [U for U in LINES if len(reduce(sum(1 << i for i, row in enumerate(CODE) if q in row) for q in range(6) if D[q] not in U)) < 3]      # members that are not good
def sums(x, C):
    got = [Stores(x, C).entered(q) for q in range(6)]
    return {rows: hits({p: xor(got[q][p] for i in rows for q in CODE[i]) for p in x.pos}, {p: xor(x.x[i][p] for i in rows) for p in x.pos}) for n in (1, 2, 3) for rows in combinations(range(3), n)}
x = Run("f", 4, dealers=next(D for D in permutations(range(M), 6) if short(D) == [D[:3]]), code=CODE); m = x.run(); got = {C: sums(x, C) for C in pairs}
who, best = [C for C in pairs if got[C][0, 1, 2] == P], max(v for C in pairs for rows, v in got[C].items() if len(rows) < 3 or v < P)
check("a code on six dealers, with one member that is not good: %d pass, %d pairs read the sum of all three rows at all %d places, those in this member, and all other reads of a sum get at most %d" % (m, len(who), P, best),
      m == M and who == list(combinations(x.dealers[:3], f)) and best < 0.75 * P)
x = Run("f", 4, dealers=next(D for D in permutations(range(M), 6) if not short(D)), code=CODE); m = x.run()
check("under the rule all members are good: %d pass, and a pair gets at most %d of %d of each of the seven sums" % (m, best := max(max(sums(x, C).values()) for C in pairs), P), m == M and best < 0.75 * P)
x = Run("f", 4, low=LOW[1:]); m = x.run(); who = [C for C in pairs if moved(x, C) == P]
check("one set of the second family left out: %d pass, and %d pair reads all %d moved values" % (m, len(who), P), m == M and not holds(x.low) and who == [S[:f]])
check("under the rule a pair gets at most %d of %d" % (best := max(moved(full, C) for C in pairs), P), best < 0.75 * P)
x = Run("f", 4, low=LOW[:1] + LOW); m = x.run(); who = [C for C in pairs if moved(x, C) == P]
check("one set of the second family twice: %d pass, and %d pair reads all %d moved bits" % (m, len(who), P), m == M and holds(x.low) and who == [S[:f]])
MORE = sorted({tuple(sorted(turn[j] for j in U)) for U in LINES for turn in (range(M), (0, 1, 3, 2, 4, 6, 5, 8, 7), (0, 3, 5, 1, 2, 7, 8, 4, 6))})
apart = lambda fam: all(set.intersection(*[set(U) for U in fam if set(C) <= set(U)]) == set(C) for C in pairs)
read = lambda fam: sum(Stores(full, C, MORE).owned(("tag key", v), fam, v) == full.whole(("tag key", v), 0, v, fam)[1] for C in pairs for v in range(M) if v not in C)
check("a key known to one honest holder: %d of 252 pairs and owners read it on the lines, which do not separate" % (n := read(LINES)), n == 36 and not apart(LINES))
check("under the rule %d do, on %d sets that separate" % (n := read(MORE), len(MORE)), n == 0 and apart(MORE))
who = [C for C in triples if gates(full, C) == 2 * P and inputs(full, C) == P]
check("three stores, one more than the bound: %d of %d triples read all gates and inputs, those on no line" % (len(who), len(triples)), who == [C for C in triples if C not in LINES])
x = Run("h", 4); n = x.run(flip(4, [(0, 2, 3)])); who = [C for C in triples if moved(x, C) == P]
check("after a move that %d pass, %d triples read all moved values: those in no set of the second family, among them all %d of signers, %d of these on a line"
      % (n, len(who), len(among := [C for C in who if set(C) <= set(S)]), len(set(among) & set(LINES))), n == 0 and who == [C for C in triples if not any(set(C) <= set(V) for V in LOW)] and len(among) == 10)

print("4. One bundle among 25, with 8 corrupt, degree ten and five slots")
big = Layout(25, 8, 5)
EX = [1]
for _ in range(30):
    EX.append(EM[EX[-1]][2])
LG, EX, EMn = np.array([0] + [EX.index(e) for e in range(1, 32)]), np.array(EX), np.array(EM)
xs = np.array(big.x)


def points(fam, name, zeros=None):
    """One bit for each slot and coordinate: points at all holders, and values."""
    B = CV.members(fam if zeros is None else zeros)
    pc = np.array([np.frombuffer(stream(key("seed", int(U)), name, n=25), np.uint8) & 1 for U in fam]).reshape(-1, 5, 5)
    cut = B.astype(np.int64)
    top, out = cut @ LG[xs[:, None] ^ xs[None]], np.zeros((25, 5, 5), np.int64)
    for t in range(5):
        phi = np.where(B, 0, EX[(top - (cut @ LG[xs ^ big.a[t]])[:, None]) % 31])
        for i in range(5):
            out[:, t] |= ((phi >> i & 1).T @ pc[:, t] & 1) << i
    return out, pc.sum(0) & 1


def signers(V):
    """The set V_S: the signers in V, filled up to eight."""
    V = int(V) & (1 << 17) - 1
    return V | CV.mask([j for j in range(17) if not V >> j & 1][:8 - V.bit_count()])


U, V = CV.family(1), CV.second(17, 14)
(a, av), (b, bv), (mu, _), (mine, _) = points(U, "a"), points(U, "b"), points(V, "m"), points(V, "m", np.array([signers(v) for v in V]))
keys = big.sets(big.groups(5))
msg = [xor(EM[big.lam[j][t]][EM[1 << i][EMn[a[j, t, i], b[j, t, i]] ^ mu[j, t, i]]] for t in range(5) for i in range(5)) ^ xor(EM[es(key("cover", B), "cover", n=1)[0]][big.alpha(B, j)] for B in keys if j in B) for j in range(25)]
e = big.slots(msg)
val = lambda who: [[at(big.a[t], [big.x[j] for j in who], [int(mine[j, t, i]) ^ (e[t] >> i & 1) for j in who]) for i in range(5)] for t in range(5)]
check("%d and %d seeds, %d keys for covers: five bits from each party give 25 products, which two sets of nine signers read alike" % (len(U), len(V), len(keys)), val(range(9)) == val(range(8, 17)) == (av & bv).tolist())
check("control: eight signers do not", val(range(8)) != (av & bv).tolist())
sys.exit(1 if bad else 0)
