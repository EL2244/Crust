"""A toy of proofs/seed-engine-packed.md: covers, slots on seeds, packed wires on dealt values, packed sums and hand-off.

Run:  python3 seed_packed_toy.py   (about two minutes)

Points lie in GF(32) = GF(2)[X]/(X^5 + X^2 + 1), but for one bundle in GF(256), and the check in GF(2^320). The name of a set or pair stands for its key. So secrecy is read by rank, and a guess
is ruled out if it moves the honest messages by a vector outside the span of the covers from sets with no cheater. Part 2 runs pieces from seeds, covers, pads, chain, folds and Verdict.
Part 3 runs 25 parties with 8 cheaters and five slots; its dealt points come from an ideal supply with chosen errors, and its echoes are ideal. Part 4 computes on values modulo q, with no batch
around them, and seed_packed_tags.py plays its last two moves as messages at full size.
Cheaters follow the code and the coordinator adds their lies. Each move runs under all rules, and some also run beside a twin with one rule dropped.
"""
import sys

from _seed_packed import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


pack = lambda pts, who: sum(pts[j] << 5 * u for u, j in enumerate(who))
narrow = lambda L, B: [{j: EM[1 << i][L.alpha(B, j)] for j in B} for i in range(5)]
span = lambda words, who: [pack({j: w.get(j, 0) for j in who}, who) for w in words]

print("1. Covers")
rng = random.Random(1)
BIG = Layout(25, 8, 5, (0, 1, 2, 3, 8))
TRI, good = BIG.triples()
print("   slots", BIG.a, "| points", BIG.x, "|", good, "of 2300 sets of three map onto the 15 bits")
print("   anchors, by points:", [tuple(BIG.x[j] for j in c) for c in TRI], "|", len(BIG.sets(TRI)), "keys")
misses = lambda sets, M, f: all(any(not m & c for c in sets) for m in (sum(1 << j for j in C) for C in combinations(range(M), f)))
bits = lambda sets: [sum(1 << j for j in c) for c in sets]
check("every set of 8 misses an anchor of three, and the wide words on each set of four have five bits", misses(bits(TRI), 25, 8) and {len(BIG.wide(B)) for B in BIG.sets(TRI)} == {5})
check("control: with one anchor left out some set of 8 meets all", not misses(bits(TRI[1:]), 25, 8))
moved = Layout(26, 8, 5, BIG.a)
moved.x, moved.M = moved.x[:1] + moved.x[2:], 25
moved.L = [[weight(a, x, moved.x) for a in moved.a] for x in moved.x]
stay = sum(map(moved.onto, TRI))
check("the test of rank: all 11 anchors pass on their points, and %d pass once one holder stands at a spare point" % stay, all(map(BIG.onto, TRI)) and stay < 11)
FOUR = [c for i in range(5) for c in combinations(range(i, 25, 5), 4)]
held = [sum(j in B for B in BIG.sets(FOUR)) for j in range(25)]
print("   five groups that take every fifth point:", [tuple(BIG.x[i::5]) for i in range(5)], "|", len(BIG.sets(FOUR)), "sets of five,", min(held), "to", max(held), "at a party")
split = lambda p: all(BIG.onto(c) for i in range(5) for c in combinations(sorted(p[i::5]), 4))
other = sum(split(rng.sample(range(25), 25)) for _ in range(40))
check("all 25 sets of four in these groups are anchors; of 40 random splits %d pass the test of rank" % other, all(map(BIG.onto, FOUR)) and other < 40)
check("every set of 8 misses an anchor of four", misses(bits(FOUR), 25, 8))
for L, cores, words, keep in [(Layout(7, 2, 3), None, narrow, 5), (Layout(13, 4, 5), None, narrow, 5), (Layout(25, 8, 7), None, narrow, 5), (BIG, TRI, Layout.wide, 3), (BIG, FOUR, Layout.wide, 3)]:
    cores, ok, short = cores or L.groups(L.k), True, 0
    for _ in range(20):
        H = sorted(rng.sample(range(L.M), L.M - rng.randint(0, L.f)))
        R = next(c for c in cores if set(c) <= set(H))
        W = [w for j in H if j not in R for w in words(L, tuple(sorted(R + (j,))))]
        A = rng.sample(H, len(H) - L.k)
        ok &= len(reduce(span(W, H))) == 5 * len(H) - keep * L.k and len(reduce(span(W, A))) == 5 * len(A)
        short += len(reduce(span(W, A + [next(j for j in H if j not in A)]))) < 5 * len(A) + 5
    check("M %d, f %d, %d slots: full span, and h - k messages are covered; one more is not in %d of 20" % (L.M, L.f, L.k, short), ok and (short == 20 or keep == 3))

EX, LG = [1], [0] * 256
for i in range(1, 510):
    EX.append(EX[-1] ^ (EX[-1] << 1) ^ (0x11b if EX[-1] & 128 else 0))
for i in range(255):
    LG[EX[i]] = i
m8 = lambda a, b: EX[LG[a] + LG[b]] if a and b else 0
p8 = lambda v: 0 if 0 in v else EX[sum(LG[t] for t in v) % 255]
w8 = lambda x, n, ns: m8(p8([x ^ m for m in ns if m != n]), EX[255 - LG[p8([n ^ m for m in ns if m != n])]])
a8, x8 = list(range(9)), list(range(9, 34))
keys8 = sorted({tuple(sorted(c + (j,))) for part in (range(0, 25, 2), range(1, 25, 2)) for c in combinations(part, 9) for j in range(25) if j not in c})
val8 = {(s, b): [rng.getrandbits(1) for _ in range(3)] for s in range(9) for b in range(8)}
pts8 = {p: [[xor(m8(w8(x, n, [a8[p[0]]] + x8[:8]), u) for n, u in zip([a8[p[0]]] + x8[:8], c)) for x in x8] for v in vs for c in [[v] + [rng.getrandbits(8) for _ in range(8)]]] for p, vs in val8.items()}
got = []
for slots in (a8, a8[:8]):
    cov = [0] * 25
    for B in keys8:
        w, out = stream(B, "cover", n=1)[0], [x8[l] for l in range(25) if l not in B]
        for j in B:
            cov[j] ^= m8(w, p8([x8[j] ^ t for t in slots + out]))
    msg = [cov[j] ^ xor(m8(w8(x8[j], a8[s], a8), m8(1 << b, m8(u[j], v[j]) ^ z[j])) for (s, b), (u, v, z) in pts8.items()) for j in range(25)]
    read = [xor(m8(w8(t, x, x8), m) for x, m in zip(x8, msg)) for t in a8]
    got.append(all(read[s] >> b & 1 == u & v ^ z for (s, b), (u, v, z) in val8.items()))
check("GF(256), nine slots, %d keys: 72 masked ANDs from one byte of each of 25 parties: %s; control, with words that miss a slot: %s" % (len(keys8), *got), got == [True, False])


class Seeds:
    """Part 2. Adds four bits of a dealer to four drawn bits at 5k places, with one claim across all slots."""

    def __init__(s, M, f, k, C, tag, drop=()):
        s.L, s.C, s.drop, s.rid, s.k, s.M, s.f = Layout(M, f, k), C, drop, chain("name", tag), k, M, f
        L = s.L
        s.U = list(combinations(range(M), f))
        s.phi = {U: [[EM[eprod(x ^ L.x[u] for u in U)][EI[eprod(a ^ L.x[u] for u in U)]] for x in L.x] for a in L.a] for U in s.U}
        cores = L.groups(k)
        s.B = L.sets([] if "cover" in drop else [c for c in cores if set(c) & set(C)] if "core" in drop else cores)
        s.g, s.pos = [s.rid] * M, [(t, b) for t in range(k) for b in range(5)]

    def bits(s, name, owner=None):
        pc = {U: stream(U, s.rid, name, n=5 * s.k) for U in s.U if owner not in U}
        return ([{p: xor(s.phi[U][p[0]][j] for U in pc if pc[U][i] & 1) for i, p in enumerate(s.pos)} for j in range(s.M)],
                {p: xor(v[i] & 1 for v in pc.values()) for i, p in enumerate(s.pos)})

    def whole(s, name, slot, owner=None):
        pc = {U: ks(U, s.rid, name, n=1)[0] for U in s.U if owner not in U}
        return [xor(ke(1 << i, xor(v for U, v in pc.items() if s.phi[U][slot][j] >> i & 1)) for i in range(5)) for j in range(s.M)], xor(pc.values())

    def cover(s, j, r): return xor(EM[es(B, "cover", r, s.g[j], n=1)[0]][s.L.alpha(B, j)] for B in s.B if j in B)
    def pad(s, j, who, *label): return xor(ks((min(j, l), max(j, l)), *label, n=1)[0] for l in who if l != j)

    def tell(s, r, reply, lie):
        out = [lie(r, j, reply) for j in range(s.M)]
        s.g = [chain(s.g[j], r, out[j]) for j in range(s.M)]
        return out

    def bundle(s, r, form, lie, mask=True):
        L, mu = s.L, s.bits(("mask", r))[0] if mask else [dict.fromkeys(s.pos, 0)] * s.M
        s.term = [xor(EM[L.lam[j][t]][EM[1 << b][form(j, (t, b)) ^ mu[j][t, b]]] for t, b in s.pos) for j in range(s.M)]
        s.msg = getattr(s, "msg", {})
        s.msg[r] = [s.term[j] ^ s.cover(j, r) for j in range(s.M)]
        v = L.slots(s.msg[r])
        e = s.tell(r, {(t, b): v[t] >> b & 1 for t, b in s.pos}, lie)
        return [{p: mu[j][p] ^ e[j][p] for p in s.pos} for j in range(s.M)], e

    def show(s, r, who, terms, lie):
        msg = [[terms(j)[i] ^ s.pad(j, who, "pad", r, s.g[j], i) for i in range(len(terms(j)))] for j in who]
        return s.tell(r, [xor(c) for c in zip(*msg)], lie)

    def run(s, lie=lambda r, j, e: e, false_claim=0, flat=False):
        L, M, k, pos = s.L, s.M, s.k, s.pos
        src, mk, b = [s.bits(("a", i), 0)[1] for i in range(4)], [s.bits(("in", i), 0) for i in range(4)], [s.bits(("b", i)) for i in range(4)]
        w = ks("public", s.rid, n=20 * k)
        cm, c0 = s.whole("claim", 0, 0), xor(w[4 * n + i] for n, p in enumerate(pos) for i in range(4) if src[i][p]) ^ false_claim
        sent = ([{p: src[i][p] ^ mk[i][1][p] for p in pos} for i in range(4)], c0 ^ cm[1])
        e = s.tell(1, sent, lie)
        alive = [j != 0 or e[0] == sent for j in range(M)]
        a = [[{p: mk[i][0][j][p] ^ e[j][0][i][p] for p in pos} for j in range(M)] for i in range(4)]
        cw, rows, c = [cm[0][j] ^ e[j][1] for j in range(M)], [], [dict.fromkeys(pos, 0)] * M
        for i in range(3):
            x, y, lin = ([{p: u[j][p] ^ v[j][p] for p in pos} for j in range(M)] for u, v in ((a[i], c), (b[i][0], c), (c, [dict.fromkeys(pos, 0)] * M)))
            c = s.bundle(2 + i, lambda j, p: EM[x[j][p]][y[j][p]] ^ lin[j][p], lie)[0]
            rows.append((x, y, [{p: lin[j][p] ^ c[j][p] for p in pos} for j in range(M)]))
        u = s.bits("u")
        s.W = [{p: a[3][j][p] ^ b[3][0][j][p] ^ c[j][p] for p in pos} for j in range(M)]
        top = s.bundle(5, lambda j, p: s.W[j][p] ^ u[0][j][p], lie, mask=False)[1]
        num = lambda v, p: sum(v[i][p] << i for i in range(4))
        s.true = {p: (num(src, p) + num([z[1] for z in b], p)) >> 3 & 1 for p in pos}
        s.held = {p: at(L.a[p[0]], L.x[:s.f + 1], [s.W[j][p] for j in range(s.f + 1)]) for p in pos}
        x0 = [s.whole("last" if "x0" in s.drop else ("last", t), t)[0] for t in range(k)]
        X, Y, Z, s.co = [], [], [], []
        for j in range(M):
            al, be = ks("coin", s.g[j], 0, n=5), ks("coin", s.g[j], 1, n=5 * k)
            wt = lambda r, p: 0 if ("row", r) in s.drop else kmul(al[r], be[p[1] if "slot weights" in s.drop else 5 * p[0] + p[1]])
            om = {(r, p): wt(r, p) for r in range(4) for p in pos}
            X.append([[ke(rows[r][0][j][t, i], om[r, (t, i)]) for r in range(3) for i in range(5)] + [x0[t][j]] for t in range(k)])
            Y.append([[UP[rows[r][1][j][t, i]] for r in range(3) for i in range(5)] + [0] for t in range(k)])
            Z.append([xor(ke(rows[r][2][j][t, i], om[r, (t, i)]) for r in range(3) for i in range(5)) ^ xor(ke(s.W[j][t, i] ^ u[0][j][t, i] ^ top[j][t, i], om[3, (t, i)]) for i in range(5))
                      ^ kmul(al[4], xor(ke(a[i][j][p], w[4 * n + i]) for n, p in enumerate(pos) if p[0] == t for i in range(4)) ^ (cw[j] if t == 0 else 0)) for t in range(k)])
            s.co.append([[om[r, (t, i)] for r in range(3) for i in range(5)] for t in range(k)])
        s.left = [[at(L.a[t], L.x[:s.f + 1], [rows[r][0][j][t, i] for j in range(s.f + 1)]) for r in range(3) for i in range(5)] for t in range(k)]
        if flat:      # no fold: one blind, held in all slots, tests the error at degree 3f
            err = [[xor(map(kmul, X[j][t], Y[j][t])) ^ Z[j][t] for t in range(k)] for j in range(M)]
            blind = lambda v: [s.whole(("blind", v, t) if "one blind" in s.drop else ("blind", v), t)[0] for t in range(k)]
            return sum(all(alive) and xor(xor(ke(L.L[j][t], kmul(bl[t][j], err[j][t])) for t in range(k)) ^ s.pad(j, range(M), "verdict", s.g[j], v) for j in range(M)) == 0
                       for v in range(M) if v not in s.C for bl in [blind(v)])
        panel, s.zeta = list(range(2 * s.f + 1)), []
        Lp = {j: [weight(t, L.x[j], [L.x[l] for l in panel]) for t in L.a] for j in panel}
        fold = lambda v, co, n: [xor(kmul(co[m], v[m * n + i]) if co[m] > 1 else co[m] * v[m * n + i] for m in range(4)) for i in range(n)]
        for level, n in enumerate((4, 1)):
            mu = [s.whole(("level", level, m), 0)[0] for m in range(1, 7)]
            G = {j: [xor(ke(Lp[j][t], xor(map(kmul, fold(X[j][t], small_basis(4, m), n), fold(Y[j][t], small_basis(4, m), n)))) for t in range(k)) ^ ke(Lp[j][0], mu[m - 1][j])
                     for m in range(1, 7)] for j in panel}
            e = s.show(6 + level, panel, lambda j: G[j], lie)
            memo = {}
            for j in range(M):
                z = ks("coin", s.g[j], 2, n=1)[0]
                l4, l7 = memo.setdefault(z, (basis(4, z), basis(7, z)))
                X[j], Y[j] = [fold(v, l4, n) for v in X[j]], [fold(v, l4, n) for v in Y[j]]
                Z[j] = [kmul(l7[0], v) for v in Z[j]]
                Z[j][0] ^= xor(kmul(l7[m] ^ (l7[0] if m < 4 else 0), mu[m - 1][j] ^ e[j][m - 1]) for m in range(1, 7))
            s.zeta.append(l4)
        few = list(range(s.f + 1))
        x = s.show(8, few, lambda j: [ke(weight(L.a[t], L.x[j], [L.x[l] for l in few]), X[j][t][0]) for t in range(k)], lie)
        s.x, passed = x[0], []
        for v in range(M):
            own, all_ = [s.whole(("blind", v, t), t)[0] for t in range(k)], [s.whole(("blind", v), t)[0] for t in range(k)]
            m = [xor(ke(L.L[j][t], kmul(own[t][j], X[j][t][0] ^ x[j][t]) ^ kmul(all_[t][j], kmul(x[j][t], Y[j][t][0]) ^ Z[j][t])) for t in range(k))
                 ^ s.pad(j, range(M), "verdict", s.g[j], v) for j in range(M)]
            passed += [v] * (all(alive) and xor(m) == 0 and v not in s.C)
        return len(passed)

    def guesses(s, n=20):
        """How many false guesses of the hidden factors of the first gates the messages of round 2 rule out."""
        H, L, out = [j for j in range(s.M) if j not in s.C], s.L, 0
        hid = [w for B in s.B if not set(B) & set(s.C) for w in narrow(L, B)]
        a, b, phi = s.bits(("a", 0), 0), s.bits(("b", 0)), s.phi[s.C]
        for _ in range(n):
            da, db = ({p: rng.getrandbits(1) for p in s.pos} for _ in range(2))
            dm = {p: (a[1][p] ^ da[p]) & (b[1][p] ^ db[p]) ^ a[1][p] & b[1][p] for p in s.pos}
            mk = s.bits(("in", 0), 0)
            pt = lambda j, p: mk[0][j][p] ^ a[1][p] ^ mk[1][p]
            d = {j: xor(EM[L.lam[j][t]][EM[1 << i][EM[pt(j, (t, i)) ^ da[t, i] * phi[t][j]][b[0][j][t, i] ^ db[t, i] * phi[t][j]] ^ EM[pt(j, (t, i))][b[0][j][t, i]] ^ dm[t, i] * phi[t][j]]]
                        for t, i in s.pos) for j in H}
            out += solve(span(hid, H), pack(d, H)) is None
        return out

    def step8(s, claimed, slack):
        """2f + 1 signers test a claimed top. Cheaters fit their values to the first honest ones."""
        L, S = s.L, sorted(s.C) + [j for j in range(s.M) if j not in s.C][:s.f + 1]
        chi = ks("coin", s.g[0], repr(claimed), n=5 * s.k)
        val = {j: xor(ke(EM[s.W[j][p] ^ claimed[p]][EI[L.x[j] ^ L.a[p[0]]]], chi[n]) for n, p in enumerate(s.pos)) for j in S}
        base = S[s.f:2 * s.f + slack]
        val.update({c: xor(ke(weight(L.x[c], L.x[j], [L.x[l] for l in base]), val[j]) for j in base) for c in s.C})
        return fits([L.x[j] for j in S], [val[j] for j in S], s.f - 1 + slack, ke, int.__xor__)


def flip(r, *places, to=None):
    return lambda rr, j, e: {p: v ^ (p in places) for p, v in e.items()} if rr == r and (to is None or j in to) else e


def shift(r, i): return lambda rr, j, e: [v ^ (n == i) for n, v in enumerate(e)] if rr == r else e


print("2. Slots on seeds")
for M, f, k in ((7, 2, 3), (13, 4, 5)):
    C = tuple(range(M - f, M))
    t = Seeds(M, f, k, C, "honest")
    n = t.run()
    check("M %d, f %d, %d slots: %d of %d honest pass, and the sums are true" % (M, f, k, n, M - f), n == M - f and t.held == t.true)
    t = Seeds(M, f, k, C, "flip")
    n = t.run(flip(4, (1, 2)))
    check("   a false carry: %d pass" % n, n == 0 and t.held != t.true)
C = (5, 6)
for name, lie, kw in (("a false open bit", flip(5, (2, 0)), {}), ("a false carry shown to one party", flip(3, (0, 0), to=[2]), {}), ("a false value of a level", shift(6, 3), {}),
                      ("a false x in one slot", shift(8, 1), {}), ("a false claim across slots", lambda r, j, e: e, dict(false_claim=9))):
    n = Seeds(7, 2, 3, C, name).run(lie, **kw)
    check("   %s: %d pass" % (name, n), n == 0)
for name, lie, drop in (("the row of a bundle", flip(4, (1, 2)), ("row", 2)), ("the slot in the weights", flip(4, (0, 2), (2, 2)), "slot weights")):
    t = Seeds(7, 2, 3, C, name, [drop])
    n, m = t.run(lie), Seeds(7, 2, 3, C, name).run(lie)
    check("without %s: %d pass with a false top; under all rules %d" % (name, n, m), n == 5 and t.held != t.true and m == 0)
for name, drop in (("covers", "cover"), ("an anchor among the honest", "core")):
    g = [Seeds(7, 2, 3, (0 + 5, 6) if drop == "cover" else (2, 3), name, d).guesses() for d in ([drop], [])]
    check("without %s: %d of 20 false guesses of hidden factors are ruled out; under all rules %d" % (name, *g), g[0] >= 18 and g[1] == 0)
family = {tuple(sorted(c + (j,))) for c in ((0, 1, 2), (3, 4, 5), (6, 7, 8)) for j in range(9) if j not in c}
got = []
for first in (1, 0):      # a family for nine holders, on eight preparers and on all nine
    t = Seeds(9 - first, 2, 3, (3 - first, 6 - first), "few")
    t.B = sorted(tuple(j - first for j in B) for B in family if min(B) >= first)
    got += [t.run(flat=True), t.held == t.true, t.guesses()]
check("without the test on M: eight preparers on a family for nine, %d pass, sums true %s, %d of 20 false guesses are ruled out; all nine: %d, %s, %d" % tuple(got),
      got[:2] == [6, True] and got[2] >= 18 and got[3:] == [7, True, 0])
L7, got = Layout(7, 2, 3), []
for slot in (1, 0):      # a count on values: a bit that is held in slot 0 is read in this slot, by a row that holds only if the value read is a bit
    read = lambda x, D, known: at(L7.a[slot], [L7.a[0], L7.x[D[0]], L7.x[D[1]]], [x, *known])
    share = [sum((read(0, D, (u, v)) < 2) != (read(1, D, (u, v)) < 2) for u in range(32) for v in range(32)) for D in combinations(range(7), 2)]
    got += [sum(n > 0 for n in share), max(share)]
check("without the slot of a carried wire: for %d of 21 pairs of cheaters the verdict shows the bit at %d of 1,024 known points; in its own slot for %d at %d" % tuple(got), got == [18, 128, 0, 0])
got = [Seeds(7, 2, 3, C, "flat", d).run(lie, flat=True) for lie, d in ((lambda r, j, e: e, []), (flip(4, (1, 2)), []), (flip(4, (1, 2)), [("row", 2)]), (lambda r, j, e: e, ["one blind"]))]
check("with no fold: %d pass on true replies, %d after a false carry, %d with its row left out, %d with a blind of its own in each slot" % tuple(got), got == [5, 0, 5, 0])


def rmul(a, b):
    w = [0] * 9
    for i in range(5):
        for j in range(5):
            w[i + j] += a[i] * b[j]
    for i in (8, 7, 6, 5):
        w[i - 3] -= w[i]
        w[i - 5] -= w[i]
    return tuple(v % 16 for v in w[:5])


def rprod(xs):
    o = (1, 0, 0, 0, 0)
    for v in xs:
        o = rmul(o, v)
    return o


lift, rsub = lambda e: tuple(e >> i & 1 for i in range(5)), lambda a, b: tuple((u - v) % 16 for u, v in zip(a, b))
rsum = lambda xs: tuple(sum(c) % 16 for c in zip(*xs))
rw = lambda x, node, nodes: rmul(rprod(rsub(lift(x), lift(m)) for m in nodes if m != node), rprod([rprod(rsub(lift(node), lift(m)) for m in nodes if m != node)] * 247))
L, got = Layout(7, 2, 3), []
val = {(s, b): rng.randrange(16) for s in range(3) for b in range(5)}
pts = {p: [rsum(rmul(rw(x, n, [L.a[p[0]]] + L.x[:2]), u) for n, u in zip([L.a[p[0]]] + L.x[:2], c)) for x in L.x]
       for p, v in val.items() for c in [[(v, 0, 0, 0, 0)] + [tuple(rng.randrange(16) for _ in range(5)) for _ in range(2)]]}
wB = {B: tuple(rng.randrange(16) for _ in range(5)) for B in L.sets(L.groups(3))}
for slots in (L.a, L.a[:2]):
    m = [rsum([rmul(rw(x, L.a[s], L.a), rmul(lift(1 << b), rsum([rmul(pts[s, b][j], pts[s, b][j]), pts[s, b][j]]))) for s, b in val]
              + [rmul(w, rprod([rsub(lift(x), lift(a)) for a in slots] + [rsub(lift(x), lift(L.x[l])) for l in range(7) if l not in B])) for B, w in wB.items() if j in B]) for j, x in enumerate(L.x)]
    got.append(all(rsum(rmul(rw(L.a[s], x, L.x), m[j]) for j, x in enumerate(L.x))[b] == (v * v + v) % 16 for (s, b), v in val.items()))
check("15 squares modulo 16 in one element from each party: %s; control, with words that miss a slot: %s" % tuple(got), got == [True, False])
got = []
for d in (["x0"], []):
    t = Seeds(7, 2, 3, C, "x0", d)
    t.run()
    co = [kmul(kmul(t.zeta[0][i // 4], t.zeta[1][i % 4]), t.co[0][s][i]) for s in (0, 1) for i in range(15)]
    got.append(solve(co, t.x[0] ^ t.x[1]) == sum(v << i for i, v in enumerate(t.left[0] + t.left[1])))
check("with one last mask for all slots, 30 hidden left factors are read: %s; under all rules: %s" % tuple(got), got == [True, False])
false = {p: v ^ (p == (1, 1)) for p, v in t.true.items()}
check("step 8 by one value: true top %s, false top %s; with degree f in place of f - 1 the false top gives %s" % (t.step8(t.true, 0), t.step8(false, 0), t.step8(false, 1)),
      t.step8(t.true, 0) and not t.step8(false, 0) and t.step8(false, 1))


class Dealt:
    """Part 3. Wires of 15 bits on polynomials of degree D = 12 among 25 parties."""

    def __init__(s, tag, drop=(), err=()):
        s.L, s.drop, s.err, s.rng, s.rid = BIG, drop, err, random.Random(tag), chain("name", tag)
        s.C, s.D, s.pos, s.all = list(range(17, 25)), 12, [(t, b) for t in range(5) for b in range(3)], []
        s.B = {B: (narrow(BIG, B) if "kernel" in drop else BIG.wide(B)) for B in BIG.sets(BIG.groups(5) if "kernel" in drop else TRI)}
        s.g = [s.rid] * 25

    def deal(s, name, kind, slot=0):
        """A source: (points, values, the degree that it should have, whether its slots should lie in the image)."""
        r, L, e = s.rng, s.L, lambda: s.rng.getrandbits(5)
        if kind == "wire":
            v = [r.getrandbits(3) for _ in range(5)]
            out = (L.poly(r, s.D, {t: IN[x] for t, x in enumerate(v)}, e, lambda a, b: EM[a][b], int.__xor__, 0), v, s.D, range(5))
        elif kind == "single":
            v = r.getrandbits(3)
            out = (L.poly(r, s.D if ("high", name) in s.err else L.f, {slot: IN[v]}, e, lambda a, b: EM[a][b], int.__xor__, 0), v, L.f, [slot])
        elif kind in ("whole", "level"):
            v = [r.getrandbits(320) for _ in range(5 if kind == "whole" else 1)]
            out = (L.poly(r, s.D if kind == "whole" else L.f, dict(enumerate(v)), lambda: r.getrandbits(320), ke, int.__xor__, 0), v, s.D if kind == "whole" else L.f, None)
        else:
            d = s.D - (kind == "low")
            out = (L.poly(r, d + (("high", name) in s.err), {}, lambda: tuple(r.getrandbits(320) for _ in range(5)), le, ladd, ZERO), None, d, None)
        if ("point", name) in s.err:
            out[0][3] = ladd(out[0][3], ONE) if kind == "low" else out[0][3] ^ 1
        s.all.append((kind, out))
        return out

    def cover(s, j, r): return xor(w[j] for B, ws in s.B.items() if j in B for n, w in enumerate(ws) if stream(B, "cover", r, s.g[j], n=1)[0] >> n & 1)
    def spread(s, j, e): return xor(EM[s.L.lam[j][t]][IN[e[t]]] for t in range(5))

    def tell(s, r, reply, lie):
        out = [lie(r, j, reply) for j in range(25)]
        s.g = [chain(s.g[j], r, out[j]) for j in range(25)]
        return out

    def element(s, r, form, mask, lie):
        msg = [form[j] ^ mask[j] ^ s.cover(j, r) for j in range(25)]
        return s.tell(r, [OUT[v] for v in s.L.slots(msg)], lie)

    def form_test(s):
        L, lift = s.L, lambda kind, v: (ltensor(1, v) if kind in ("wire", "single") else lk(v, EPS) if kind in ("whole", "level") else v)
        blind, al = s.deal("blind", "tensor")[0], ks("coin", s.g[0], "form", n=2 * len(s.all))
        y = []
        for j, x in enumerate(L.x):
            acc = blind[j]
            for n, (kind, (pts, _, d, _)) in enumerate(s.all[:-1]):
                acc = ladd(acc, lk(al[2 * n], lift(kind, pts[j])))
                if d < s.D and "raise" not in s.drop:
                    acc = ladd(acc, lk(al[2 * n + 1], le(eprod([x] * (s.D - d)), lift(kind, pts[j]))))
            y.append(acc)
        return fits(L.x[:17], y[:17], s.D, le, ladd)

    def run(s, lie=lambda r, j, e: e, false_claim=0):
        L, N, pos = s.L, range(25), s.pos
        a, b, mu = ([s.deal((n, i), "wire") for i in range(m)] for n, m in (("a", 4), ("b", 4), ("mu", 3)))
        um = [s.deal(("out", t), "single", t) for t in range(5)]
        mA, mB, mc = (s.deal(n, "whole") for n in "ABc")
        x0, y0, low = s.deal("x0", "tensor")[0], s.deal("y0", "tensor")[0], s.deal("low", "low")[0]
        lm = [[s.deal(("level", i, m), "level")[0] for m in range(n)] for i, n in enumerate((6, 2))]
        if not s.form_test():
            return "refused by the test of form"
        J, w, A, B = {p: s.rng.getrandbits(1) for p in pos}, ks("public", s.rid, n=15), ks("A", s.rid, n=5), ks("B", s.rid, n=5)
        A[0] = xor(w[n] for n, (t, i) in enumerate(pos) if a[0][1][t] >> i & 1) ^ false_claim      # slot 0 of A is a sum over bits in all slots
        cv = [kmul(A[t - 1], B[t - 1]) for t in range(5)]                                          # the product of slot t - 1 stands in slot t
        e = s.tell(1, [[u ^ v for u, v in zip(val, m[1])] for val, m in ((A, mA), (B, mB), (cv, mc))], lie)
        wA, wB, wc = ([m[0][j] ^ xor(ke(L.lam[j][t], e[j][n][t]) for t in range(5)) for j in N] for n, m in enumerate((mA, mB, mc)))
        e2 = s.element(2, [EM[a[0][0][j]][b[0][0][j]] for j in N], mu[0][0], lie)
        c1 = [mu[0][0][j] ^ s.spread(j, e2[j]) for j in N]
        x1, y1 = [a[1][0][j] ^ c1[j] for j in N], [b[1][0][j] ^ c1[j] for j in N]
        e3 = s.element(3, [EM[x1[j]][y1[j]] ^ c1[j] for j in N], mu[1][0], lie)
        c2 = [mu[1][0][j] ^ s.spread(j, e3[j]) for j in N]
        bit = lambda j, t, i: OUT[EM[L.L[j][t]][EM[a[2][0][j]][b[2][0][j]]]] >> i & J[t, i] ^ OUT[EM[L.L[j][t]][EM[a[2][0][j]][c2[j]] ^ mu[2][0][j]]] >> i & 1
        pads = lambda j: xor(int.from_bytes(stream((min(j, l), max(j, l)), "pad", 4, s.g[j], n=2), "little") for l in N if l != j)
        tot = xor(sum(bit(j, t, i) << 3 * t + i for t, i in pos) ^ pads(j) & 32767 for j in N)
        e4 = s.tell(4, [tot >> 3 * t & 7 for t in range(5)], lie)
        c3 = [mu[2][0][j] ^ s.spread(j, e4[j]) for j in N]
        W = [a[3][0][j] ^ b[3][0][j] ^ c3[j] for j in N]
        e5 = s.element(5, W, [xor(EM[L.lam[j][t]][um[t][0][j]] for t in range(5)) for j in N], lie)
        s.out = [[um[t][0][j] ^ IN[e5[j][t]] for j in N] for t in range(5)]
        v1 = [u & v for u, v in zip(a[0][1], b[0][1])]
        v2 = [(u ^ c) & (v ^ c) ^ c for u, v, c in zip(a[1][1], b[1][1], v1)]
        s.true = [a[3][1][t] ^ b[3][1][t] ^ a[2][1][t] & (b[2][1][t] & sum(J[t, i] << i for i in range(3)) ^ v2[t]) for t in range(5)]
        s.read = lambda who: [OUT[at(L.a[t], [L.x[j] for j in who], [s.out[t][j] for j in who])] for t in range(5)]
        if len(set(s.g[:17])) > 1:
            return "refused by the echo"
        al, be = ks("coin", s.g[0], 0, n=40), ks("coin", s.g[0], 1, n=25)
        om = lambda r, t, i: 0 if ("row", r) in s.drop else kmul(al[r], be[i if "slot weights" in s.drop else 5 * t + i])
        Om = lambda r, fac=lambda t, i: 1: [lsum(ltensor(om(r, t, i), THETA[i]) for i in range(3) if fac(t, i)) for t in range(5)]
        O = [Om(r) for r in range(4)]
        one = lambda t, v: [v if u == t else ZERO for u in range(5)]
        ep = lambda pts: [ltensor(1, v) for v in pts]
        kp = lambda pts: [lk(v, EPS) for v in pts]
        oc = [om(4, t, 0) for t in range(5)]
        prod = [(O[0], ep(a[0][0]), ep(b[0][0])), (O[1], ep(x1), ep(y1)), (Om(2, lambda t, i: J[t, i]), ep(a[2][0]), ep(b[2][0])), (O[2], ep(a[2][0]), ep(c2)),
                ([ltensor(k, 1) for k in oc], kp(wA), kp(wB))]
        lin = [(O[0], ep(c1)), (O[1], ep([u ^ v for u, v in zip(c1, c2)])), (O[2], ep(c3)), (O[3], ep(W))] + [(one(t, O[3][t]), ep(s.out[t])) for t in range(5)]
        lin += [([ltensor(oc[t - 1], 1) for t in range(5)], kp(wc)), (one(0, ltensor(al[5], 1)), kp(wA))]
        lin += [([lsum(ltensor(kmul(al[5], w[3 * t + i]), THETA[i]) for i in range(3)) for t in range(5)], ep(a[0][0]))]
        lin += [([lsum(ltensor(om(6 + n, t, i), OFF[i]) for i in range(2)) if t in src[3] else ZERO for t in range(5)], ep(src[0]))
                for n, src in enumerate(x for kind, x in s.all if x[3] is not None)]
        side = lambda M_, j: [lmul(lsum(le(M_[j][t], Q[t]) for t in range(5)), x[j]) for Q, x, _ in prod] + [
            lsum(lmul(lsum(le(M_[j][t], Q[t]) for t in range(5)), x[j]) for Q, x in lin), le(xor(M_[j]), x0[j]), ZERO]
        Xb, Xh = [side(L.L, j) for j in N], [side(L.lam, j) for j in N]
        Y, Z = [[y[j] for _, _, y in prod] + [ONE, ZERO, y0[j]] for j in N], [0] * 25
        fold = lambda v, co, n: [lsum(lk(co[m], v[m * n + i]) if co[m] > 1 else (v[m * n + i] if co[m] else ZERO) for m in range(len(co))) for i in range(n)]
        s.first, s.coins = Xh, []
        for level, (nb, n) in enumerate(((4, 2), (2, 1))):
            top = 2 * nb - 1
            G = [[trace(lsum(map(lmul, fold(Xb[j], small_basis(nb, m), n), fold(Y[j], small_basis(nb, m), n)))) ^ ke(L.L[j][0], lm[level][m - 1][j]) for m in range(1, top)] for j in N]
            e = s.tell(6 + level, [xor(c) for c in zip(*G)], lie)
            z = ks("coin", s.g[0], 2, n=1)[0]
            l4, l7 = basis(nb, z), basis(top, z)
            Xb, Xh, Y = ([fold(v[j], l4, n) for j in N] for v in (Xb, Xh, Y))
            Z = [kmul(l7[0], Z[j]) ^ xor(kmul(l7[m] ^ (l7[0] if m < nb else 0), lm[level][m - 1][j] ^ e[j][m - 1]) for m in range(1, top)) for j in N]
            s.coins.append(l4)
        if len(set(s.g[:17])) > 1:
            return "refused by the echo"
        s.listed = [Xh[j][0] if "low" in s.drop else ladd(Xh[j][0], le(L.zs[j], low[j])) for j in N]
        H = L.x[:17]
        ok = fits(L.x, s.listed, 16, le, ladd) and fits(L.x, [y[0] for y in Y], s.D, le, ladd) and fits(L.x, Z, L.f, ke, int.__xor__)
        val = lambda pts, t: lsum(le(weight(L.a[t], x, H), pts[j]) for j, x in enumerate(H))
        z = xor(ke(weight(0, x, H), Z[j]) for j, x in enumerate(H))
        return "pass" if ok and xor(trace(lmul(val(s.listed, t), val([y[0] for y in Y], t))) for t in range(5)) == z else "refused by the last lists"

    def guesses(s, n=20):
        H, L, out = list(range(17)), s.L, 0
        hid, nodes = [w for B, ws in s.B.items() if max(B) < 17 for w in ws], L.a + L.x[17:]
        a, b = s.deal("a", "wire"), s.deal("b", "wire")
        move = lambda d: [at(x, nodes, [IN[v] for v in d] + [0] * 8) for x in L.x]
        rows = span(hid, H)
        for _ in range(n):
            da, db = ([rng.getrandbits(3) for _ in range(5)] for _ in range(2))
            pa, pb, pm = move(da), move(db), move([(u ^ x) & (v ^ y) ^ u & v for u, v, x, y in zip(a[1], b[1], da, db)])
            out += solve(rows, pack({j: EM[a[0][j] ^ pa[j]][b[0][j] ^ pb[j]] ^ EM[a[0][j]][b[0][j]] ^ pm[j] for j in H}, H)) is None
        return out

    def tied(s):
        """A map that is zero on degree D, on the last list, against its value on the wires with no mask."""
        pts, co = s.L.x[:s.D + 2], [kmul(u, v) for u in s.coins[0] for v in s.coins[1]]
        top = lambda vals: lsum(le(EI[eprod(x ^ y for y in pts if y != x)], vals[j]) for j, x in enumerate(pts))
        return top(s.listed) == top([lsum(lk(co[i], s.first[j][i]) for i in range(6)) for j in range(len(pts))])


def lane(r, *places, to=None):
    return lambda rr, j, e: [v ^ sum(1 << i for t2, i in places if t2 == t) for t, v in enumerate(e)] if rr == r and (to is None or j in to) else e


print("3. Packed wires on dealt values")
t = Dealt("honest")
r = t.run()
check("25 parties, 8 cheaters, five slots: %s; two sets of nine read the true top" % r, r == "pass" and t.read(range(9)) == t.read(range(10, 19)) == t.true)
for name, lie, kw, err in (("a false reply by elements", lane(3, (2, 1)), {}, ()), ("a false reply by values", lane(4, (4, 0)), {}, ()), ("a false reply at the unpacking", lane(5, (1, 2)), {}, ()),
                           ("a false reply to one party", lane(2, (0, 0), to=[4]), {}, ()), ("a false claim across slots", lambda r, j, e: e, dict(false_claim=3), ()),
                           ("a false product of whole wires", lambda r, j, e: [e[0], e[1], [e[2][0] ^ 1] + e[2][1:]] if r == 1 else e, {}, ()),
                           ("a false value of a level", shift(7, 0), {}, ()), ("a false point of a mask", lambda r, j, e: e, {}, [("point", ("mu", 1))]),
                           ("a false point of the low mask", lambda r, j, e: e, {}, [("point", "low")]), ("a low mask of degree D", lambda r, j, e: e, {}, [("high", "low")])):
    r = Dealt(name, err=err).run(lie, **kw)
    check("   %s: %s" % (name, r), r != "pass")
for name, lie, drop, err in (("the row of a place", lane(4, (1, 2)), ("row", 2), ()), ("the slot in the weights", lane(4, (0, 2), (3, 2)), "slot weights", ()),
                             ("the raised entry in the test of form", lambda r, j, e: e, "raise", [("high", ("out", 2))])):
    t = Dealt(name, [drop], err)
    r, m = t.run(lie), Dealt(name, err=err).run(lie)
    wrong = sum(t.read(rng.sample(range(25), 9)) != t.true for _ in range(20))
    check("without %s: %s, and %d of 20 sets of nine read a false top; under all rules %s" % (name, r, wrong, m), r == "pass" and wrong >= 12 and m != "pass")
g = [Dealt("kernel", d).guesses() for d in (["kernel"], [])]
check("with covers that are zero on the slots: %d of 20 false guesses are ruled out; with wide covers %d" % tuple(g), g[0] >= 18 and g[1] == 0)
got = []
for d in (["low"], []):
    t = Dealt("low", d)
    t.run()
    got.append(t.tied())
check("without the low mask the last list gives a test on hidden wires: %s; under all rules: %s" % tuple(got), got == [True, False])


print("4. A packed sum modulo q, the hand-off and a tag")
Q, M, f, k, D = 8380417, 25, 8, 5, 12
X, A, S, C = list(range(1, 26)), [Q - t for t in range(k)], list(range(4, 21)), set(range(17, 25))


def lag(x, node, nodes):
    top = low = 1
    for m in nodes:
        if m != node:
            top, low = top * (x - m) % Q, low * (node - m) % Q
    return top * pow(low, -1, Q) % Q


thru = lambda nodes, vals, x: sum(lag(x, n, nodes) * v for n, v in zip(nodes, vals)) % Q
res = lambda *label: int.from_bytes(stream(*label, n=16), "little") % Q
packed = lambda slots: [thru(A + X[:f], slots + r, x) for r in [[rng.randrange(Q) for _ in range(f)]] for x in X]


def spread(J, v, zeros):
    """The points of dealer J's polynomial. The k - 1 parties after J are told theirs."""
    told = [(J + i) % M for i in range(k)]
    free = [j for j in range(M) if j not in told]
    vals = [0 if zeros else res((J, j), "spread") for j in free]
    return {j: thru(A + [X[l] for l in free], v + vals, X[j]) for j in range(M)}


dealers, seen = [0, 5, 16, 18, 20], []
v = {J: [rng.randrange(Q) for _ in range(k)] for J in dealers}
for zeros in (True, False):
    p = spread(16, v[16], zeros)
    rows = [[lag(X[j], a, A + [X[l] for l in range(M) if l not in (16, 17, 18, 19, 20)]) for a in A] for j in (17, 18, 19, 20)]
    seen.append(all(p[j] == sum(c * x for c, x in zip(row, v[16])) % Q for j, row in zip((17, 18, 19, 20), rows)))
check("with zeros at the free points four cheaters read four linear maps of a dealer's values: %s; with points from streams: %s" % tuple(seen), seen == [True, False])
R = packed([rng.randrange(Q) for _ in range(k)])
P = [spread(J, v[J], False) for J in dealers]
e = [thru(X, [(sum(p[j] for p in P) - R[j]) % Q for j in range(M)], a) for a in A]
x = [(R[j] + thru(A, e, X[j])) % Q for j in range(M)]
want = [sum(v[J][t] for J in dealers) % Q for t in range(k)]
check("the packed sum gives a wire of degree D with the dealers' sums in its slots", [thru(X[:D + 1], x[:D + 1], a) for a in A] == want == [thru(X[12:], x[12:], a) for a in A])
panel = list(range(D + 1))
delta = {j: (x[j] - sum(res((j, i), "hand") for i in S)) % Q for j in panel}
share = lambda i, t: sum(lag(A[t], X[j], X[:D + 1]) * res((j, i), "hand") for j in panel) % Q
opened = lambda t, d: (sum(share(i, t) for i in S) + sum(lag(A[t], X[j], X[:D + 1]) * d[j] for j in panel)) % Q
check("17 signers open each slot apart from additive shares", [opened(t, delta) for t in range(k)] == want)
key = [rng.randrange(Q) for _ in range(11)]
K11, zeta = [packed([c] * k) for c in key], [rng.randrange(Q) for _ in range(11)]
shown = [(sum(lag(A[2], X[j], X) * K11[c][j] * x[j] for j in range(M)) - zeta[c]) % Q for c in range(11)]
test = lambda val: all((shown[c] + zeta[c] - key[c] * val) % Q == 0 for c in range(11))
moved = opened(2, {**delta, 3: (delta[3] + 1) % Q})
check("a tag from a key with equal slots holds on the true value: %s, and on a value after a false hand-off: %s" % (test(opened(2, delta)), test(moved)), test(opened(2, delta)) and not test(moved) and moved != want[2])
streams, crew = lambda T: sum(res((0, i), "hand") for i in T), sorted(C)
d = lambda T: (x[0] - streams(T)) % Q
got = [(d(crew + [4]) + d(crew + [5]) - d(crew[1:] + [4, 5]) + streams(crew + crew[:1])) % Q == x[0], (d(crew + [4]) + streams(crew)) % Q == x[0]]
check("three hand-offs of one wire to three sets of f + 1 give its bare point: %s; one hand-off: %s" % tuple(got), got == [True, False])


def read_key(v_sends):
    """Eleven attempts. The tag and the opened values are given. The mask of the tag of v is handed off, and the coordinator adds what it is sent."""
    v, rows = S[0], []
    for att in range(11):
        W, mu = [rng.randrange(Q) for _ in range(11)], packed([rng.randrange(Q) for _ in range(k)])
        tau = (sum(a * b for a, b in zip(key, W)) - thru(X[:D + 1], mu[:D + 1], A[0])) % Q
        st = lambda j, i: res((j, i), "hand", att)
        part = lambda i: sum(lag(A[0], X[j], X[:D + 1]) * st(j, i) for j in panel)
        pad = lambda i: sum((1 if i < l else -1) * res((min(i, l), max(i, l)), "pad", att) for l in S if l != i)
        rest = sum(lag(A[0], X[j], X[:D + 1]) * (mu[j] - sum(st(j, i) for i in S)) for j in panel)
        rows.append(W + [(tau + rest + sum(part(i) + pad(i) for i in S if v_sends or i != v)) % Q])
    for c in range(11):
        rows[c] = [u * pow(rows[c][c], -1, Q) % Q for u in rows[c]]
        rows = [r if i == c else [(u - r[c] * z) % Q for u, z in zip(r, rows[c])] for i, r in enumerate(rows)]
    return [r[11] for r in rows] == key


got = [read_key(True), read_key(False)]
check("if v sends its share of the mask of its tag, eleven attempts give a tag key of eleven residues: %s; if it keeps it: %s" % tuple(got), got == [True, False])


def read_share(equal, n=8):
    """A cheater's tag key of n residues, with no key generation and no messages. Its product with the key is read in slot 1, and tags read slot 3."""
    s2, K1 = [rng.randrange(Q) for _ in range(n)], [rng.randrange(Q) for _ in range(n)]
    K3 = K1 if equal else [rng.randrange(Q) for _ in range(n)]
    held = [packed([a, a, b, a, a]) for a, b in zip(K1, K3)]
    one, three = ([thru(X[:D + 1], h[:D + 1], A[t]) for h in held] for t in (0, 2))
    rows = []
    for _ in range(n):
        xs, c = [rng.randrange(Q) for _ in range(n)], [rng.randrange(Q) for _ in range(n)]
        told = sum(three[i] * xs[i] - 16 * c[i] * one[i] * s2[i] for i in range(n))      # the sum toward the cheater
        known = sum(K3[i] * (xs[i] - 16 * c[i] * s2[i]) for i in range(n))              # its key on the opened values
        rows.append([16 * c[i] * (K3[i] - K1[i]) % Q for i in range(n)] + [(told - known) % Q])
    if not any(any(r) for r in rows):
        return False
    for c in range(n):
        rows[c] = [u * pow(rows[c][c], -1, Q) % Q for u in rows[c]]
        rows = [r if i == c else [(u - r[c] * z) % Q for u, z in zip(r, rows[c])] for i, r in enumerate(rows)]
    return [r[n] for r in rows] == s2


got = [read_share(False), read_share(True)]
check("with unequal slots in its tag key a cheater reads eight residues of the key from eight attempts, on values: %s; with equal slots: %s" % tuple(got), got == [True, False])
print("%d checks fail" % len(bad))
sys.exit(1 if bad else 0)
