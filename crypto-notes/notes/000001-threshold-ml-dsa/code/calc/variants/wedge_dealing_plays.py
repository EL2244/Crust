"""Plays for section 3 of proofs/wedge-dealing.md: the set-up of keys for sets, and batches that deal on them.

Run:  python3 wedge_dealing_plays.py   (under a minute)

Parties make the steps send, take keys, echo and store of Table A and the steps list, take and test of degree of Table B, on numbers
modulo q. They deal by steps 1 to 3 of section 1, with minors as determinants. Left out: the tests on terms, tasks and nonces, compare and draw.
Pair keys, names of runs, the coin and the echo at the commit point are ideal, SHAKE256 stands for PRF, MAC and hash, and a sharing holds
one secret at the point 0. The file prints no steps for disclosure or refresh. For disclosure the toy takes those of majority Moulin
(specs/moulin-majority.md, sections 9 and 10): End brings all run keys of a party that has not committed, two unequal run keys make a dispute
pair, and over f pairs name a cheater. A refresh is a second set-up, on new pair keys and with the first keys erased.
The adversary holds the cheaters and, where a line says so, the relay. It reads messages and the cheaters' keys, and a judge compares with
what honest parties hold. A move on a rule runs with the rule dropped and under all rules. A limit holds under all rules, and stands beside
a case that lacks its premise.
"""
import functools
import hashlib
import random
import sys
from collections import Counter
from itertools import combinations

q = 8380417
F = lambda *x: hashlib.shake_256(repr(x).encode()).digest(32)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))


def weight(points, i, x):
    top = low = 1
    for j in points:
        if j != i:
            top, low = top * (x - j) % q, low * (i - j) % q
    return top * pow(low, -1, q) % q


def at(values, x): return sum(v * weight(values, i, x) for i, v in values.items()) % q
def fits(values, e): return all(at(dict(list(values.items())[:e + 1]), i) == v for i, v in values.items())
def det(rows): return sum((-1)**k * x * det([r[:k] + r[k + 1:] for r in rows[1:]]) for k, x in enumerate(rows[0])) % q if rows else 1


def by_turn(G, N):
    """An even rule: turn the set around the circle of holders to its least form. Its first two members are maker and next."""
    i = min(range(len(G)), key=lambda i: [(G[(i + k) % len(G)] - G[i]) % N for k in range(len(G))])
    return G[i], G[(i + 1) % len(G)]


def by_sum(G, N):
    """Another rule, nearly even: the sum of the numbers gives the place of the maker."""
    return G[sum(G) % len(G)], G[(sum(G) + 1) % len(G)]


class Wedge:
    """The public tables of one dealer. Party p has the point p."""

    def __init__(w, parties, dealer, e, g):
        w.dealer, w.e, w.rec = dealer, e, [p for p in parties if p != dealer]
        s = len(w.rec) - e - 1
        w.U, rest = w.rec[:s], w.rec[s:]
        w.h = {p: [int(p == u) if p in w.U else -weight(rest, p, u) % q for u in w.U] for p in w.rec}
        w.sets, w.polys, w.listed = list(combinations(w.rec, g - 1)), list(combinations(range(s), g - 2)), list(combinations(range(s), g - 1))
        w.minor = functools.cache(lambda B, J: det([[w.h[p][i] for p in B] for i in J]))

    def value(w, run, B, index): return int.from_bytes(F(run.get(tuple(sorted(B + (w.dealer,)))), w.U, w.dealer, w.rec, w.e, q, index), "little") % q

    def list(w, run, index):
        values = {B: w.value(run, B, index) for B in w.sets}
        return {K: sum(x * w.minor(B, K) for B, x in values.items()) % q for K in w.listed}

    def point(w, p, run, index, D):
        """Steps 1 and 3 at receiver p: its points of all polynomials of the deal."""
        out, values = {}, {B: w.value(run, B, index) for B in w.sets if p in B}
        for J in w.polys:
            out[J] = sum((-1)**B.index(p) * x * w.minor(tuple(v for v in B if v != p), J) for B, x in values.items())
            if p in w.U and (i := w.U.index(p)) not in J:
                K = tuple(sorted(J + (i,)))
                out[J] -= (-1)**K.index(i) * D[K]
            out[J] %= q
        return out

    def through(w, run, index, D, parties, x):
        """The values at x of the polynomials through the points of these receivers."""
        points = {p: w.point(p, run, index, D) for p in parties}
        return {J: at({p: v[J] for p, v in points.items()}, x) for J in w.polys}

    def lift(w, deals, differences): return [x | {w.polys[0]: (x[w.polys[0]] + d) % q} for x, d in zip(deals, differences)]


wedge = functools.cache(Wedge)


class Party:
    def __init__(s, net, me, pair):
        s.net, s.me, s.pair, s.keys, s.kept, s.batch, s.failed = net, me, pair, None, {}, None, []

    def keeps(s, rule): return rule not in s.net.drop

    def send(s, run):
        s.run, s.taken, out = run, {}, {}
        for G in s.net.sets:
            maker, after = s.net.rule(G, s.net.N)
            if s.me in (maker, after):
                s.taken[G] = F(s.pair[maker + after - s.me], "key", run, G)
                out |= {(G, v): xor(s.taken[G], F(s.pair[v], "send", run, G, maker, v)) for v in G if s.me == maker and v not in (maker, after)}
        return out

    def mac(s, sender, receiver, keys):
        both = [F("h", k, s.run, G) for G, k in sorted(keys.items()) if sender in G and receiver in G]
        return F(s.pair[sender + receiver - s.me], "echo", s.run, sender, receiver, F(both))

    def echo(s, sent):
        for (G, v), x in sent.items():
            maker = s.net.rule(G, s.net.N)[0]
            s.taken[G] = xor(x, F(s.pair[maker], "send", s.run, G, maker, s.me))
        return {v: s.mac(s.me, v, s.taken) for v in s.pair}

    def store(s, macs):
        s.failed = [v for v in s.pair if macs[v] != s.mac(v, s.me, s.taken)]
        s.keys = None if s.failed and s.keeps("echo") else s.taken

    def refresh(s, pair):
        s.kept = {} if s.keeps("erasure") else s.keys
        s.pair, s.keys, s.batch = pair if s.keeps("new pair keys") else s.pair, None, None

    def index(s, k): return k if s.keeps("the index of a deal") else 0

    def deal(s, name, parties, e, matters, chosen):
        """Three deals, of which the last gives the blind. The first polynomial of a deal takes a chosen value by a listed difference.
        The task says whether the dealers' values matter."""
        run, w = {G: F(k, "run", G, name) for G, k in s.keys.items()}, wedge(parties, s.me, e, s.net.g)
        lists = [w.list(run, s.index(k)) for k in range(3)]
        value = lambda x: [w.through(run, s.index(k), lists[k], w.rec[:e + 1], x) for k in range(3)]
        drawn = value(0)
        lists.append([(x - y[w.polys[0]]) % q for x, y in zip(chosen, drawn)] + [0] if chosen else [0] * 3)
        s.batch = dict(name=name, parties=parties, e=e, matters=matters, run=run, committed=False,
                       secrets=w.lift(drawn, lists[3]), points={s.me: w.lift(value(s.me), lists[3])})
        return lists

    def vouch(s, sender, receiver, read): return F(s.pair[sender + receiver - s.me], "read", s.batch["name"], sender, receiver, read)

    def take(s, dealer, lists, mac):
        b = s.batch
        if b["matters"] and s.keeps("the dealer's MAC") and mac != s.vouch(dealer, s.me, lists):
            return False
        w = wedge(b["parties"], dealer, b["e"], s.net.g)
        b["points"][dealer] = w.lift([w.point(s.me, b["run"], s.index(k), lists[k]) for k in range(3)], lists[3])
        return True

    def combination(s, coin):
        """Its entry in the test of degree. The blind sums the first polynomials of all third deals."""
        points = [s.batch["points"][d] for d in sorted(s.batch["points"])]
        values = [x for deals in points for deal in deals[:2] for _, x in sorted(deal.items())]
        return (sum(min(deals[2].items())[1] for deals in points) + sum(x * pow(coin, k, q) for k, x in enumerate(values, 1))) % q

    def commit(s):
        if s.batch:
            s.batch["committed"], s.batch["run"] = True, None
        return bool(s.batch)

    def end(s):
        if s.batch and not s.batch["committed"]:
            run, s.batch = s.batch["run"], None
            return run

    def share(s, secret, passed):
        """It lists a lasting secret less the secret of its first polynomial. The field passed is the ideal echo: all have committed."""
        if s.batch and (passed or not s.keeps("a secret waits for the commit point")):
            return (secret - min(s.batch["secrets"][0].items())[1]) % q


class Net:
    def __init__(n, seed, N, f, g, cheaters, drop=(), rule=by_turn):
        n.rng, n.N, n.f, n.g, n.C, n.drop, n.rule = random.Random(seed), N, f, g, cheaters, drop, rule
        n.all, n.sets = tuple(range(1, N + 1)), list(combinations(range(1, N + 1), g))
        n.honest = [p for p in n.all if p not in cheaters]
        n.P = {p: Party(n, p, pair) for p, pair in n.pair_keys().items()}

    def pair_keys(n):
        keys = {G: n.rng.randbytes(32) for G in combinations(n.all, 2)}
        return {p: {v: keys[min(p, v), max(p, v)] for v in n.all if v != p} for p in n.all}

    def set_up(n, victim=None):
        """With a victim, each cheater parts it from the other members of each set that the cheater makes."""
        n.run, n.split, n.wire = n.rng.randbytes(32), {}, {}
        for p in n.all:
            n.wire |= n.P[p].send(n.run)
        for G in n.sets:
            maker, after = n.rule(G, n.N)
            if maker in n.C and victim in G:
                true, false = n.P[maker].taken[G], n.rng.randbytes(32)
                n.split[G] = {v: false if (v == victim) != (victim == after) else true for v in G}
                n.wire |= {(G, v): xor(n.split[G][v], F(n.P[maker].pair[v], "send", n.run, G, maker, v)) for v in G if v not in (maker, after)}
                n.P[maker].taken[G] = n.split[G][maker]
        macs = {p: n.P[p].echo({k: x for k, x in n.wire.items() if k[1] == p}) for p in n.all}
        for c in n.C:  # A cheater knows each key that it shares with v, as v holds it.
            macs[c] = {v: n.P[c].mac(c, v, n.P[c].taken | {G: x[v] for G, x in n.split.items() if v in G}) for v in n.P[c].pair}
            n.P[c].keys = n.P[c].taken
        for p in n.honest:
            n.P[p].store({v: macs[v][p] for v in n.all if v != p})
        return all(n.P[p].keys for p in n.all)

    def batch(n, alter=lambda d, p, lists: lists, matters=False, chosen=None, strip=False):
        """All deal at degree f. The function alter is the relay, or a cheater who deals. The relay may strip the MAC of what it alters."""
        name, done = n.rng.randbytes(32), True
        lists = {d: n.P[d].deal(name, n.all, n.f, matters, chosen) for d in n.all}
        for d in n.all:
            for p in (p for p in n.all if p != d):
                read = alter(d, p, lists[d])
                mac = n.P[d].vouch(d, p, read if d in n.C else lists[d])
                done &= n.P[p].take(d, read, None if strip and read != lists[d] else mac)
        return dict(name=name, lists=lists, done=done, secrets={d: n.P[d].batch["secrets"] for d in n.all})

    def degree(n, lie=0):
        """The test of degree. Cheaters list last, on the polynomial through honest entries, or off it by lie."""
        coin = n.rng.randrange(q)
        entries = {p: n.P[p].combination(coin) for p in n.honest}
        return fits(entries | {c: (at(dict(list(entries.items())[:n.f + 1]), c) + lie) % q for c in n.C}, n.f)

    def wedge(n, d): return wedge(n.all, d, n.f, n.g)
    def held(n, d, k, J): return {p: n.P[p].batch["points"][d][k][J] for p in n.honest}


def run_keys(name, *keys): return {G: F(k, "run", G, name) for x in keys for G, k in x.items()}
def unequal(n): return [G for G in n.sets if len({n.P[p].keys[G] for p in G if p in n.honest and n.P[p].keys}) > 1]
def named(n, pairs): return sorted(p for p, k in Counter(x for pair in pairs for x in pair).items() if k > n.f)


def amounts(n, b, d, p, k):
    """The adversary's count of how far the points of receiver p lie off the polynomials of dealer d, from the keys of the sets that it split."""
    w = n.wedge(d)
    own, other = (w.point(p, run_keys(b["name"], {G: x[v] for G, x in n.split.items() if p in G and d in G}), k, dict.fromkeys(w.listed, 0)) for v in (p, d))
    return {J: (own[J] - other[J]) % q for J in w.polys}


def moved(n):
    """Two batches. The judge takes each point of an honest receiver less its point on the honest dealer's polynomial.
    The result counts the points that move, if each moves by the adversary's amount and the test of degree refuses both batches."""
    count = 0
    for _ in range(2):
        b = n.batch()
        for d, p, k in ((d, p, k) for d in n.honest for p in n.honest if p != d for k in range(3)):
            true, by = n.wedge(d).point(p, n.P[d].batch["run"], k, b["lists"][d][k]), amounts(n, b, d, p, k)
            off = {J: (x - true[J]) % q for J, x in n.P[p].batch["points"][d][k].items()}
            if off != by:
                return 0
            count += sum(map(bool, off.values()))
        if n.degree():
            return 0
    return count


def values_moved(n):
    """A batch in which all share the value 7 under their MACs. The result counts the honest dealers whose value moves by the adversary's amount,
    if all take their points and the test of degree passes."""
    b = n.batch(matters=True, chosen=[7, 7])
    if not b["done"] or not n.degree():
        return 0
    by = lambda d, J: at({p: amounts(n, b, d, p, 0)[J] if p != d else 0 for p in n.honest}, 0)
    return sum((at(n.held(d, 0, J), 0) - 7) % q == by(d, J) != 0 for d in n.honest for J in n.wedge(d).polys[:1])


def disputes(n, false_for=None):
    """An honest coordinator sends End after a failed test of degree, which a cheater forces by a false entry. Cheaters disclose the run keys
    on which they dealt, or false ones for the sets that hold this party. The result lists the dispute pairs."""
    n.batch()
    assert not n.degree(1)
    shown = {p: n.P[p].end() for p in n.all}
    shown |= {c: {G: F("false", G) if false_for in G else k for G, k in shown[c].items()} for c in n.C}
    return sorted({(a, b) for G in n.sets for a, b in combinations(G, 2) if shown[a][G] != shown[b][G]})


def worst(N, g, rule, count):
    """The most pairs into which this many cheaters can put one honest party, with the cheaters and the party."""
    near = {}
    for G in combinations(range(1, N + 1), g):
        for v in G:
            near.setdefault((rule(G, N)[0], v), set()).update(G)
    reach = lambda C, v: len(set().union(C, *(near.get((c, v), ()) for c in C)) - {v})
    return max((reach(C, v), [-c for c in C], -v) for C in combinations(range(1, N + 1), count) for v in range(1, N + 1) if v not in C)


def keys_from(n, run, wire, pair):
    """The keys of sets that these pair keys give beside a recorded set-up. Where they give none, a padded key stands as the guess."""
    out = {}
    for G in n.sets:
        a, b = n.rule(G, n.N)
        sent = [xor(wire[G, v], F(pair[a, v], "send", run, G, a, v)) for v in G if (G, v) in wire and (a, v) in pair]
        out[G] = F(pair[a, b], "key", run, G) if (a, b) in pair else next(iter(sent + [x for (H, _), x in wire.items() if H == G]), None)
    return out


def pairs_of(n, parties): return {k: x for p in parties for v, x in n.P[p].pair.items() for k in ((p, v), (v, p))}


def reads(n, b, dealers, run, parties=(2, 5, 6, 7)):
    """How many secrets of these dealers do the run keys give, through the points of these parties?"""
    return sum(x == b["secrets"][d][k][J] for d in dealers for k in range(3) for J, x in n.wedge(d).through(run, k, b["lists"][d][k], parties, 0).items())


def late(drop, refresh):
    """Parties 5 to 7 cheat. After a batch, and perhaps a refresh, party 2 falls. The result counts the secrets of dealer 1 in that batch that show."""
    n = Net(3, 7, 3, 3, [5, 6, 7], drop)
    n.set_up()
    b, run, wire, old = n.batch(), n.run, n.wire, [n.P[c].keys for c in n.C]
    if refresh:
        for p, pair in n.pair_keys().items():
            n.P[p].refresh(pair)
        n.set_up()
    tries = (n.P[2].keys, n.P[2].kept, keys_from(n, run, wire, pairs_of(n, [2])))
    return max(reads(n, b, [1], run_keys(b["name"], keys, *old)) for keys in tries)


def lasting(drop, first):
    """Dealer 1 shares a lasting secret. The relay asks for the difference and sends End to honest party 2, in the order that first names."""
    n = Net(2, 7, 3, 3, [5, 6, 7], drop)
    n.set_up()
    b, secret = n.batch(matters=True), 1234
    passed = lambda: all([n.P[p].commit() for p in n.honest])
    if first == "End":
        shown = n.P[2].end()
        told = n.P[1].share(secret, passed())
    else:
        told = n.P[1].share(secret, first == "commit" and passed())
        shown = n.P[2].end()
    w, run = n.wedge(1), run_keys(b["name"], *(n.P[c].keys for c in n.C)) | (shown or {})
    return told is not None and (told + w.through(run, 0, b["lists"][1][0], [2, 5, 6, 7], 0)[w.polys[0]]) % q == secret


def twice(drop):
    """All share two values. The relay subtracts the listed differences of honest dealer 1."""
    n = Net(5, 7, 3, 3, [5, 6, 7], drop)
    n.set_up()
    told = n.batch(matters=True, chosen=[500, 123])["lists"][1][3]
    return (told[0] - told[1]) % q == 500 - 123


def shifted(N, f, g, dealer, drop=(), matters=False, two=False, outside=False, strip=False):
    """An honest party of U reads one coordinate of the dealer's first list with an error, on the chosen value if the values matter. With two set,
    a second party of U gets the error that puts both on a polynomial through zeros at all other honest parties. With outside set, an honest party
    outside U reads the first difference with an error. The move works if all take their points, the test of degree passes, and the secret
    on the honest points moves by the amount that the adversary computes."""
    n = Net(1, N, f, g, list(range(N - f + 1, N + 1)), drop)
    n.set_up()
    w = n.wedge(dealer)
    J = w.polys[0 if matters else -1]
    targets = [p for p in n.honest if p not in w.U][:1] if outside else [p for i, p in enumerate(w.U) if i not in J][:1 + two]
    error = {p: int(p == targets[0]) for p in n.honest if p not in targets[1:]}

    def alter(d, p, lists):
        if d != dealer or p not in targets:
            return lists
        if outside:
            return lists[:3] + [[lists[3][0] + 1] + lists[3][1:]]
        K = tuple(sorted(J + (w.U.index(p),)))
        return [lists[0] | {K: (lists[0][K] - (-1)**K.index(w.U.index(p)) * at(error, p)) % q}] + lists[1:]
    b = n.batch(alter, matters, [7, 7] * matters, strip)
    return b["done"] and n.degree() and (at(n.held(dealer, 0, J), 0) - b["secrets"][dealer][0][J]) % q == at(error, 0) != 0


def two_values(N, f, g, step):
    """All share one value twice. The last party cheats, and lists its second difference plus step to all, under its MAC."""
    n = Net(1, N, f, g, [N])
    n.set_up()
    b = n.batch(lambda d, p, lists: lists[:3] + [[lists[3][0], lists[3][1] + step, 0]] if d == N else lists, True, [7, 7])
    return b["done"] and n.degree() and len({at(n.held(N, k, n.wedge(N).polys[0]), 0) for k in (0, 1)}) == 2


bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([name] * (not holds))


SIZES = ((7, 3, 3), (9, 4, 3), (9, 4, 4))
print("1. Honest runs: all store, all points fit, chosen values stand at 0, and the test of degree passes")
for N, f, g in SIZES:
    n = Net(0, N, f, g, [])
    makers = [Counter(rule(G, N)[0] for G in n.sets).values() for rule in (by_turn, by_sum)]
    good = n.set_up() and (b := n.batch(matters=True, chosen=[7, 8]))["done"] and n.degree()
    good = good and all(fits(n.held(d, k, J) | {0: x}, f) for d in n.all for k in range(3) for J, x in b["secrets"][d][k].items())
    good = good and all(min(b["secrets"][d][k].items())[1] == 7 + k for d in n.all for k in (0, 1))
    check(f"N {N}, f {f}, g {g}: a party makes {min(makers[0])} to {max(makers[0])} keys with roles by turn, and {min(makers[1])} to {max(makers[1])} by sum", good)

print("\n2. The set-up beside cheaters who part one honest party from the others, at the places where they reach most pairs")
for N, f, g, count in [x + (1,) for x in SIZES] + [(25, 12, 3, 1), (25, 12, 3, 2)]:
    for rule in (by_turn, by_sum)[count - 1:]:
        most, C, victim = worst(N, g, rule, count)
        C, victim = [-c for c in C], -victim
        n = Net(0, N, f, g, C, ["echo"], rule)
        stored, sets, points, pairs = n.set_up(victim), unequal(n), moved(n) if N < 25 else None, disputes(n)
        both = [x for x in pairs if not set(x) & set(C)]
        check(f"N {N}, f {f}, g {g}, roles {rule.__name__.replace('_', ' ')}, cheaters {C}, no echo: all store, {len(sets)} sets hold unequal keys, "
              + f"{points} honest points move by known amounts in two batches, which the test of degree refuses; " * (N < 25)
              + f"party {victim} stands in {sum(victim in x for x in pairs)} dispute pairs, {len(both)} with two honest ends; honest parties named: {[p for p in named(n, pairs) if p not in C] or 'none'}",
              stored and sets and points != 0 and both and (victim in named(n, pairs)) == (most > f))
        n = Net(0, N, f, g, C, [], rule)
        stored = n.set_up(victim)
        check(f"   with the echo: no two honest parties store unequal keys; limit: {sum(not n.P[p].keys for p in n.honest)} honest parties refuse, and no MAC of a cheater fails",
              not stored and not unequal(n) and not {v for p in n.honest for v in n.P[p].failed} & set(C))
print(f"     counted at N 25, f 12, g 5: one cheater puts a party into {worst(25, 5, by_turn, 1)[0]} pairs with roles by turn, and {worst(25, 5, by_sum, 1)[0]} by sum")
n = Net(0, 7, 3, 3, [1, 2, 3])
n.set_up()
pairs = disputes(n, 4)
check(f"N 7, f 3, g 3, after a true set-up three cheaters disclose false run keys: party 4 stands in {sum(4 in x for x in pairs)} pairs, and no honest party is named", all(set(x) & set(n.C) for x in pairs) and set(named(n, pairs)) <= set(n.C))
for N, f, g in SIZES:
    n, kept = (Net(0, N, f, g, list(range(1, f + 1)), drop) for drop in (["echo"], []))
    n.set_up(f + 1)
    check(f"N {N}, f {f}, g {g}, f cheaters, no echo: the chosen values of {(k := values_moved(n))} honest dealers move by known amounts under their MACs, and the test of degree passes; with the echo the set-up stops", k and not kept.set_up(f + 1))

print("\n3. Who reads keys and secrets (N 7, f 3, g 3, three cheaters and the relay)")
n = Net(3, 7, 3, 3, [5, 6, 7])
n.set_up()
sets = [G for G in n.sets if not set(G) & set(n.C)]
found = lambda parties: sum(keys_from(n, n.run, n.wire, pairs_of(n, parties))[G] == n.P[G[0]].keys[G] for G in sets)
check(f"limit: the maker of the pair keys finds the keys of all {len(sets)} honest sets, and the cheaters' pair keys find none", found(n.all) == len(sets) and not found(n.C))
b, old = n.batch(), [n.P[c].keys for c in n.C]
check("the cheaters read none of the 18 secrets of honest dealers 1, 3 and 4", not reads(n, b, [1, 3, 4], run_keys(b["name"], *old)))
shown = n.P[2].end()
check("limit: with the disclosure of honest party 2 they read all 18", reads(n, b, [1, 3, 4], run_keys(b["name"], *old) | shown) == 18)
b = n.batch()
check("   and none of the next batch", not reads(n, b, [1, 3, 4], shown | run_keys(b["name"], *old)))
check("limit: with party 2, which falls after the batch, they read all 6 secrets of dealer 1", late([], False) == 6)
check("   so they do after a refresh on the first pair keys, or with the first keys of sets kept, and read none after a full refresh", [late(drop, True) for drop in (["new pair keys"], ["erasure"], [])] == [6, 6, 0])
check("with a secret listed before the commit point, End gives it", lasting(["a secret waits for the commit point"], "share"))
check("   under all rules it does not, whether End comes after the ask, before it or after the commit point", not any(lasting([], first) for first in ("share", "End", "commit")))
check("with no index of the deal in a stream, the relay reads the difference of two chosen values, and under all rules it does not", twice(["the index of a deal"]) and not twice([]))

print("\n4. Lies on a list, beside f cheaters and the relay")
for f, g in ((2, 2), (3, 3), (4, 3), (4, 4)):
    M = 2 * f + 1
    check(f"limit, M {M}, f {f}, g {g}: the relay moves a random secret of an honest dealer by a known amount, and the test of degree passes", shifted(M, f, g, 2))
    check(f"   at M {M + 1} the test of degree refuses one error; limit: two errors that fit pass", not shifted(M + 1, f, g, 2) and shifted(M + 1, f, g, 2, two=True))
    check("   on a chosen value it works without the dealer's MAC, and fails with it, also if the relay strips the MAC",
          shifted(M, f, g, 2, ["the dealer's MAC"], True) and not any(shifted(M, f, g, 2, [], True, strip=x) for x in (False, True)))
    check("   limit: a dealer who cheats does the same under its MAC", shifted(M, f, g, M, [], True))
for N, f, g in ((7, 3, 3), (7, 3, 4), (9, 4, 5)):
    check(f"limit, M {N}, f {f}, g {g}: such a dealer moves a party outside U by a false difference, with the same result; at M {N + 1} the test of degree refuses",
          shifted(N, f, g, N, [], True, outside=True) and not shifted(N + 1, f, g, N + 1, [], True, outside=True))
check("limit, M 8, f 3, g 3: such a dealer puts two values into two sharings of one value, and MAC and test of degree pass; an honest list gives one value", two_values(8, 3, 3, 1) and not two_values(8, 3, 3, 0))
sys.exit(1 if bad else 0)
