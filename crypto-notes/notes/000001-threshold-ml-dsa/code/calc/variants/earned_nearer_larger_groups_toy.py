"""Chained seeds for the key on groups, as messages between parties (proofs/rime-earned-nearer.md).

Run: python3 earned_nearer_larger_groups_toy.py   (about six minutes)
It changes the parties of group_keys_inputs.py where the chain changes them. 1. At 4 of 6 and 5 of 8 cheaters, a lying coordinator and other builds play against the new rows.
Each play must fail under all rules. With the rules of a row dropped one of its plays must work, or none if the row is idle. Rules whose rows stand only in that script are left to it. 2. At 17 of 25 a dealt key on groups of seven signs as in rime_earned_groups.py.
In part 1 values are linear forms over a small field, and the key shows if the view fixes all five of its values. Where sets sign, the view also holds the mean of many releases of each set.
Hashes, the KEM, signatures and the steps of signing before the response are ideal. earned_nearer_chain_key.py plays the four moves on keys at full size, the falling chain with ideal releases at narrow widths.
"""
import hashlib
import sys
from functools import cache
from itertools import combinations

import _group_keys_parties as P
from _earned_larger_groups import Stored, out_of
from _group_keys_parties import *

Forms.rows.update({9: (5, 8, 4, 5), 10: (5, 8, 4, 8), 11: (5, 8, 4, 6)})
R = P.Reader
def groups(s): return [G for z in range(2, s.h + 1) for G in combinations(range(s.N), z)]
def out(s, G): return G[0] if s.build == "out" and len(G) > 2 else out_of(G, s.N)
def up(s, G): return tuple(x for x in G if x != s.last(G))
def dealer(s, G): return G[0] if len(G) == 1 else s.deals(s.up(G))
def seed(s, G):
    """The own seed, a seed from a box, or a step of the chain."""
    if G in s.seeds or len(G) == 1:
        return s.held(s.seeds, G)
    on, low = s.net.on, s.secret(s.up(G))
    return s.net.F(low, "chain", s.did if on("did in chain") else 0, s.names[s.deals(G)] if on("name in chain") else 0, G if on("set in chain") else len(G)) if on("hash in chain") else low
def croot(s, G):
    U = G
    if 1 < len(G) < s.h and not s.net.on("chain rises"):      # a chain that falls: the root reads the seed of the first set of h that holds the group
        U = next(U for U in combinations(range(s.N), s.h) if set(G) <= set(U))
    return s.net.F(s.secret(U), "root", s.sid, G)
def link(s, G):
    if ("link", G) not in s.memo:
        s.memo["link", G] = s.net.G(tuple(s.secret(U) for U in (s.groups() if s.net.on("whole link") else [G]) if set(G) <= set(U)), "link", s.sid, G)
    return s.memo["link", G]
def copy(s, i, Z, W):
    if (Z, W) not in s.memo:
        s.memo[Z, W] = s.a.copy(s.net, s.net.F(s.croot(W), "copy", s.salt, Z, W), s.key.alpha[len(Z)])
    if not s.corrupt:
        s.net.copies.setdefault((s.salt, Z, W, H(s.memo[Z, W])), s.memo[Z, W])
    return s.memo[Z, W]
def body(s, i, kid, share):
    mine = {G: s.secret(G) for G in s.groups() if s.last(G) == i} | {(i,): s.seeds[i,]}
    return dict(pairs=s.pairs(i, kid), share=s.a.pack(share), seeds=mine, names=s.names, drawn=s.drawn(i))
R.groups, R.last, R.up, R.deals, R.secret, R.croot, R.root, R.copy, R.body = groups, out, up, dealer, seed, croot, link, copy, body
World.offsets = lambda n, salt, good: [y for (x, i), c in n.parts.items() if x == salt and i not in good for y in c] + [y for (x, Z, W, _), c in n.first(salt).items() for y in (c - n.hidden(salt, good) if set(Z) <= set(good) else c)]
World.first = lambda n, salt: {k: c for k, c in n.copies.items() if k[0] == salt}
Group.over = lambda g: sum(set(k[1]) <= set(g.good) for k in g.net.first(g.rec["salt"])) > key_of(g.T, g.N, g.h).counts()[3]


class Chained(Run):
    def between(s, a, b): return [G for G in s.groups() if a in G and (s.last(G) == b or not s.net.on("box by receiver")) and s.deals(G) == a]

    @step("did")
    def one(s, did):
        s.turn(1)
        d, use = s.held(s.host.disk, ("description", did))
        s.read(d)
        s.i = i = d["keys"].index(s.host.public)
        s.host.disk["count"] = count = s.host.disk.get("count", 0) + 1
        s.run = s.net.G((s.host.seed, s.fresh()), "run", did, i, count)
        s.others, s.coin, s.late = [j for j in range(s.N) if j != i], s.draw(0), 0
        s.cm, s.out, parcels = s.opens(i, s.coin, 0), {}, {}
        s.seeds, s.names = {(i,): s.draw(6)}, {i: s.cm}
        for j in s.others:
            s.out[j] = link = s.net.encaps(d["keys"][j][1], s.draw(2, j))
            box = []
            for G in s.between(i, j):
                x, pad = s.bend.get("seed", {}).get(G, s.secret(G)), s.net.F(link[1], "pad", did, i, j, s.cm, link[0], G)
                s.net.rule((pad,), x)
                box.append(xor(x, pad))
            parcels[j] = link[0], box, H("tag", did, i, j, s.cm, link, box)
        s.at = 2
        return s.cm, parcels

    @step("every", "parts")
    def two(s, every, parts):
        s.names = dict(enumerate(every))
        return Run.two.__wrapped__(s, every, parts)


class Deals(Dealer):
    def holders(s):
        s.names = dict.fromkeys(range(s.N), s.sid)
        return []


class Holder(Host):
    @step("kid", "i", "certificate", "names?")
    @clean()
    def load(s, kid, i, certificate, names=None):
        Host.load.__wrapped__(s, kid, i, certificate)
        x = s.disk["string", kid, i]
        s.names = x["string"]["body"]["names"] if s.keeps("own names") or names is None else names
        s.need(names=x["label"] == "deals" or H("view", s.did, [s.names[l] for l in range(s.N)]) == s.sid)
        return True


P.Run, P.Dealer, P.Host = Chained, Deals, Holder
TRIPLES, FOURS, FOURS2, FIVE = ((3,), (1, 3, 5)), ((9,), (0, 2, 4, 6)), ((9,), (1, 2, 5, 7)), ((5,), (0, 2, 4, 6))      # FIVE has sets with several windows
def each(body, *where, **more): return [lambda net, x=x: body(net, *x, **more) for x in where or (TRIPLES, FOURS, FOURS2)]
def sign_all(g): return [x for S in combinations(g.all, g.T) if g.keys(g.d["rows"][0], S) for x in [g.sign(g.d["rows"][0], S)] if x is not None]
def whole(g): return g.net.fixed(list(s := g.net.hidden(g.rec["salt"], g.all)), g.a.image(g.a.matrix(g.rec["rho"]), s)) == len(s)


def falls(net, rows, C, how="run", signs=True, seen=whole):
    """With signs False the view holds the messages of key generation and the stores of the cheaters alone."""
    g = Group(net, rows, C)
    return (g.generate() if how == "run" else g.deal(Deals(net))) and g.load() and (not signs or bool(sign_all(g))) and seen(g)


def false_seed(net, rows, C, key=False, at=0):
    """A cheater sends a false seed to the honest member that a group sends out, where another honest member derives the true one."""
    g = Group(net, rows, C)
    deals = lambda G: G[0] if len(G) == 1 else deals(tuple(x for x in G if x != out_of(G, g.N)))
    G = [G for z in range(g.h, 2, -1) for G in combinations(g.all, z) if deals(G) in C and out_of(G, g.N) not in C and len(set(G) - set(C)) > 1][at]
    done = g.generate({deals(G): dict(seed={G: ZERO})}) and len({g.runs[i].secret(G) for i in set(G) - set(C)}) > 1
    return done and (not key or g.load() and bool(sign_all(g)) and g.shows(True))


def swapped(net, rows, C):
    """The coordinator puts a parcel of its own, with seeds that it knows, in place of each parcel between honest parties."""
    g = Group(net, rows, C)

    def hook(no, j, every, parts):
        if no == 2 and j in g.good:
            for l in set(parts) & set(g.good):
                net.tell(coins := net.rng.bytes(32))
                ct, ss = net.encaps(g.d["keys"][j][1], coins)
                box = [xor(ZERO, net.F(ss, "pad", g.did, l, j, every[l], ct, G)) for G in g.runs[j].between(l, j)]
                parts[l] = ct, box, H("tag", g.did, l, j, every[l], (ct, ss), box)
        return every, parts
    return g.generate(hook=hook)


def names(net, rows, C):
    """After a restart the coordinator offers another list of names, and sets sign on more inner copies than the budget counts."""
    g = Group(net, rows, C)
    if not (g.generate() and g.load() and sign_all(g)):
        return False
    [p.restart() for p in g.p]
    return g.load(names={l: ZERO for l in g.all}) and bool(sign_all(g)) and g.over()


def build(net, rows, C):
    g = Group(net, rows, C, builds={min(set(range(8)) - set(C)): "out"})
    return g.generate() and g.load() and bool(sign_all(g)) and g.over()


def honest(rows, C, how):
    def run(net):
        g = Group(net, rows, C)
        made = g.deal(Deals(net)) if how == "deal" else g.generate()
        [p.restart() for p in g.p]
        todo = [(r, S) for r in rows for S in combinations(g.all, net.table.rows[r]["size"])]
        signed = made and g.load() and all(g.keys(r, S) and g.sign(r, S) is not None for r, S in todo)
        return signed and not (net.refused or g.barred(range(g.T)) or g.shows(True) or g.shows() or g.over())
    return run


TABLE = (("hash in chain", "a hash at each step; a cheater that is sent out reads the seed below, and the key shows (two runs with no release, a deal with releases)", each(falls, TRIPLES, FOURS, signs=False) + each(falls, FIVE, how="deal")),
         ("set in chain", "the set in the label; two groups on one seed below share a seed, and the key shows (the same)", each(falls, TRIPLES, FOURS, signs=False) + each(falls, FIVE, how="deal")),
         ("chain rises", "a chain inside the group; one that falls from a larger set passes a cheater, and the key shows (with releases, at h = m and not on triples at 5 of 8)", each(falls, TRIPLES, FOURS) + each(falls, FIVE, how="deal")),
         ("box by receiver", "a box holds only the groups that send out its receiver; else the key shows (with no release)", each(falls, TRIPLES, FOURS, signs=False)),
         ("whole link", "all common seeds in the link; unlike seeds under a certificate, also beside Sum", [p for at in range(4) for p in each(false_seed, TRIPLES, FOURS, FIVE, at=at)]),
         ("same, root in agree, sum in agree", "(G4), with link and Sum in agree; parcels of the coordinator under a certificate", each(swapped)),
         ("own names, names, drawn", "the names from the own store, their test against sid and Drawn; sets sign on more copies than the budget counts", each(names, TRIPLES, FOURS)))
IDLE = (("whole link, sum in agree", "the whole link and Sum, for the key beside unlike seeds", each(false_seed, TRIPLES, FOURS, key=True)), ("whole link", "all common seeds in the link alone, for parcels of the coordinator", each(swapped)),
        ("did in chain, name in chain", "did and the name of the dealer in the chain", each(falls, TRIPLES, FOURS, seen=Group.shows)),
        ("chain rises", "a chain inside the group, with no release", each(falls, TRIPLES, FOURS, signs=False, seen=Group.shows)),
        ("own names", "the names from the own store alone", each(names, TRIPLES, FOURS)), ("own names, names", "the names and their test, beside Drawn", each(names, TRIPLES, FOURS)), ("own names, drawn", "the names and Drawn, beside the test against sid", each(names, TRIPLES, FOURS)),
        ("whole link, sum in agree, same, root in agree", "the tests on links, for a build with another rule for Out (its boxes have other lengths)", each(build)))
HONEST = [honest(*x) for x in (((3, 4), (1, 3, 5), "run"), ((9, 10, 11), (0, 2, 4, 6), "run"), ((5,), (1, 2, 5, 7), "run"), ((1, 2), (0, 1, 2), "run"), ((9, 11), (0, 1, 2, 3), "deal"), ((3,), (0, 2, 4), "deal"))]


def full(h, count):
    """A dealt key at 17 of 25 on chained seeds, under the sessions of rime_earned_groups.py."""
    import _rime_earned_dealt as D
    import _rime_earned_members as M
    import rime_earned_groups as G
    fast = lambda *a: hashlib.shake_256(b"".join(a)).digest(32)
    D.key_of = M.key_of = cache(lambda t, n, h: Stored(h, "17"))
    D.SIZE[10], chain = h, lambda sid, g, low: fast(b"chain", sid, bytes(g), low)
    def seed(sid, seeds, own, g): return seeds[g] if g in seeds else own if len(g) == 1 and g == seeds["me",] else chain(sid, g, seed(sid, seeds, own, tuple(x for x in g if x != out_of(g, 25))))
    D.copy = lambda r, salt, sid, seeds, own, nums, z, x: D.draw(H("copy", salt, z, x, H("root", sid, x, seed(sid, seeds, own, x))), *nums["steps"][len(z)], r.n1, r.n2)
    D.tag = M.tag = lambda kid, i, x: H("store", kid, i, x["pair"], x["own"], fast(*(v for g, v in x["seeds"].items() if g != ("me",))), x["share"], x["drawn"])
    class Seeds(dict):      # the dealer's table: it gives each party the seeds that are sent out to it
        def __init__(t, key, sid):
            all_ = {(i,): H(key, 1, (i,)) for i in range(25)}; t.by = [{("me",): (i,)} for i in range(25)]
            for z in range(2, h + 1):
                for g in combinations(range(25), z):
                    o = out_of(g, 25); all_[g] = t.by[o][g] = chain(sid, g, all_[tuple(x for x in g if x != o)])
    src = __import__("inspect").getsource(D.Dealt.__init__).replace('{g: H(key, 1, g) for g in combinations(range(r.N), k.nums["h"])}', 'Seeds(key, H(key, "sid"))').replace("{g: x for g, x in seeds.items() if i in g}", "seeds.by[i]")
    space = dict(D.__dict__, Seeds=Seeds); exec("class New(Dealt):\n" + src, space); G.deal = cache(space["New"])
    got = []; ok = G.runs(got, [(10, count)])[0](M.Groups(1)); return ok, got[0], max(len(x["seeds"]) - 1 for x in G.deal(10).store)


if __name__ == "__main__":
    import group_keys_inputs as first
    named = lambda *tables: {r for rows in tables for x in rows for r in x[0].split(", ")}
    bad, left = [], named(first.ROUNDS, first.STORE, first.TIES, first.IDLE) - named(TABLE, IDLE)
    def check(name, holds): print(("ok   " if holds else "FAIL ") + name, flush=True); bad.extend([] if holds else [name])
    class Some(set):
        def add(s, x): return None if x in left else super().add(x)
    class Here(World):
        def __init__(n, *a): super().__init__(*a); n.met = Some()
    controls(check, TABLE, IDLE, HONEST, Here)
    ok, x, most = full(7, 6)
    check("17 of 25 on groups of %d, at most %d stored seeds, M %g: %d of %d signatures on new sets pass the stock ML-DSA-87 verifier, at %.0f attempts and %.0f kB" % (x[2], most, x[3], x[6], x[7], x[8], x[11]), ok)
    sys.exit(1 if bad else 0)
