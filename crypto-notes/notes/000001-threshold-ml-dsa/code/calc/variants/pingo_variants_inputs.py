"""Pingo's variants under copies and later reads, as messages: Table A of proofs/resets-glaze.md, and Tables A and B of proofs/resets-lift-glaze.md.

Run: python3 pingo_variants_inputs.py   (under a minute)
Each play must fail under all rules and work with the rule of its row dropped. Good parties are never copied, and at most two parties are corrupt or read.
"The key" is a signature on a new message that a stock verifier accepts. Moves outside the premises must work under all rules.
"""
from _pingo_variants_sign import *


def play(f, *sets, **how):
    def make(a):
        def run(net):
            try:
                out = f(net, *a, **how)
            except Stop:
                out = False
            assert how.get("outside") or net.covered() and not net.copied & getattr(net, "steady", set())
            return out
        return run
    return [make(a) for a in sets or [()]]


# Key generation: two states on one name. Parties 1 and 3 are corrupt, and party i is copied after round 1.
def states(net, n, how):
    k, i, d = Keys(net, n, ("listed",), (1, 3), ask=() if how == "ask" else None), 4 if how == "depth" else 2, depth(n)
    k.begin()
    m, twin, by = k.p[1].mem, k.p[i].twin(), 5 if how == "own" else 1
    u = next(u for u, x in dealer(n).items() if x == 1 and {1, 3, i} <= set(u))
    seeds = m["seeds"] | {u: net.rng.bytes(32)}
    alt = parcel(net, k.did, n, 1, i, m["string"], seeds, m["coins"][i], k.desc["keys"][i - 1][1])[0]
    extra, goal = leaf(net, k.did, 1, i, alt), 3 if how == "root" else 1
    spare = dict(place=2 ** d + (rank(1, 3) if n == 5 else 2 ** d - 1), depth=2 ** (d + 1) + rank(1, i), root=2 ** d + rank(1, i)).get(how)
    if how == "own":      # the coordinator lists a root of its own for an honest dealer, over a parcel that it made
        forge = lambda: parcel(net, k.did, n, 5, i, k.first[5]["cm"], {v: net.rng.bytes(32) for v in held(n)}, net.rng.bytes(32), k.desc["keys"][i - 1][1])[0]
        k.first[5]["parcels"][i], alt = forge(), forge()
        k.first[5]["root"] = listed(net, k.did, n, 5, k.first[5]["parcels"])[1]
    trees = {j: listed(net, k.did, n, j, x["parcels"]) for j, x in k.first.items()}
    if spare:
        low = {q: x for q, x in trees[goal].items() if q >= 2 ** d and q != spare >> (how == "depth")}
        trees[goal] = tree(low | {spare: extra})
        k.first[goal]["root"] = trees[goal][1]
    honest = k.second
    k.second = lambda j: honest(j) | ({} if "listed" not in k.use else dict(paths={l: path(trees[l], 2 ** d + rank(l, j)) for l in k.all if l != j}))
    msg = k.second(i)
    if how == "own":
        got = [k.p[j].two(**k.second(j)) for j in k.all]
    else:
        sure(dict(enumerate(k.upto3())))      # the salt has shown
    msg["parcels"][by] = alt
    if how == "roots":
        other = listed(net, k.did, n, 1, k.first[1]["parcels"] | {i: alt})
        msg["roots"][0], msg["paths"][1] = other[1], path(other, 2 ** d + rank(1, i))
    if spare:
        msg["paths"][1] = path(trees[goal], spare)
        msg |= dict(places={1: spare - 2 ** d}) if how == "place" else dict(at={1: 3}) if how == "root" else {}
    sure(twin.two(**msg))
    if len(net.truth["states", i, k.p[i].mem["sid"]]) < 2 or n > 5:
        return len(net.truth["states", i, k.p[i].mem["sid"]]) == 2
    same = k.toward(i)
    for c in (1, 3):
        x = k.p[c].twin()
        x.mem["seeds"][u] = seeds[u]
        same[c] = x.same(c, i, x.mem["cts"][i], x.mem["got"][i])
    return twin.three(coins=k.coins, same=same) is not None and twin.root(i) != k.p[i].root(i)


def keygen(net, n, use):
    k = Keys(net, n, use)
    k.begin()
    entries = list(sure(dict(enumerate(k.upto3()))).values())
    lst, sds, gates = k.upto4(entries)
    rec, pk = record(k.did, k.sid, lst, k.toss, k.ops(entries, sds))
    good = certified(net, k.desc, rec, {i: r.five(sds=sds, gates=gates[i]) for i, r in k.p.items()})
    s = sum(net.truth["pieces", k.sid].values())
    return good and rec[4] == image(ml.expand_a(pk[:32]), s).tobytes() and ml.forges(pk, s[:5], net.rng, b"m") and not net.refused and not any(p.mem for p in k.p.values())


def split(net, n):
    """A corrupt dealer gives party 2 another seed for one set, and the last 32 bytes of each value same change on the way. Gives whether honest holders store two seeds."""
    k = Keys(net, n, ("long",), (1,))
    k.begin()
    m, u = k.p[1].mem, next(u for u, x in dealer(n).items() if x == 1 and 2 in u)
    k.first[1]["parcels"][2] = parcel(net, k.did, n, 1, 2, m["string"], m["seeds"] | {u: net.rng.bytes(32)}, m["coins"][2], k.desc["keys"][1][1])[0]
    for r in k.p.values():
        r.three = lambda coins, same, r=r: Run.three(r, coins=coins, same={j: x[:32] + net.rng.bytes(32) for j, x in same.items()})
    lst, sds, gates = k.upto4(list(sure(dict(enumerate(k.upto3()))).values()))
    sure({i: r.five(sds=sds, gates=gates[i]) for i, r in k.p.items()})
    kept = [x.store["strings"][0]["seeds"] for i, x in k.host.items() if i != 1]
    return any(a[v] != b[v] for a in kept for b in kept for v in a.keys() & b.keys())


def elsewhere(net, n):
    """A copy on a name that no good party takes. Gives whether its coin shows."""
    k = Keys(net, n, ("long",), (1,))
    k.begin()
    twin, msg = k.p[2].twin(), k.second(2)
    k.upto3()
    again = k.start(1)
    msg = k.second(2, k.first | {1: again[1]})
    got, sid = sure(twin.two(**msg)), view(net, k.did, msg["cms"], None)
    again[0].two(**k.second(1, k.first | {1: again[1]}))
    known = k.toward(2) | {1: again[0].same(1, 2, again[0].mem["cts"][2], again[0].mem["got"][2])}
    cut = 32 if "veil whole" in net.drop else None
    return xor(got["coin"], veil(0, sid, 2, h("parcels", sid, 2, msg["parcels"]), [known[j][:cut] for j in sorted(known)])) == k.coins[1]


def secrets(net, k, read, i, known, guess):
    """What the adversary finds for the root of a read party g and i, and for the secret in the gate from g to i. guess is "got" for the secret from i to g, which the disk of g gives, and "none" for no secret."""
    g, lasting = read["i"], read["store"]["lasting"]
    found = {x: y for m in read["memory"] + read["store"].get("strings", []) for x, y in m.items()}
    raw = found.get("bytes", known)
    run = found.get("run") or raw and h("run", lasting, k.did, g, h("build", lasting, raw))
    coin = found["coins"][i] if "coins" in found else run and h("draw", run, 2, i, size=32)
    ss = found["out"][i] if "out" in found else net.encaps(k.desc["keys"][i - 1][1], coin)[1] if coin else bytes(32)
    if guess == "got":
        ss = net.decaps(net.keys("kem", lasting)[0], k.first[i]["parcels"][g][0])
    return root(k.n, k.sid, found["seeds"], g, i) if "seeds" in found else ZERO, ss if "secret" in k.use and guess != "none" else None


def foreign(net, G, outside=True):
    """Copies from after round 2, on a name at which the coordinator filled all places of G from public keys. G is read later."""
    k = Keys(net, 5, ("long", "listed", "secret"))
    net.steady = set(G)
    # An honest run with all five parties, to its end. G takes part, stands and erases.
    k.begin()
    lst, sds, gates = k.upto4(k.upto3())
    [r.five(sds=sds, gates=gates[i]) for i, r in k.p.items()]
    assert not any(p.mem for p in k.p.values())
    # A second run of the others. At the places of G stand values that the coordinator made with public keys only.
    fake = {g: Host(net, g, dict(lasting=net.rng.bytes(64), desc=k.desc), True) for g in G}
    true = dict(k.host)
    k.host = true | fake
    k.begin()
    k.host = true
    msgs = {i: k.second(i) for i in k.all}
    got = {i: sure(k.p[i].two(**msgs[i])) for i in k.all if i not in G}
    A, B = ({i: k.p[i].twin() for i in got} for _ in range(2))
    [k.p[i].end("erase at timeout") for i in got]      # the originals time out
    reads = {g: true[g].read() for g in G}      # the later read of G
    assert all(not m for x in reads.values() for m in x["memory"])
    for g in G:
        fake[g].store["lasting"] = reads[g]["store"]["lasting"]
        got[g] = k.p[g].two(**msgs[g])
    got = dict(sorted(got.items()))
    k.sid = view(net, k.did, msgs[1]["cms"], msgs[1].get("roots"))
    toward = lambda i: {j: x["same"][i] for j, x in got.items() if j != i}
    coins = [xor(x["coin"], veil(0, k.sid, i, h("parcels", k.sid, i, msgs[i]["parcels"]), list(toward(i).values()))) for i, x in got.items()]
    k.toss = h("toss", k.sid, coins, size=96)
    adv = {g: k.p[g] for g in G}
    k.p = dict(sorted((A | adv).items()))
    entries = [sure(k.p[i].three(coins=coins, same=toward(i))) for i in k.all]
    [sure(r.three(coins=coins, same=toward(i))) for i, r in B.items()]
    adv2 = {g: r.twin() for g, r in adv.items()}
    lst, sds, gates = k.upto4(entries)
    s, sd, ops = net.rng.integers(-4, 5, (11, 256)), net.rng.bytes(64), k.ops(entries, sds)[:4]
    ops.append(ml.pack((image(ml.expand_a(k.toss[:32]), s).ravel() - sum(ml.unpack(x, 23) for x in ops)) % Q, 23))
    x = opened(k.sid, 5, sd)
    entries, sds = entries[:4] + [(x[:64], xor(ops[4], x[64:]))], sds[:4] + [sd]
    lst = h("list", k.sid, entries)
    rec, pk = record(k.did, k.sid, lst, k.toss, ops)
    sent = {i: sure(r.four(entries=entries))["gates"] for i, r in (B | adv2).items()}
    sigs = {i: r.five(sds=sds, gates=xors([sent[j][i] for j in k.all if j != i])) for i, r in B.items()}
    sigs |= {g: net.sign(net.keys("sig", x["store"]["lasting"])[0], h("id", rec), g) for g, x in reads.items()}
    return certified(net, k.desc, rec, sigs) and ml.forges(pk, s[:5], net.rng) and not net.copied & set(G)


def early(net, G, C, use=("secret",), outside=False):
    """Copies from after round 1 take rounds 2 and 3 on parcels that the coordinator made under the true cm of g. Only their state after round 3 lasts until the read."""
    k = Keys(net, 5, use, C)
    net.steady, g = set(G), G[0]
    k.begin()
    hit = [i for i in k.all if i not in G and i not in C]
    B = {i: k.p[i].twin() for i in hit}
    entries = k.upto3()
    known = {u: x for c in C for u, x in k.p[c].mem["seeds"].items()}      # what the corrupt parties hold
    own = {}
    for i, r in B.items():
        msg = k.second(i)
        msg["parcels"][g], own[i] = parcel(net, k.did, 5, g, i, k.first[g]["cm"], known, net.rng.bytes(32), k.desc["keys"][i - 1][1])
        if r.two(**msg) is None or r.three(coins=k.coins, same=k.toward(i)) is None:
            return False
    assert all(r.mem["at"] == 4 for r in B.values())      # each copy is stored after round 3
    adv = {c: k.p[c].twin() for c in C}
    lst, sds, gates = k.upto4(entries)
    [r.five(sds=sds, gates=gates[i]) for i, r in k.p.items()]
    assert not k.p[g].mem      # G has erased
    read = k.host[g].read()
    s, sd, ops = net.rng.integers(-4, 5, (11, 256)), net.rng.bytes(64), k.ops(entries, sds)
    rest = sum(ml.unpack(x, 23) for j, x in enumerate(ops, 1) if j != g)
    ops[g - 1] = ml.pack((image(ml.expand_a(k.toss[:32]), s).ravel() - rest) % Q, 23)
    x = opened(k.sid, g, sd)
    entries[g - 1], sds[g - 1] = (x[:64], xor(ops[g - 1], x[64:])), sd
    lst = h("list", k.sid, entries)
    rec, pk = record(k.did, k.sid, lst, k.toss, ops)
    sent = {i: r.four(entries=entries)["gates"] for i, r in (B | adv).items()}
    seeds = read["store"]["strings"][0]["seeds"]
    sent[g] = {i: gate(lst, g, i, root(5, k.sid, seeds, g, i), own[i]) for i in B}
    sigs = {i: r.five(sds=sds, gates=xors([sent[j][i] for j in k.all if j != i])) for i, r in B.items()}
    sigs |= {j: net.sign(net.keys("sig", k.host[j].store["lasting"])[0], h("id", rec), j) for j in (*G, *C)}
    return certified(net, k.desc, rec, sigs) and ml.forges(pk, s[:5], net.rng)


def left(net, G, use=("secret",)):
    """G takes round 2 on the name, the parcels under its cm are the coordinator's, and the others are copied after round 2. All time out, and G is read."""
    k = Keys(net, 5, use)
    net.steady = set(G)
    k.begin()
    seeds, own = {u: net.rng.bytes(32) for u in held(5)}, {}
    msgs = {i: k.second(i) for i in k.all}
    for i in k.all:
        for g in G:
            if i not in G:
                msgs[i]["parcels"][g], own[g, i] = parcel(net, k.did, 5, g, i, k.first[g]["cm"], seeds, net.rng.bytes(32), k.desc["keys"][i - 1][1])
    got = {i: k.p[i].two(**msgs[i]) for i in k.all}
    if None in got.values():
        return False
    hit = [i for i in k.all if i not in G]
    A, B = ({i: k.p[i].twin() for i in hit} for _ in range(2))
    [r.end("erase at timeout") for r in k.p.values()]
    reads = {g: k.host[g].read() for g in G}
    k.sid = view(net, k.did, msgs[1]["cms"], msgs[1].get("roots"))
    # the adversary plays G from the read: Decaps under the lasting key opens the parcels toward g
    see, ss = dict(seeds), {}
    for g in G:
        dk = net.keys("kem", reads[g]["store"]["lasting"])[0]
        for j in hit:
            ct, box, _ = k.first[j]["parcels"][g]
            ss[j, g] = net.decaps(dk, ct)
            mine = [u for u in held(5) if dealer(5)[u] == j and g in u]
            pl = xor(box, h("pad", k.did, j, g, k.first[j]["cm"], ct, ss[j, g], size=len(box)))
            see.update((u, pl[32 * t:32 * t + 32]) for t, u in enumerate(mine))
    size = 64 if "long" in use else 32
    toward = lambda i: {j: got[j]["same"][i] if j in hit else h("same", k.sid, j, i, k.first[i]["parcels"][j][0], ss[i, j], root(5, k.sid, see, j, i), size=size) for j in k.all if j != i}
    coins = [xor(got[i]["coin"], veil(0, k.sid, i, h("parcels", k.sid, i, msgs[i]["parcels"]), list(toward(i).values()))) if i in hit else next((x["coin"] for x in reads[i]["memory"] if "coin" in x), bytes(64)) for i in k.all]
    k.toss = h("toss", k.sid, coins, size=96)
    ent = {i: r.three(coins=coins, same=toward(i)) for i, r in A.items()}
    if None in ent.values():
        return False
    [r.three(coins=coins, same=toward(i)) for i, r in B.items()]

    def entry(g, op):
        sd = net.rng.bytes(64)
        x = opened(k.sid, g, sd)
        return (x[:64], xor(op, x[64:])), sd

    def round4(P, entries):
        lst = h("list", k.sid, entries)
        out = {i: r.four(entries=entries) for i, r in P.items()}
        tw = {i: [out[j]["gates"][i] if j in hit else gate(lst, j, i, root(5, k.sid, see, j, i), own[j, i]) for j in k.all if j != i] for i in hit}
        return lst, {i: xor(out[i]["sd"], veil(1, lst, i, tw[i])) for i in hit}, {i: xors(tw[i]) for i in hit}
    mine = {g: entry(g, ml.pack(np.zeros(1536, np.int64), 23)) for g in G}
    entries = [ent[i] if i in hit else mine[i][0] for i in k.all]
    lst, sd, _ = round4(A, entries)
    sds = [sd[i] if i in hit else mine[i][1] for i in k.all]
    s, ops, g = net.rng.integers(-4, 5, (11, 256)), k.ops(entries, sds), G[-1]
    ops[g - 1] = ml.pack((image(ml.expand_a(k.toss[:32]), s).ravel() - sum(ml.unpack(x, 23) for j, x in enumerate(ops, 1) if j != g)) % Q, 23)
    entries[g - 1], sds[g - 1] = entry(g, ops[g - 1])
    lst, _, gates = round4(B, entries)
    rec, pk = record(k.did, k.sid, lst, k.toss, ops)
    sigs = {i: r.five(sds=sds, gates=gates[i]) for i, r in B.items()}
    sigs |= {g: net.sign(net.keys("sig", x["store"]["lasting"])[0], h("id", rec), g) for g, x in reads.items()}
    return certified(net, k.desc, rec, sigs) and ml.forges(pk, s[:5], net.rng)


def plant(net, G, how="pass", outside=False, use=("long", "listed", "secret"), guess=None):
    """All parties outside G are copied after round 3, or after round 2, and G is read after its runs have ended."""
    k = Keys(net, 5, use, ask=("long", "listed") if how == "ask" else None)
    net.steady, known = set(G), {g: net.rng.bytes(64) if how == "known" else None for g in G}
    [k.host[g].supply.append(x) for g, x in known.items() if x]
    k.begin()
    if how == "early":      # copies from before round 2 resume after the read, beside runs that the adversary makes from it
        early, entries = {i: r.twin() for i, r in k.p.items() if i not in G}, k.upto3()
        lst, sds, gates = k.upto4(entries)
        [r.five(sds=sds, gates=gates[i]) for i, r in k.p.items()]
        for g in G:
            k.host[g] = Host(net, g, k.host[g].read()["store"] | dict(strings=[]), True)
            early[g], k.first[g] = k.start(g)
        k.p = dict(sorted(early.items()))
    copies = {}
    store = lambda: copies.update({i: r.twin() for i, r in k.p.items() if i not in G})
    entries = k.upto3(store if how == "two" else lambda: None)
    [r.three(coins=k.coins, same=k.toward(i)) for i, r in copies.items()] or store()
    lst, sds, gates = k.upto4(entries)
    for i, r in k.p.items():
        if i in G and how == "again":      # round 1 comes again in place of round 5
            r.one()
        elif i not in G or how not in ("stall", "early"):
            r.five(sds=sds, gates=gates[i] if i not in G or how != "fail" else net.rng.bytes(32))
        elif how == "stall":
            r.end("erase at timeout")
    s, sd, ops = net.rng.integers(-4, 5, (11, 256)), net.rng.bytes(64), k.ops(entries, sds)[:4]
    ops.append(ml.pack((image(ml.expand_a(k.toss[:32]), s).ravel() - sum(ml.unpack(x, 23) for x in ops)) % Q, 23))
    x = opened(k.sid, 5, sd)
    entries, sds = entries[:4] + [(x[:64], xor(ops[4], x[64:]))], sds[:4] + [sd]
    lst = h("list", k.sid, entries)
    rec, pk = record(k.did, k.sid, lst, k.toss, ops)
    sent = {i: r.four(entries=entries)["gates"] for i, r in copies.items()}
    reads = {g: k.host[g].read() for g in G}
    for g in G:      # with records alone the copies run before the read, on guessed gates
        sent[g] = {i: net.rng.bytes(32) if how == "records" else gate(lst, g, i, *secrets(net, k, reads[g], i, known[g], guess)) for i in copies}
    sigs = {i: r.five(sds=sds, gates=xors([sent[j][i] for j in k.all if j != i])) for i, r in copies.items()}
    sigs |= {g: net.sign(net.keys("sig", x["store"]["lasting"])[0], h("id", rec), g) for g, x in reads.items()}
    return certified(net, k.desc, rec, sigs) and ml.forges(pk, s[:5], net.rng)


# Signing. G holds the good parties, which are read once their period has ended.
class Scene:
    def __init__(x, net, G, use=("links",), corrupt=(), how=None, ask=None):
        x.net, x.G, x.g, x.how, x.ask, net.steady = net, G, Group(net, use, corrupt), how, ask, set(G)
        x.hit, x.own, x.coins, x.draws, x.link, x.seen = [i for i in S if i not in G], {}, [], {}, {}, {}
        if "links" not in use:
            x.p = {i: Signer(x.g.host[i]) for i in S}
            return
        for j in G if how == "weak" else ():      # the draw stays unseen and has ten bits, so the adversary tries all values
            x.g.host[j].supply += [int(net.rng.integers(1024)).to_bytes(32, "little")]
            x.draws = {v: v.to_bytes(32, "little") for v in range(1024)}
        for j in G if how in ("known", "again") else ():
            x.draws[j] = draw = net.rng.bytes(32)
            x.g.host[j].supply += [draw]
            if how == "again":      # the draw stays unseen and is served twice, first beside keys of the adversary
                del x.draws[j]
                dk, ek = net.pair("kem")
                x.g.host[j].supply += [draw]
                x.coins += [net.opens(dk, ct) for ct, _ in Signer(x.g.host[j]).offer(eks=dict.fromkeys(S, ek)).values()]
        x.link = {i: Signer(x.g.host[i]) for i in S}
        x.sent = {i: p.offer() for i, p in x.link.items()}
        x.coins += [net.opens(x.g.host[c].store["dk"], x.sent[j][c][0]) for c in corrupt for j in G]
        for i, j in ((i, j) for i in S for j in S if i != j):
            ct, tag = x.sent[j][i]
            if j in G and i not in G and how in ("swap", "mirror"):
                ct, tag = (x.made(i), tag) if how == "swap" else x.sent[i][j]
            if not (how == "hold" and j in G and i not in G or how == "wait" and i in G and j not in G):
                x.give(x.link[i], j, ct, tag)
        x.p = {i: p.fork() for i, p in x.link.items()}

    def made(x, i):
        ct, ss = x.net.encaps(x.g.eks[i], x.net.rng.bytes(32))
        x.own[ct] = ss
        return ct

    def give(x, p, j, ct, tag):
        if p.take(j=j, ct=ct, tag=tag):
            x.seen[p.name, j] = ct

    def fall(x):
        [x.g.close(j) for j in x.G]
        x.read = {j: x.g.host[j].read() for j in x.G}

    def found(x, j, i):
        """The key of the pair of a read party j and i, as far as messages and the read give it."""
        net, store, mem, ct = x.net, x.read[j]["store"], x.read[j]["memory"], x.seen[i, j]
        for m in mem:
            if i in m.get("links", {}) and ct == x.sent[j][i][0]:
                return m["links"][i]
        tries = x.coins + [m["coins"][i] for m in mem if "coins" in m]
        tries += [coins(net, store["own"], d, j, i, x.g.eks[i]) for d in [m["draw"] for m in mem if "draw" in m] + list(x.draws.values())]
        known = x.own | {ct: m[w][i] for m in mem for w in ("wait", "left") if i in m.get(w, {})} | dict(net.encaps(x.g.eks[i], c) for c in tries if c)
        return link(net, store["pair"][i], j, i, (ct, known.get(ct, bytes(32))), (x.sent[i][j][0], net.decaps(store["dk"], x.sent[i][j][0])))

    def mimic(x, j, **mem):
        links = {i: x.found(j, i) if i not in x.G else h("both read", sorted((i, j)), size=32) for i in S if i != j and (i in x.G or (i, j) in x.seen)}
        return Signer(Host(x.net, j, x.read[j]["store"], True), dict(links=links) | mem)

    def lead(x, p=None):
        c = Lead(x.g, p or x.p, 3, x.ask)
        [q.approve(b"m") for q in c.p.values()]
        return c

    def twins(x, p, who=None): return {i: p[i].twin() for i in who or x.hit}


def moved(padded, t=1):
    out = padded.copy()
    out[:, 0, :8] = (out[:, 0, :8] + 64 * t) % 1024
    return out


def key(x, one, two):
    s1 = ml.divide(one[1] - two[1], one[0][2] - two[0][2])
    return ml.forges(x.g.pk, s1, x.net.rng)


def twice(x, c, b, cms, padded, shown=None):
    """Two releases on one nonce, from two copies of all processes."""
    out = []
    for t in (1, 2):
        d = c.on(x.twins(c.p, S))
        out.append(d.release(d.scored(b, b"m", cms, moved(padded, t), shown)))
    return key(x, *out)


def later(net, G, b, corrupt=(), goal="key", how=None, ask=None, outside=False):
    """A true release. Then G is read, and copies from after Commit resume."""
    x = Scene(net, G, corrupt=corrupt, how=how, ask=ask)
    c = x.lead().pool()
    cms, padded = c.commit(b)
    copies = x.twins(c.p)
    r = c.scored(b, b"m", cms, padded)
    first = c.release(r)
    assert abs(first[1]).max() < 2 ** 19
    x.fall()
    for i, j in ((i, j) for i in x.hit for j in G if how == "new"):
        ct = x.made(i)
        x.give(copies[i], j, ct, mac(net, x.read[j]["store"]["pair"][i], j, i, ct))
    if how == "fresh":      # the hit parties start new processes, which link to each other and to the adversary
        p = {i: Signer(x.g.host[i]) for i in x.hit}
        x.sent |= {i: q.offer() for i, q in p.items()}
        [q.take(j=j, ct=x.sent[j][i][0], tag=x.sent[j][i][1]) for i, q in p.items() for j in x.hit if j != i]
        for i, j in ((i, j) for i in x.hit for j in G):
            ct = x.made(i)
            x.give(p[i], j, ct, mac(net, x.read[j]["store"]["pair"][i], j, i, ct))
    d = c.on(copies | {j: x.mimic(j).jump(**c.public()) for j in G})
    on = [j for j in G if j in active(b)]
    if on:      # the adversary commits for G on bytes of its own
        sent = {i: d.p[i].commit(b=b) if i in on else c.sent[i] for i in active(b)}
        shown = {i: d.p[i].mem["blk"][b]["sd"] if i in on else r["sds"][i] for i in active(b)}
        return twice(x, d, b, {i: m[0] for i, m in sent.items()}, sum(m[1] for m in sent.values()) % 1024, shown)
    r2 = d.scored(b, b"m", cms, moved(padded), r["sds"])
    return second(net, r, r2) if goal == "score" else key(x, first, d.release(r2))


def second(net, r, r2):
    """Two scores of each attempt under one mask give the difference of the scores."""
    gap = {i: [(a - b) % 2 ** 13 for a, b in zip(r["o"][i], o)] for i, o in r2["o"].items()}
    true = {i: [(a - b) % 2 ** 13 for a, b in zip(net.truth["n", r["ct"], i], net.truth["n", r2["ct"], i])] for i in gap}
    return r["ct"] != r2["ct"] and gap == true and all(any(v) for v in gap.values())


def stale(net, G, b):
    """All periods have ended, and pools start from the processes that held the links. Nobody is corrupt or read."""
    x = Scene(net, G)
    [x.g.close(j) for j in S]
    x.p = {i: p.fork() for i, p in x.link.items()}
    c = x.lead().pool()
    cms, padded = c.commit(b)
    copies, r = x.twins(c.p), c.scored(b, b"m", cms, padded)
    fake = {j: Signer(Host(net, j, dict(use=c.use, pk=x.g.pk, own=bytes(32), sets={}, piece={}, pair={}), True), dict(links=dict.fromkeys(S, bytes(32)))).jump(**c.public()) for j in G}
    return second(net, r, c.on(copies | fake).scored(b, b"m", cms, moved(padded), r["sds"]))


def stalled(net, G, b, how, outside=False):
    """The links to G were taken before its fall. The pool runs after it, with the adversary in the place of G."""
    x = Scene(net, G, how=how)
    c = x.lead()
    strings = c.name(x.hit) | {j: x.p[j].one(B=3) or net.rng.bytes(32) for j in G}
    x.fall()
    c = c.on(c.p | {j: x.mimic(j, use=c.use, B=3, at="list", string=strings[j]) for j in G})
    c.engine([strings[i] for i in S]).rooted().tossed()
    return twice(x, c, b, *c.commit(b))


def relinked(net, G, b):
    """Two copies of each other signer are stored with their links before the fall of G. After it both get the same ciphertexts of the adversary and equal bytes of steps 1 and 5."""
    x = Scene(net, G)
    stored, true, out = [x.twins(x.link) for _ in range(2)], {j: x.p[j].one(B=3) for j in G}, []
    x.fall()
    equal = {i: [net.rng.bytes(64)] + [net.rng.bytes(32)] * (i in active(b)) for i in x.hit}
    cts = {(i, j): x.made(i) for i in x.hit for j in G}
    for t, p in enumerate(stored, 1):
        for (i, j), ct in cts.items():
            x.give(p[i], j, ct, mac(net, x.read[j]["store"]["pair"][i], j, i, ct))
        [x.g.host[i].supply.extend(y) for i, y in equal.items()]
        d = x.lead(p)
        strings = d.name(x.hit) | true
        d = d.on(p | {j: x.mimic(j, use=d.use, B=3, at="list", string=strings[j]) for j in G})
        d.engine([strings[i] for i in S]).rooted().tossed()
        cms, padded = d.commit(b)
        out.append(d.release(d.scored(b, b"m", cms, moved(padded, t))))
    return key(x, *out)


def anew(net, G, b, how, outside=False):
    """After the fall of G the others link to the adversary, in new processes or in those that hold links from before the fall, and take their old bytes of steps 1 and 5."""
    x = Scene(net, G)
    old = {i: [net.rng.bytes(64)] + [net.rng.bytes(32)] * (i in active(b)) for i in x.hit}
    [x.g.host[i].supply.extend(y) for i, y in old.items()]
    c = x.lead().pool()
    first = c.release(c.scored(b, b"m", *c.commit(b)))
    x.fall()
    p = {i: x.link[i].fork() if how == "stored" else Signer(x.g.host[i]) for i in x.hit}
    if how != "stored":
        x.sent |= {i: q.offer() for i, q in p.items()}
        [q.take(j=j, ct=x.sent[j][i][0], tag=x.sent[j][i][1]) for i, q in p.items() for j in x.hit if j != i]
    for i, j in ((i, j) for i in x.hit for j in G):
        ct = x.made(i)
        x.give(p[i], j, ct, mac(net, x.read[j]["store"]["pair"][i], j, i, ct))
    [x.g.host[i].supply.extend(y) for i, y in old.items()]
    d = x.lead(p)
    strings = d.name(x.hit) | {j: c.strings[j - 1] for j in G}
    d = d.on(p | {j: x.mimic(j, use=d.use, B=3, at="list", string=strings[j]) for j in G})
    d.engine([strings[i] for i in S]).rooted().tossed()
    cms, padded = d.commit(b)
    return twice(x, d, b, cms, padded) if outside else key(x, first, d.release(d.scored(b, b"m", cms, moved(padded))))


def engine(net, G, b):
    """Records alone: copies answer one false reply of the engine before the read."""
    x = Scene(net, G)
    c = x.lead()
    c.engine(list(c.name().values()))
    false = [(v + 1) % P for v in c.z]
    got = {i: q.second(z=false) for i, q in x.twins(c.p).items()}
    c.rooted()
    x.fall()
    got |= {j: x.mimic(j, use=c.use, B=3, pid=c.pid).second(z=false) for j in G}
    return [(u - v) % P for u, v in zip(c.add(got), c.z2)] == truth(net, "E", c.pid, K * 3)


def directions(net, G, b, use=("links",), ask=None, plain=None):
    """Records alone: copies prove a second attempt. With links G is read later, and otherwise never."""
    x = Scene(net, G, use, ask=ask)
    c = x.lead().pool()
    cms, padded = c.commit(b)
    r = c.scored(b, b"m", cms, padded)
    got, _, bare = c.on(x.twins(c.p)).proved(r, 1, x.hit, **({} if plain is None else dict(plain=plain)))
    true, _, bare0 = c.proved(r, 0)
    if "links" in use:
        x.fall()
        for j in G:
            q = x.mimic(j).jump(**c.public())
            q.reveal(b=b, msg=b"m", cms=cms, padded=padded)
            got[j] = q.prove(b=b, k=1)
    one, two = c.unseal(r, 0, true, bare0), c.unseal(r, 1, got, bare)
    a = lambda k, i: np.array(net.truth["a", c.pid, b, k, i])
    return all([u - v for u, v in zip(entries(one[i]), entries(two[i]))] == (a(0, i) - a(1, i)).tolist() for i in active(b))


def toss(net, G, b, goal="score"):
    """Copies from before the toss resume after the read, on a list with another root."""
    x = Scene(net, G)
    c = x.lead()
    c.engine(list(c.name().values())).rooted()
    d = c.on(x.twins(c.p))
    c.tossed()
    r = c.scored(b, b"m", *c.commit(b))
    x.fall()
    d.roots = c.roots | {G[0]: {l: net.rng.bytes(64) for l in c.roots[G[0]]}}
    d.p |= {j: x.mimic(j, use=c.use, B=3, pid=c.pid, dig=h("dig", c.pid, c.z, c.z2), **{"sent roots": None}) for j in G}
    d.tossed()
    sent = d.commit(b)
    return d.tr != c.tr and (goal == "commit" or bool(d.scored(b, b"m", *sent)["o"]))


def alone(net, G, b, goal):
    """Records alone, with no copy: two active signers are read after a true release. Gives whether the image or the response of the third shows."""
    x = Scene(net, G)
    c, (i,) = x.lead().pool(), set(active(b)) - set(G)
    r = c.scored(b, b"m", *c.commit(b))
    c.release(r)
    x.fall()
    q = {j: x.mimic(j, use=c.use) for j in G}
    if goal == "image":
        cells = (c.sent[i][1] - pad(c.pid, b, i, c.tr, r["sds"][i])[1])[0] % 1024
        w = 8184 * cells - sum(side(i, j) * vector(6, "veil", q[j].key(i, "link veil"), c.pid, b, 0) for j in G)
        return abs(ml.centre(w - net.truth["w", c.pid, b, i][0])).max() <= 8184
    z = c.single[i] - sum(side(i, j) * vector(5, "mask", q[j].key(i, "link mask"), c.vw) for j in G)
    return (z % Q == net.truth["z", c.vw, i]).all()


def shut(net, G, b):
    """Records alone, with a mask for each attempt: copies answer a second attempt, and the terms of G are formed after the read."""
    x = Scene(net, G, ("links", "masks"))
    c = x.lead().pool()
    cms, padded = c.commit(b)
    r = c.scored(b, b"m", cms, padded)
    d = c.on(x.twins(c.p))
    got, scores, _ = d.proved(r, 1, x.hit)
    msg = dict(b=b, k=1, pick=r["pick"][1][1], scores=scores, proofs=c.unseal(r, 1, got, True))
    got = d.each("answer", x.hit, **msg)
    first = c.release(r, 0)
    x.fall()
    for j in G:
        q = x.mimic(j).jump(**c.public())
        q.reveal(b=b, msg=b"m", cms=cms, padded=padded)
        got[j] = q.answer(**msg)
    return all(abs(z).max() < 2 ** 19 for z in (first[1], c.unlock(r, got, **msg)))


def unbound(net, G, b):
    """Copies from after Commit score on a content that G did not bind. Nobody is read."""
    x = Scene(net, G, ("masks",))
    c = x.lead().pool()
    cms, padded = c.commit(b)
    d = c.on(x.twins(c.p))
    r = c.scored(b, b"m", cms, padded)
    return second(net, r, d.scored(b, b"m", cms, moved(padded), r["sds"], x.hit))


def both(net, G, b, again=False):
    """Copies from after Score answer a second attempt of the block, beside the one process of each idle good signer. With again these get Reveal once more."""
    x = Scene(net, G, ("masks",))
    c = x.lead().pool()
    cms, padded = c.commit(b)
    r = c.scored(b, b"m", cms, padded)
    d = c.on(c.p | x.twins(c.p))
    one = c.release(r, 0)
    [c.p[j].reveal(b=b, msg=b"m", cms=cms, padded=padded) for j in G if again]
    return all(abs(z).max() < 2 ** 19 for _, z in (one, d.release(r, 1)))


def rebind(net, G, b, use, how):
    """Idle good signers get Reveal on another content, after they answered or refused a step, beside copies from after Commit. Nobody is read."""
    x = Scene(net, G, use)
    c = x.lead().pool()
    cms, padded = c.commit(b)
    d, r = c.on(c.p | x.twins(c.p)), c.scored(b, b"m", cms, padded)
    first = c.release(r) if how == "answer" else [c.p[j].score(b=b, sds=r["sds"], gates=bytes(32)) for j in G]
    r2 = d.scored(b, b"m", cms, moved(padded), r["sds"])
    return key(x, first, d.release(r2)) if how == "answer" else second(net, r, r2)


def signs_well(net, use):
    x = Scene(net, (), use)
    c, good = x.lead().pool(), 0
    for b in range(3):
        pick, z = c.release(c.scored(b, b"m", *c.commit(b)), b % K)
        sig = ml.finish(x.g.A, x.g.t1, *pick, z)
        good += bool(sig) and ml.verify(x.g.pk, b"m", sig) and not ml.verify(x.g.pk, b"other", sig)
    [x.g.close(i) for i in S]
    return good >= 2 and not net.refused and not any(v for y in x.g.host.values() for p in y.live for v in p.mem.values() if v != p.mem.get("got"))


N56, ONE, IDLE2, LOW, HIGH, ON = ((5,), (6,)), (((5,),), ((4, 5),)), (((1, 2), 2), ((4, 5), 0)), ((1, 2), 2), ((4, 5), 0), ((2, 3), 0)
USES = (), ("links",), ("masks",), ("links", "masks")
ANY = play(later, *IDLE2, ON) + play(later, *IDLE2, goal="score") + play(engine, *IDLE2) + play(directions, *IDLE2)
TABLE = (("variant keys", "the description names listed parcels: two states on one name", play(states, *N56, how="ask")),
         ("variant keys", "it names gates on a secret: a planted key", play(plant, *ONE, how="ask")),
         ("roots in sid", "sid hashes the roots: two states", play(states, *N56, how="roots")),
         ("path", "the path is tested: two states", play(states, *N56, how="path")),
         ("leaf whole", "the leaf holds the whole parcel: two states", play(states, *N56, how="path")),
         ("place formed", "the place is formed: two states", play(states, *N56, how="place")),
         ("depth formed", "the depth is formed: two states", play(states, *N56, how="depth")),
         ("root of dealer", "the root at the place of the dealer: two states", play(states, *N56, how="root")),
         ("gate secret", "the secret in the gate, on copies from after round 3 and from after round 2: a planted key", play(plant, *ONE, guess="none") + play(plant, *ONE, how="two", guess="none") + play(plant, *ONE, use=("listed", "secret"), guess="none")),
         ("beside listed", "gates on a secret stand beside listed parcels only, on early copies with parcels of the coordinator: a planted key", play(early, ((4,), ()), ((2,), (4,)))),
         ("path", "the path, on early copies with parcels of the coordinator: a planted key", play(early, ((4,), ()), ((2,), (4,)), use=("long", "listed", "secret"))),
         ("erase coin, beside listed", "erasure of the coin, and listed parcels: a planted key", play(left, *ONE)),
         ("gate direction", "the secret that the sender encapsulated: a planted key", play(plant, *ONE, guess="got")),
         ("test of gates", "the test of rule 6, on records alone: a planted key", play(plant, *ONE, how="records")),
         *((r, "%s: a planted key" % r, play(plant, *ONE)) for r in ("erase bytes", "erase strings", "erase coins", "erase secrets", "none in store")),
         ("erase at timeout", "erasure at a timeout: a planted key", play(plant, *ONE, how="stall")),
         ("erase at failure", "erasure at a failed test, on false gates or on round 1 sent again: a planted key", play(plant, *ONE, how="fail") + play(plant, *ONE, how="again")),
         ("variant links", "the description names links: the key", play(later, *IDLE2, ON, ask=())),
         ("mac", "the MAC is tested: the key", play(stalled, *IDLE2, how="swap")),
         ("mac covers", "it covers the ciphertext: the key", play(stalled, *IDLE2, how="swap")),
         ("coins number, coins key", "coins name the peer by number or key, beside a corrupt peer: the key", play(later, ((2,), 2, (1,)), ((4,), 0, (5,)))),
         ("keys listed, coins key", "listed keys or the key in the coins, on a draw that is served twice: the key", play(later, *IDLE2, how="again")),
         *((r, "%s: the key" % r, play(later, *IDLE2)) for r in ("erase draw", "erase link coins", "erase link secrets", "erase keys", "pools end")),
         ("erase waiting", "erase waiting: the key", play(stalled, *IDLE2, how="wait")),
         ("keys kept", "the pool keeps the keys of step 1: the key", play(later, *IDLE2, ON, how="fresh")),
         ("both held, key held", "both ciphertexts and the key are held, and a link key that is not held refuses the step (the pair key stands for it): the key", play(stalled, *IDLE2, how="hold")),
         ("both held, key held, period ends all", "these two (an erased key reads as zeros), and the end of a process with no pool: a second score", play(stale, *IDLE2)),
         ("list in string", "the string hashes the list: the key", play(anew, *IDLE2, how="new")),
         ("one each, erase at link", "one ciphertext from each peer, and erasure of the own secret at the link, on stored copies that hold their links: the key", play(relinked, *IDLE2)),
         ("both secrets", "the link key hashes both secrets, with good parties at the higher numbers: the key", play(later, HIGH)),
         ("link engine", "pads of the engine under links, on records alone: all coins", play(engine, *IDLE2)),
         ("link echo", "tags of the echo under links: copies commit on a toss that no good party took", play(toss, *IDLE2, goal="commit")),
         ("link veil", "veils under links, on records alone: the image of one nonce, up to its cell", play(alone, ON, ((1, 3), 0), goal="image")),
         ("link mask", "masks under links, on records alone: the response of one signer", play(alone, ON, ((1, 3), 0), goal="response")),
         ("link pad", "pads of Answer under links, with a mask for each attempt, on records alone: two releases of one block", play(shut, *IDLE2)),
         ("link gate", "gates under links: a second score", play(later, *IDLE2, goal="score")),
         ("link pass", "passes under links, on records alone: differences of directions", play(directions, *IDLE2)),
         ("link gate, link pass, link pad", "gates, passes and pads of Answer, with idle good parties: the key", play(later, *IDLE2)),
         ("link gate, link pass, link pad, link mask", "these and masks, with active good parties: the key", play(later, ON)),
         ("form mask", "the description names the mask, on a key with rule 3: differences of directions", play(directions, *IDLE2, use=(), plain=True)),
         ("form mask", "the same on a key with a mask for each attempt", play(directions, *IDLE2, use=("masks",), ask=(), plain=True)),
         ("k in early", "the attempt in the label of the mask: differences of directions", play(directions, *IDLE2, use=("masks",))),
         ("test at score", "a proof follows a score behind the test of rule 2: a second score", play(unbound, *IDLE2, ((1,), 2))),
         ("idle once", "an idle signer answers once: two releases of one block", play(both, *IDLE2, ((1,), 2))),
         ("refusal uses up", "a refused step uses the block up, under each variant: a second score", sum((play(rebind, *IDLE2, use=u, how="refuse") for u in USES), [])),
         ("answer uses up", "an answer uses the block up, under each variant: the key", sum((play(rebind, *IDLE2, use=u, how="answer") for u in USES), [])),
         ("answer uses up", "the same with a mask for each attempt, on Reveal sent again: two releases of one block", play(both, *IDLE2, ((1,), 2), again=True)))
IDLE = (("own root", "the own root", play(states, *N56, how="own")),
        ("leaf names", "names in the leaf", sum((play(states, *N56, how=w) for w in ("path", "place", "root")), [])),
        ("same whole", "the test on all 64 bytes", play(split, *N56)),
        ("veil whole", "whole values in the veil", play(elsewhere, *N56)),
        ("mac ends", "names in the MAC", play(stalled, *IDLE2, how="mirror")),
        ("coins number", "the number in the coins alone", play(later, ((2,), 2, (1,)), ((4,), 0, (5,)))),
        ("coins key", "the key in the coins alone", play(later, ((2,), 2, (1,)), ((4,), 0, (5,))) + play(later, *IDLE2, how="again")),
        ("keys listed", "listed keys alone", play(later, *IDLE2, how="again")),
        ("one each", "one ciphertext from each peer alone (a link needs the own secret)", play(relinked, *IDLE2) + play(later, *IDLE2, ON, how="new")),
        ("erase at link", "erasure of the own secret at the link alone (the end of the period erases it)", play(relinked, *IDLE2) + play(later, *IDLE2)),
        ("one each, erase at link", "these two together, if the new pool is not hit", play(anew, *IDLE2, how="stored")),
        ("none after", "no ciphertext after step 1 alone", play(later, *IDLE2, ON, how="new")),
        ("none after, one each", "no ciphertext after step 1 and one from each peer, together", play(later, *IDLE2, ON, how="new") + play(later, *IDLE2, ON, how="fresh")),
        ("both secrets", "the second secret, with good parties at the lower numbers", play(later, LOW)),
        ("both held", "the test that both ciphertexts and the key are held, alone", play(stalled, *IDLE2, how="hold") + play(stale, *IDLE2)),
        ("key held", "the refusal of a link key that is not held, alone", play(stalled, *IDLE2, how="hold") + play(stale, *IDLE2)),
        ("period ends all", "the end of a process with no pool alone", play(stale, *IDLE2)),
        *((r, "two of these three, once all periods have ended, with %s kept" % w, play(stale, *IDLE2)) for r, w in (("both held, key held", "the end"), ("both held, period ends all", "the refusal"), ("key held, period ends all", "the test"))),
        ("erase coin", "erasure of the coin alone", play(left, *ONE, use=("listed", "secret"))),
        *((r, r, ANY) for r in ("pair key in link", "numbers in link", "ciphertexts in link")),
        *((r, r + ", for the key, a score, coins or directions", ANY + play(toss, *IDLE2)) for r in ("link echo", "link veil", "link pad", "link mask")),
        ("link gate, link pass", "gates and passes under links, for the key", play(later, *IDLE2)),
        ("link gate, link pass, link pad", "these and pads, for the key with active good parties", play(later, ON)))
OUTSIDE = (("the bytes of the run of G are known: a planted key", play(plant, *ONE, how="known", outside=True)),
           ("copies from before round 2 resume after the read: a planted key", play(plant, *ONE, how="early", outside=True)),
           ("copies from after round 2, on a name that no party of G took: a planted key", play(foreign, *ONE, outside=True)),
           ("the link draws of G are known: the key", play(later, *IDLE2, how="known", outside=True)),
           ("the link draws of G have ten bits: the key", play(later, *IDLE2, how="weak", outside=True)),
           ("links are taken after the fall, and the new pools are copied: the key", play(anew, *IDLE2, how="new", outside=True)))
HONEST = [p for use in ((), ("long",), ("listed",), ("listed", "secret"), ("long", "listed", "secret")) for p in play(keygen, *N56, use=use)]
HONEST += play(signs_well, *((u,) for u in USES))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, HONEST, World)
    must, Process.must = Process.must, lambda s, *tests: None
    got = sum(bool(p(World(i, ("same whole", "veil whole", "test of gates")))) for i, p in enumerate(play(split, *N56)))
    Process.must = must
    check("control: honest holders store a split seed once the tests of key generation are all dropped: %d of 2" % got, got == 2)
    def stays(s, now, then, at="at"):
        s.must(s.mem.get(at) == now)
        s.then = at, then
    turn, Process.turn = Process.turn, stays
    pools = TABLE[[r for r, *_ in TABLE].index("variant links"):]      # key generation erases its run at a failed test, which is a row of its own
    got = [bool(p(World(i))) for *_, plays in pools for i, p in enumerate(plays)]
    Process.turn = turn
    check("where a refused step only keeps its state, plays of the rows on links and pools that work: %d of %d" % (sum(got), len(got)), not any(got))
    for text, plays in OUTSIDE:
        got = sum(bool(p(World(i))) for i, p in enumerate(plays))
        check("outside the premises, under all rules: %s: %d of %d" % (text, got, len(plays)), got == len(plays))
    print("     rows %d, plays %d" % (len(TABLE), sum(len(p) for *_, p in TABLE)))
