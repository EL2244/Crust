"""The plays of late_ramp_inputs.py. Party 1 is corrupt from the start and party 5 falls later, unless a play says otherwise."""
from copy import copy
from _late_ramp_group import *
L = (2, 3, 4)


def truth(G, i, cm, k): return G.cheat.nonce(G.r, G.p[i].history[cm], k)
def zs_of(ms, u=0): return sum(unpack(m["z"], 23).reshape(-1, 1280)[u] for m in ms.values())
def raised(u, k): return pack(u.co.bit[5] | np.eye(8 * NB, dtype=np.int64)[k], 1)
def last(q, bits, value): return q | dict(tags=q["tags"][:-NB - 32] + bits + value)


def opens(G, got, how, j=5, leak=None):
    """Party j falls, unless its leak is there. True if the leak completes a signature on an attempt whose release is waived."""
    leak = leak or G.fall(j, how)
    for co, k, z, cm, at in got if leak else ():
        y = nonce(G, leak, cm, co.hds, S5, k)
        if y is not None and releases(G)[co.lb, k][1] and valid(G, co, k, z + part(G, at, leak if at == j else G.leak[at], co, co.S, k, y)):
            return True


TRICKS = dict(
    true=lambda u, l, q, k: q,
    bare=lambda u, l, q, k: dict(head=q["head"], ks=q["ks"]),
    guess=lambda u, l, q, k: last(q, raised(u, k), u.G.net.rng.bytes(32)),
    raise_=lambda u, l, q, k: last(q, raised(u, k), q["tags"][-32:]),
    mirror=lambda u, l, q, k: last(q, u.co.ms[l]["bits"], u.co.toward(u.co.ms, "values", 5)[l]),
    short=lambda u, l, q, k: q | dict(tags=q["tags"][:-NB - 32]))


def waive(net, trick, r=PLAIN, v=2, how="quiet", second=False, tries=1):
    """Party 5 refuses an attempt. The others are led to answer it, their sessions end, and 5 falls."""
    G, got = Group(net, r, v), []
    for _ in range(80):
        u = Run(G)
        u.go(4)
        ks = [[a, k] for k in u.refused(5) for a in u.co.ks if a < k][:1] if second else [[k] for k in u.refused(5)[:1]]
        if not ks:
            u.end()
            continue
        ask = lambda l: next((m for _ in range(tries) if (m := u.send("respond", l, TRICKS[trick](u, l, u.co.ask(l, ks[0]), ks[0][-1])))), None)
        ms = {l: ask(l) if l in L else u.send("respond", 1, u.co.ask(1, ks[0])) for l in (1, *L)}
        if not all(ms.values()):
            return False
        got.append((u.co, ks[0][-1], zs_of(ms, -1), u.got["commit"][5]["cm"], 5))
        if len(got) == 4:
            return opens(G, got, how)


def own_bit(net, v):
    """No party is corrupt or falls. All five are asked for an attempt that party 5 refused."""
    G = Group(net, v=v, C=())
    for _ in range(60):
        u = Run(G)
        u.go(4)
        for k in u.refused(5)[:1]:
            ms = {l: u.send("respond", l, u.co.ask(l, [k])) for l in S5}
            if not all(ms.values()):
                return False
            if valid(G, u.co, k, zs_of(ms)):
                return releases(G)[u.co.lb, k][1]


def other_sum(net, r, v, how):
    """Party 5 binds another sum and flags there. The others answer on the first sum."""
    G, got = Group(net, r, v), []
    G.gated = False      # where others pass Flag, all seeds have shown, so the tag is open as in section 5
    while len(got) < 4:
        u = Run(G)
        q, co = u.go(2), u.co
        total = net.rng.bytes(len(co.total))
        sid = co.ssid(r, G.g["gid"], co.mu, S5, co.cms, total, co.tg, co.hds)
        q = u.hear("reveal", {j: u.send("reveal", j, q[j] | (dict(total=total) if j == 5 else {})) for j in S5})
        ms = {j: u.send("flag", j, q[j] | (dict(head=head(3, 0, sid)) if j == 5 else {})) for j in S5}
        if not all(ms.values()):
            return False
        if q := u.hear("flag", ms):
            ms = {l: u.send("respond", l, co.ask(l, co.ks[:1])) for l in (1, *L)}
            if not all(ms.values()):
                return False
            got.append((co, co.ks[0], zs_of(ms), u.got["commit"][5]["cm"], 5))
        else:
            u.end()
    return opens(G, got, how)


def dropped(net, how):
    """Party 5 gets a false seed at Flag, which uses its state up, or its host drops the state before Flag. The others answer."""
    G, got = Group(net, BOUND, 3), []
    while len(got) < 24:
        u = Run(G)
        q = u.go(3)
        G.p[5].drop(u.got["commit"][5]["cm"]) if how == "host" else u.send("flag", 5, q[5] | dict(seeds=bytes(48) + q[5]["seeds"][48:]))
        ms = {j: u.send("flag", j, q[j]) for j in (1, *L)}
        if u.hear("flag", ms | {5: ms[1]}):
            ms = {l: u.send("respond", l, u.co.ask(l, u.co.ks)) for l in (1, *L)}
            got += [(u.co, k, zs_of(ms, n), u.got["commit"][5]["cm"], 5) for n, k in enumerate(u.co.ks)]
        u.end()
    return opens(G, got, "memory")


def window(net):
    """Party 5 falls between its Reveal and its Flag, which the premise on erasure leaves out."""
    G, got = Group(net, BOUND, 3), []
    while len(got) < 24:
        u = Run(G)
        q = u.go(3)
        ms = {j: u.send("flag", j, q[j]) for j in (1, *L)}
        if u.hear("flag", ms | {5: ms[1]}):
            ms = {l: u.send("respond", l, u.co.ask(l, u.co.ks)) for l in (1, *L)}
            got += [(u.co, k, zs_of(ms, n), u.got["commit"][5]["cm"], 5) for n, k in enumerate(u.co.ks)]
    return opens(G, got, "window")


def swap(net):
    """Party 6 is corrupt. Parties 1 to 5 commit, 5 shows its cells, and these stand as the part of 6 in a session of 1 to 4."""
    G, got, S = Group(net, C=(6,)), [], [1, 2, 3, 4, 6]
    while len(got) < 4:
        u = Run(G)
        q, co, gid, sd = u.go(2), u.co, G.g["gid"], net.rng.bytes(48)
        sd5 = u.send("reveal", 5, q[5])["sd"]
        move = np.concatenate([co.pad(gid, 6, sd, co.tg, k) - co.pad(gid, 5, sd5, co.tg, k) for k in range(K)])
        co.S, co.cms, co.total = S, co.cms[:256] + co.cm(gid, 6, sd, co.tg), pack(unpack(co.total, BITS) + move, BITS)
        co.sid = co.ssid(G.r, gid, co.mu, S, co.cms, co.total, co.tg, co.hds)
        ms = {j: u.send("reveal", j, dict(head=q[j]["head"], cms=co.cms, total=co.total, S=bitset(S))) for j in S[:4]}
        if not all(ms.values()):
            return False
        q = u.hear("reveal", ms | {6: dict(sd=sd)})
        ones = pack([1] * K, 1)
        six = dict(bits=ones, values=b"".join(co.value(G.leak[6]["keys"][l], co.lb, co.tg, 6, l, ones) for l in S[:4]))
        if q := u.hear("flag", {j: u.send("flag", j, q[j]) for j in S[:4]} | {6: six}):
            got.append((co, co.ks[0], zs_of({l: u.send("respond", l, q[l]) for l in S[:4]}), u.got["commit"][5]["cm"], 6))
        u.end()
    return opens(G, got, "quiet")


def cross(net, v):
    """Each of two lists holds the digest of party 5 under the other tag. The others reveal, and 5 falls while they wait.
    True if the input of each challenge is the sum under the other tag plus values that were public before the fall, and the others answer one challenge. No signature comes of it."""
    G, pairs = Group(net, v=v), []
    for _ in range(5):
        a, b = Run(G), Run(G)
        a.go(2), b.go(2)
        for u, o in ((a, b), (b, a)):
            u.mix = u.got["commit"] | {5: o.got["commit"][5]}
            q = u.co.committed(replies=[G.seal(j, m) for j, m in u.mix.items()], msg=MSG)
            u.sd = {j: u.send("reveal", j, q[j]) for j in (1, *L)}
        pairs.append((a, b))
    leak = G.fall(5)
    for a, b in pairs:
        co, ones = a.co, pack([1] * K, 1)
        q, _ = (u.hear("reveal", u.sd | {5: dict(sd=H("seed", leak["tokens"][u.mix[5]["cm"]], n=48))}) for u in (a, b))
        ms = {j: a.send("flag", j, q[j]) for j in (1, *L)}
        if not all(ms.values()):
            return False
        five = dict(bits=ones) | (dict(values=b"".join(co.value(leak["keys"][l], co.lb, co.tg, 5, l, ones) for l in (1, *L))) if v == 2 else {})
        if (q := a.hear("flag", ms | {5: five})) and all(a.send("respond", l, q[l]) for l in L):
            k = co.ks[0]
            own = lambda u: sum(unpack(u.mix[j]["sw"], BITS).reshape(K, -1)[k] - co.pad(G.g["gid"], j, u.sd[j]["sd"], u.co.tg, k) for j in (1, *L))
            read = lambda u, o: opened(co.cells(G.g["gid"], S5, u.co.total, u.co.sds.values(), u.co.tg, k) - own(u) + own(o), T)
            return all(near(read(u, o), sum(image(G.g["a"], truth(G, j, m["cm"], k)) for j, m in o.got["commit"].items()), 2**16) for u, o in ((a, b), (b, a)))


def late(net, how):
    """Sessions open at time 0, party 5 is named at time 1, and its leak comes one delay later. It gives values on bits that 5 did not set.
    With loud the leak comes at time 1. With read it is one read of memory at time 1, and no message goes to 5 after it. With unread there is no leak before Respond, and the values are guesses."""
    G, quick = Group(net, clock=True), how in ("loud", "read", "unread")
    us = [Run(G) for _ in range(16)]
    for u in us:
        u.go(3)
        u.ms = {j: u.send("flag", j, u.q[j]) for j in ((1, 5) if how == "flag" else S5)}
    net.now = 1
    quick or G.name(5)
    net.now = 1 if quick else DELAY - 15
    for u in us:
        u.ms |= {l: u.send("flag", l, u.q[l]) for l in L if how == "flag"}
        [G.p[l].acked(u.got["commit"][l]["cm"]) for l in L]
        u.hear("flag", u.ms)
    net.now, net.skew = 1 if quick else DELAY + 1, DELAY * (how == "skew")
    for l in L:
        G.p[l].asleep = DELAY * (how == "asleep")
    leak, got = how != "unread" and G.fall(5, dict(loud="any", read="read").get(how, "delayed")), []
    keys = leak["keys"] if leak else {1: G.leak[1]["keys"][5]} | {l: net.rng.bytes(32) for l in L}
    for u in us:
        for k in u.refused(5)[:1]:
            ms = {l: u.send("respond", l, last(u.co.ask(l, [k]), raised(u, k), u.co.value(keys[l], u.co.lb, u.co.tg, 5, l, raised(u, k)))) for l in (1, *L)}
            if not all(ms.values()):
                return False
            got.append((u.co, k, zs_of(ms), u.got["commit"][5]["cm"], 5))
    return opens(G, got, "read", leak=leak)


def shown(G, m, nm, tag, p=None):
    """The cells of one state of party 5, from a Reveal on a list of made-up digests."""
    sd = (p or G.p[5]).reveal(via="cheat", head=head(2, 0, nm), S=bitset(S5), cms=G.net.rng.bytes(256) + m["cm"], total=bytes(192 * BITS * K))
    return sd and opened(unpack(m["sw"], BITS)[:1536] - G.cheat.pad(G.g["gid"], 5, sd["sd"], tag, 0), 1)


def twins(net, how):
    """Party 5 is asked twice to commit on one list: again, after a second offer (place), or at a copy of its host that was made between Offer and Commit (copy)."""
    G = Group(net)
    name, p = G.cheat.start(S5)[5]["name"], G.p[5]
    hds = net.rng.bytes(256) + p.offer(via="cheat", name=name)["hd"]
    twin = p
    if how == "copy":
        twin = copy(p)
        vars(twin).update({k: copy(x) for k, x in vars(p).items() if isinstance(x, (dict, set, list))})
    ask = lambda p: p.commit(via="cheat", head=head(1, 0, name[16:]), S=bitset(S5), hds=hds)
    a = ask(p)
    how == "place" and p.offer(via="cheat", name=name)
    b, tag = ask(twin), G.cheat.tag(G.g["gid"], S5, hds)
    return b and near(shown(G, a, name[16:], tag) - shown(G, b, name[16:], tag, twin), net.states[a["cm"]]["w"][0] - net.states[b["cm"]]["w"][0], 2**14)


def base_commit(net):
    G = Group(net)
    name = G.cheat.start(S5)[5]["name"]
    m = G.p[5].plain(via="cheat", name=name)
    return m and near(shown(G, m, name[16:], b""), net.states[m["cm"]]["w"][0], 2**14)


def early_bit(net):
    """Party 2 gets a false seed for party 5, which has not revealed, and sends its bits."""
    G = Group(net)
    u = Run(G)
    q = u.go(2)
    q = u.hear("reveal", {j: u.send("reveal", j, q[j]) for j in (1, *L)} | {5: dict(sd=bytes(48))})
    return u.send("flag", 2, q[2])


def alone(net):
    """A row that leaves one honest signer. Its response shows with no mask."""
    G = Group(net, LONE, C=(1, 2, 3, 4))
    for _ in range(10 * G.up):
        u = Run(G)
        if u.go(4):
            k, co, cm = u.co.ks[0], u.co, u.got["commit"][5]["cm"]
            z = zs_of({5: u.send("respond", 5, u.q[5])}) + sum(wide("mask", G.leak[j]["keys"][5], co.lb + le(k), 1280) for j in G.C)
            return not ((6 * (z - net.states[cm]["y"][k][:1280]) - times(co.picked[k][3], share(G.r, G.p[5].pieces, S5)[:1280])) % Q).any()


def long_rest(net):
    for _ in range(40):
        G = Group(net, NEAR, C=(), tries=1)
        if any(ok and not all(checked(share(NEAR, G.p[i].pieces, S).tobytes(), NEAR["V"], V0) for S in combinations(ALL, T) if i in S) for i, ok in G.loaded.items()):
            return True


def ages(net, how):
    """Two parties fall in the life of each of three keys. The lasting keys of the first four open the recorded key generation of the third."""
    same, seeds, dk = how == "keys" or not Role(net, "caller").forms("one description for a seed"), None, {}
    for v, who in zip((2, 2, 2) if how == "keys" else (0, 1, 2), ((1, 2), (3, 4), (6, 7))):
        G = Group(net, v=v, C=who, seeds=seeds)
        if not all(G.leak.values()):
            return False
        seeds = G.seeds if same else None
        dk |= {j: enrol(net, x["seed"])[0] for j, x in G.leak.items()}
    did, s = G.g["did"], 0
    view = flow(64, "view", did, G.one)
    for m, U in enumerate(SETS):
        if set(U) & G.C:
            s = s + G.leak[min(set(U) & G.C)]["pieces"][U]
            continue
        d, h = U[:2]
        r = G.cheat.pair_key(did, view, d, h, net.decaps(dk[h], G.one[d]["cts"][h]), net.decaps(dk[d], G.one[h]["cts"][d]))
        s = s + piece(G.r, xor(G.two[d]["sealed"][m, h], H("seal", r, le(m, 8), n=32)), G.g["salt"], m)
    return forge(G.g, s[:1280], net.rng)


# ---- an honest coordinator ----
def named(net): G = Group(net, C=()); signs(G); return G.co.blamed in G.good
def stalls(net, r=PLAIN, v=2): G = Group(net, r, v, C=()); return not signs(G) and G.co.blamed is None


def false_value(net, r=PLAIN, v=2, at="flag", field="values"):
    G = Group(net, r, v)
    signs(G, hooks={at: lambda u, got: [G.seal(1, got[0][2] | {field: net.rng.bytes(32 * (T - 1))})] + got[1:]})
    return G.co.blamed in G.good


def singled(net, lie=True):
    """Party 1 sends a false value toward party 3 alone. True if 3 alone stops at Respond and nobody is named."""
    G = Group(net)
    bend = lambda m: m | dict(values=m["values"][:32] + net.rng.bytes(32) + m["values"][64:])
    for _ in range(20):
        u = Run(G, G.co, hooks=dict(flag=lambda u, got: [G.seal(1, bend(got[0][2]))] * lie + got[lie:]))
        u.all()
        if "respond" in u.got:
            return [j for j, m in u.got["respond"].items() if not m] == [3] and G.co.blamed is None


def steal(u, got, via="cheat"):
    """The handles are used first on another list, by another coordinator unless via names the link of this one."""
    [u.G.p[j].commit(via=via, head=head(1, 0, u.co.nm), S=bitset(S5), hds=u.G.net.rng.bytes(64) + b"".join(m["hd"] for _, _, m in got[1:])) for j in S5[1:]]
    return got


def resent(net, store=True):
    """Another coordinator uses the handles first. Hosts may store their replies."""
    G = Group(net, store=store)
    done = signs(G, hooks=dict(offer=steal))
    return G.co.blamed in G.good if store else not done


def stale(net):
    """The coordinator puts handles in two lists, against row C4 of proofs/masked-images.md, and hosts store their replies.
    True if the replies to the first list enter the second, their signers reveal under another ssid, the session ends and nobody is named."""
    G = Group(net, store=True)
    u = Run(G, G.co, hooks=dict(offer=lambda u, got: steal(u, got, u.co.name)))
    ends, got = not u.go(3), u.got.get("reveal", {})
    return ends and G.co.blamed is None and all(got.get(j) and got[j]["head"] != head(2, j, u.co.sid) for j in S5[1:])


def spoil(net):
    """Another coordinator copies the head of Flag and sends false seeds first."""
    G = Group(net, C=())
    return not signs(G, hooks=dict(reveal=lambda u, got: ([G.p[j].flag(via="cheat", head=head(3, 0, u.co.sid), seeds=bytes(48 * T)) for j in S5], got)[-1]))
