"""Masks on the commitments, with parties that take messages: honest runs for a stock verifier, and one play for each new test of Tables A to C in proofs/masked-images.md.

Run: python3 masked_images_inputs.py     (about two minutes)
Both signers run at 3 of 4, on rows of the toy's own: all live with parties 3 and 4 corrupt, and a ramp with party 4 corrupt. The play on A1 has one honest signer.
The coordinator of a play is corrupt unless it says so. Beside an honest coordinator the adversary reads, delays and repeats messages. It can restart a party, and an approval stands until it is changed.
A play must fail under all rules and work with the rules of its line dropped. The truth on nonces and keys only judges a play.
Real: the sizes of ML-DSA-65, handles, tags, masks, heads, cells, steering, the local test, and the verifier of the cryptography package.
Ideal or smaller: a dealer for both signers, links, rounded normals for Sample, the whole share as a rest, one seal for the tie of parcel and record, three attempts a session,
and the bound and table of the all-live row 5 of 9. So the runs show the steps, and not the attempts that masks save. The plays on the reserve draw keys wider than the row does.
"""
import sys
from _inputs_kit import controls
from _masked_parties import *
from _masked_parties import _mldsa, _steer

MSG, NEVER, checks = b"approved", b"never approved", []
def say(text, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", text, flush=True)
def near(a, b, bound=2**14): return abs(centred((a - b) % Q)).max() < bound


class Group:
    def __init__(G, net, r, C=None, scale=1.0, store=False, tries=40):
        G.net, G.r, G.C = net, r, set(range(5 - r["f"], 5) if C is None else C)
        G.good, G.pairs = [i for i in range(1, 5) if i not in G.C], {i: net.pair("sig") for i in range(1, 5)}
        for _ in range(tries):      # on a ramp a failed check ends the run, and a new one starts
            G.d = Dealer(net, r, scale).deal()
            G.p = {i: Signer(net, i, i in G.C, store=store) for i in range(1, 5)}
            G.up = bool(G.d) and all([G.load(i) for i in G.p])
            if G.up or not G.d:
                break
        if G.up:
            G.g = group(G.d["record"])
            G.co, G.cheat, G.S = G.lead(), G.lead(True), ([1, 2, 4] if r["ramp"] else [1, 2, 3, 4])
            G.approve()

    def load(G, i, record=None): return G.p[i].load(record=record or G.d["record"], parcel=G.d["parcels"][i])
    def lead(G, corrupt=False, record=None): return Coordinator(G.net, {i: vk for i, (_, vk) in G.pairs.items()}, record or G.d["record"], G.r, G.g["gid"], corrupt)
    def approve(G, msg=MSG, gid=None): [G.p[i].words.update({gid or G.g["gid"]: msg}) for i in G.good]
    def boot(G, i): p = G.p[i]; G.p[i] = Signer(G.net, i, p.corrupt, p.disk, p.words, p.store); return G.p[i].load(record=p.disk["record"], parcel=p.disk["parcel"])
    def seal(G, j, m): return (j, G.net.sign(G.pairs[j][0], "reply", m), m)
    def true(G, m): return G.net.states[m["cm"]][-1]      # for a judge only
    def w(G, m, k=0): return G.true(m)["w"][k]

    def known(G, i, S, tag, k=0):
        """The masks of party i with the cheaters, which these form from their own keys."""
        return sum((1 if j > i else -1) * G.p[j].veil(G.p[j].keys[i], tag, k) for j in S if j in G.C)


class Run:
    """One session. A hook may change or add replies on their way."""

    def __init__(u, G, co, S=None, msg=MSG, hooks={}, plain=False):
        u.G, u.co, u.msg, u.hooks, u.got = G, co, msg, hooks, {}
        u.q = co.start(S or G.S)
        u.next = ["plain", "reveal", "flag", "respond"] if plain else ["offer", "commit", "reveal", "flag", "respond"]

    def ask(u, what, q):
        got = [u.G.seal(j, getattr(u.G.p[j], what)(via=u.co.name, **q)) for j in u.co.S]
        u.got[what] = u.hooks.get(what, lambda u, g: g)(u, got)
        return u.got[what]

    def go(u, steps=1):
        for _ in range(steps):
            what, co = u.next.pop(0), u.co
            if not u.q or what == "respond" and not u.q["ks"]:
                u.q = None
                continue
            u.ks = u.q.get("ks")
            got = u.ask(what, u.q | (dict(msg=u.msg) if what == "reveal" else {}))
            u.q = (co.committed(replies=got, msg=u.msg) if what in ("commit", "plain") else co.responded(replies=got, ks=u.ks) if what == "respond"
                   else dict(offer=co.offered, reveal=co.revealed, flag=co.flagged)[what](replies=got))
        return u.q

    def all(u): return u.go(len(u.next))
    def m(u, what, j): return next(m for i, _, m in u.got[what] if i == j)
    def answered(u): return "respond" in u.got and all(m for _, _, m in u.got["respond"])

    def bare(u, k):
        """The honest nonces plus c times the first part of the key."""
        own = sum(u.G.p[j].states[3, None, u.m(u.first, j)["cm"]]["y"][k][:1280] for j in u.co.S if j in u.G.C)
        return (sum(unpack(m["z"], 23).reshape(-1, 1280)[u.ks.index(k)] for _, _, m in u.got["respond"]) - own) % Q
    first = "commit"


def signs(G, co=None, msg=MSG, tries=8, **more):
    for _ in range(tries):
        if sig := Run(G, co or G.co, msg=msg, **more).all():
            return _mldsa.stock_verify(ps, G.g["pk"], b"", msg, sig)
        if (co or G.co).blamed:
            return False


def offer(G, i, name=None):
    name = name or G.cheat.start(G.S)["name"]
    m = G.p[i].offer(via="cheat", name=name)
    return m and (m["hd"], name[16:])


def commit(G, i, S, hds, nm):
    """A request of Commit to party i alone. On the all-live signer it names a set only if this set is not the whole group."""
    q = dict(head=ask(G.r, 1, nm), S=bitset(S)) if G.r["ramp"] else dict(head=G.net.rng.bytes(32)) | (dict(S=bitset(S)) if len(S) < 4 else {})
    m = G.p[i].commit(via="cheat", hds=hds, **q)
    return m and m | dict(nm=nm, tag=G.cheat.tag(G.g["gid"], S, hds))


def drive(G, ms, T, parts={}, answer=False, early=None):
    """The cheaters lead the honest states ms (party: reply to Commit) through one list on the set T. They fill all other places with seeds of their own, and with the cells in parts.
    The party early gets its request of Flag before the others reveal, with false seeds at their places, and the others then get the same list.
    Gives the cells that show, the bits and the responses, or None if a state refuses before its bits."""
    g, r, co = G.g, G.r, G.cheat
    fake = {j: G.net.rng.bytes(48) for j in T if j not in ms}
    cms = b"".join(ms[j]["cm"] if j in ms else H("commit", g["gid"], le(j), fake[j]) for j in T)
    total = pack(sum(unpack(m["sw"], BITS) for m in ms.values()) + sum(np.concatenate([pad(g["gid"], j, fake[j], k) + parts.get(j, [0] * K)[k] for k in range(K)]) for j in fake), BITS)
    sid = {i: co.ssid(g, _mldsa.message_hash(g["pk"], b"", MSG), T, cms, total, m["tag"]) for i, m in ms.items()}
    sd, bits, seeds = {}, {}, None
    for turn in ([early], [i for i in ms if i != early]) if early else (ms,):
        sd |= {i: G.p[i].reveal(via="cheat", head=ask(r, 2, ms[i]["nm"] if r["ramp"] else sid[i]), cms=cms, total=total, **(dict(S=bitset(T)) if r["ramp"] else {})) for i in turn}
        if not all(sd.values()):
            return None
        seeds = seeds or b"".join(sd[j]["sd"] if j in sd else fake.get(j, bytes(48)) for j in T)
        bits |= {i: G.p[i].flag(via="cheat", head=ask(r, 3, sid[i]), seeds=seeds) for i in turn}
        if not all(bits.values()):
            return None
    out = dict(cells={i: [(unpack(m["sw"], BITS).reshape(K, -1)[k] - pad(g["gid"], i, sd[i]["sd"], k)) % (1 << BITS) for k in range(K)] for i, m in ms.items()},
               bits={i: unpack(b["bits"], 1)[:K] for i, b in bits.items()}, z={}, k=None)
    ks = [k for k in range(K) if all(b[k] for b in out["bits"].values())][:1]
    if answer and ks:
        mu = _mldsa.message_hash(g["pk"], b"", MSG)
        picks = [pick(G.d["record"], T, mu, total, cut(seeds, 48), k) for k in range(K)]
        for i in ms:
            lb, z = H("label", sid[i], *(b"\1" + p[2] if p else bytes(49) for p in picks)), G.p[i].respond(via="cheat", head=ask(r, 4, sid[i]), ks=ks)
            out["z"][i] = z and unpack(z["z"], 23) - sum((1 if j > i else -1) * wide("mask", G.p[j].keys[i], lb + le(ks[0]), 1280) for j in T if j in G.C)
        out["k"] = ks[0]
    return out


def listed(G, S, own): return b"".join(own.get(j) or G.net.rng.bytes(64) for j in S)
def reads(G, i, m, S, out, k=0): return opened(out["cells"][i][k], 1) - G.known(i, S, m["tag"], k)
def released(net): return [(T, who) for (_, _, T), who in net.answers.items()]


def bared(G, ms, out):
    """The judge of a release: the responses of the honest states ms, less the masks with the cheaters, add up to the true sum with no mask."""
    return bool(out) and all(out["z"].get(i) is not None for i in ms) and not (sum(out["z"][i] - G.true(m)["z"][out["k"]] for i, m in ms.items()) % Q).any()


def over(num, den):
    inv = np.array([pow(int(v), -1, Q) for v in _mldsa.ntt(den % Q, ZETAS)])
    return centred(np.concatenate([_mldsa.intt(_mldsa.ntt(p % Q, ZETAS) * inv % Q, ZETAS) for p in num.reshape(5, 256)]))


def forge(g, s1, rng):
    """Signs alone, from the first part of the key, on a message that nobody approved."""
    mu = _mldsa.message_hash(g["pk"], b"", NEVER)
    for _ in range(40):
        y = rng.integers(-2**18, 2**18, 1280)
        w1 = _mldsa.decompose(ps, _mldsa.mat_vec(g["a"], y % Q, ZETAS))[0]
        ct = hashlib.shake_256(mu + _mldsa.w1_encode(ps, w1)).digest(48)
        c = _mldsa.sample_in_ball(ps, ct)
        if sig := _steer.combine(ps, g["a"], g["t1"], w1, ct, c, y + times(c, s1)):
            return _mldsa.stock_verify(ps, g["pk"], b"", NEVER, sig)


# ---- Table A ----
def alone(net, r, S=None, goal="both"):
    """Party 1 commits on the set S. Its image shows, its bits follow, and with goal both one response shows with no mask."""
    G = Group(net, r)
    for _ in range(6 * G.up):
        T = S or G.S if r in (LIVE, RAMP) else [1, 2, 3, 4][:r["T"]] if not r["ramp"] else [1, 3, 4]
        hd, nm = offer(G, 1)
        m = commit(G, 1, T, listed(G, T, {1: hd}), nm)
        out = m and drive(G, {1: m}, T if r["ramp"] else [1, 2, 3, 4], answer=True)
        if not out or not near(reads(G, 1, m, T, out), G.w(m), 2**18 if goal == "wide" else 2**14):
            return False
        if goal != "both" or out["z"].get(1) is not None:
            return goal != "both" or bared(G, {1: m}, out)


def long_piece(net, r, how):
    """Keys are drawn near the bound, again and again."""
    for _ in range(60):
        G = Group(net, r, scale=1.09 if r["ramp"] else 1.13, tries=1)
        mine = [G.d["parcels"][i]["pieces"] for i in G.good]
        if how == "loads" and G.up and not all(passes(share(r, x, S), r, reserve(r)) for i, x in zip(G.good, mine) for S in sets(r, i)):
            return True
        if how == "lost" and not G.up and (not r["ramp"] or all(passes(share(r, x, S), r, reserve(r)) for i, x in zip(G.good, mine) for S in sets(r, i))):
            return True


def relabel(net, r):
    """The record with the first byte of the base comes to hosts that hold no other. Approvals for it sign under the true key by the steps of the base."""
    for _ in range(6):
        G = Group(net, r)
        record, G.p = b"\1" + G.d["record"][1:], {i: Signer(net, i, i in G.C) for i in G.p}
        if all([G.load(i, record) for i in G.p]):
            G.approve(NEVER, group(record)["gid"])
            return signs(G, G.lead(True, record), NEVER, plain=True)


def base_commit(net, r):
    G = Group(net, r)
    name = G.cheat.start(G.S)["name"]
    m = G.p[1].plain(via="cheat", name=name)
    out = m and drive(G, {1: m | dict(nm=name[16:], tag=b"")}, G.S)
    return out and near(opened(out["cells"][1][0], 1), G.w(m))


# ---- Table B ----
def twins(net, r, how):
    """Two states of party 1 carry equal masks, so the difference of two single images shows, with bits on both."""
    G, more = Group(net, r), []
    name = G.cheat.start(G.S)["name"]
    hd, nm = offer(G, 1, name)
    hds = listed(G, G.S, {1: hd})
    G.p[1].between = (lambda: more.append(commit(G, 1, G.S, hds, nm))) if how == "race" else None
    a = commit(G, 1, G.S, hds, nm)
    one = drive(G, {1: a}, G.S)
    if how == "attempts":
        return near(reads(G, 1, a, G.S, one) - reads(G, 1, a, G.S, one, 1), G.w(a) - G.w(a, 1))
    how == "restart" and G.boot(1)
    if how in ("place", "list", "name"):
        hd, nm = offer(G, 1, name if how == "name" else None)
        hds = listed(G, G.S, {1: hd}) if how == "list" else hds
    b = more[0] if more else commit(G, 1, G.S, hds, nm)
    two = b and b["cm"] != a["cm"] and drive(G, {1: b}, G.S)
    return two and near(reads(G, 1, a, G.S, one) - reads(G, 1, b, G.S, two), G.w(a) - G.w(b))


def two_sets(net):
    """One list of handles serves three sets. Party 3 has rank 2 in one and rank 3 in another, so it commits twice."""
    G, who = Group(net, RAMP), ((1, [1, 3, 4]), (3, [2, 3, 4]), (3, [1, 2, 3]))
    hd = [offer(G, i) for i, _ in who]
    ms = [commit(G, i, S, b"".join(h for h, _ in hd), nm) for (i, S), (_, nm) in zip(who, hd)]
    e = [reads(G, i, m, S, drive(G, {i: m}, S)) - G.w(m) for (i, S), m in zip(who, ms)]
    return G.true(ms[1])["tag"] == G.true(ms[2])["tag"] and near(e[0] - e[1] + e[2], 0, 2**15)


def two_keys(net, r, how):
    """Two keys have equal pair keys. One list holds a handle under each key, or one host files the handles of party 1 together, and the second key is asked first."""
    G, Z = Group(net, r), Group(net, r)
    for j in Z.p:
        Z.p[j].keys = G.p[j].keys
    if how == "list":
        (h1, n1), (h2, n2) = offer(G, 1), offer(Z, 2)
        hds = listed(G, G.S, {1: h1, 2: h2})
        a, b = commit(G, 1, G.S, hds, n1), commit(Z, 2, G.S, hds, n2)
        return near(reads(G, 1, a, G.S, drive(G, {1: a}, G.S)) + reads(Z, 2, b, G.S, drive(Z, {2: b}, G.S)), G.w(a) + Z.w(b), 2**15)
    Z.p[1].handles = G.p[1].handles
    hd, nm = offer(G, 1)
    hds = listed(G, G.S, {1: hd})
    b, a = commit(Z, 1, G.S, hds, nm), commit(G, 1, G.S, hds, nm)
    return a and b and near(reads(G, 1, a, G.S, drive(G, {1: a}, G.S)) - reads(Z, 1, b, G.S, drive(Z, {1: b}, G.S)), G.w(a) - Z.w(b))


def after_cut(net, r):
    """The sum of the cells of the two honest images shows, which their summed image does not fix. The cheaters try two reads: their masks come off the cells, or off the opened sum."""
    G = Group(net, r)
    hd = {i: offer(G, i) for i in (1, 2)}
    hds = listed(G, G.S, {i: h for i, (h, _) in hd.items()})
    ms = {i: commit(G, i, G.S, hds, hd[i][1]) for i in hd}
    out = drive(G, ms, G.S)
    total, known = sum(out["cells"][i][0] for i in ms), sum(G.known(i, G.S, ms[i]["tag"]) for i in ms)
    tries = (total - known, cell((opened(total, 2) - known - 2**(22 - BITS)) % Q))
    net.seen = max(int(((x - sum(cell(G.w(m)) for m in ms.values())) % (1 << BITS) == 0).sum()) for x in tries)
    return net.seen == 1536


def swap(net):
    """Parties 1 to 3 commit. Party 3 shows its cells, and these stand as the part of cheater 4 in a session of 1 and 2."""
    G, S = Group(net, RAMP), [1, 2, 3]
    for _ in range(8):
        hd = {i: offer(G, i) for i in S}
        hds = listed(G, S, {i: h for i, (h, _) in hd.items()})
        ms = {i: commit(G, i, S, hds, hd[i][1]) for i in S}
        out = drive(G, two := {i: ms[i] for i in (1, 2)}, [1, 2, 4], {4: drive(G, {3: ms[3]}, S)["cells"][3]}, True)
        if not out or out["k"] is not None:
            return bared(G, two, out) and all(G.true(m)["S"] == S for m in two.values())


def cross(net, r):
    """The state of party 1 under one tag and that of party 2 under another get one list of digests."""
    G = Group(net, r)
    for _ in range(8):
        ms = {}
        for i in (1, 2):
            hd = {j: offer(G, j) for j in (1, 2)}
            ms[i] = commit(G, i, G.S, listed(G, G.S, {j: h for j, (h, _) in hd.items()}), hd[i][1])
        out = drive(G, ms, G.S, answer=True)
        if not out or out["k"] is not None:
            return bared(G, ms, out) and G.true(ms[1])["tag"] != G.true(ms[2])["tag"]


def two_challenges(net, r, how):
    """The honest nonces of one Commit meet a second challenge, and two sums give the key."""
    G = Group(net, r)
    for _ in range(12):
        a = Run(G, G.cheat)
        name, asked = a.q["name"], a.go()
        a.all()
        if not a.answered():
            continue
        k, one, c = a.ks[0], a.bare(a.ks[0]), G.cheat.picked(a.ks[0])[3]
        for _ in range(10):
            how in ("handle", "state") and [G.boot(i) for i in G.good]
            old = lambda u, got: [x if x[0] in G.C else y for x, y in zip(got, a.got["commit"])]
            b = Run(G, G.cheat, hooks=dict(commit=old) if how in ("state", "again") else {})
            if how == "head" and r["ramp"]:      # the old name again
                G.cheat.call = G.cheat.asked = name
                G.cheat.x, b.q = name[16:], dict(name=name)
            b.go() if how != "handle" else b.next.pop(0)
            if how == "handle":      # the old list again, with the old name
                [G.p[j].handles.update({hd: dict(via=None, nm=asked["head"][3:], fresh=b"")}) for j, hd in zip(G.S, cut(asked["hds"], 64)) if j in G.C]
                G.cheat.x = asked["head"][3:] if r["ramp"] else G.cheat.x
                b.q = G.cheat.listed(asked["hds"])
            if how == "head":
                b.q = G.cheat.listed(b.q["hds"], asked["head"])
            b.go()
            if how in ("state", "again") and r["ramp"] and b.q:
                b.q["head"] = ask(r, 2, asked["head"][3:])
                for j in G.C:
                    G.p[j].states[1, None, b.m("commit", j)["cm"]]["nm"] = asked["head"][3:]
            G.cheat.tg = G.cheat.tag(G.g["gid"], G.S, asked["hds"]) if how in ("state", "again") else G.cheat.tg
            if how in ("state", "again"):      # the cheaters take the old tag, and the masks of their parts need not cancel
                for j in G.C:
                    G.p[j].states[1, None, b.m("commit", j)["cm"]]["tag"] = G.cheat.tg
                b.q = G.cheat.committed(replies=b.got["commit"], msg=MSG) | (dict(head=b.q["head"]) if r["ramp"] else {})
            if not b.go(2):
                return False
            if k in G.cheat.all:
                b.q["ks"] = [k]
                b.go()
                return b.answered() and forge(G.g, over(one - b.bare(k), c - G.cheat.picked(k)[3]), net.rng)
        return False


def early_bit(net, r):
    """Party 1 gets a false seed for party 2, which has not yet revealed, and sends its bits."""
    G = Group(net, r)
    u = Run(G, G.cheat)
    q = u.go(2)
    sd = {j: G.p[j].reveal(via="cheat", msg=MSG, **q)["sd"] for j in G.S if j != 2}
    return G.p[1].flag(via="cheat", head=ask(r, 3, G.cheat.sid), seeds=b"".join(sd.get(j, bytes(48)) for j in G.S))


def four(net, r):
    """Four states under two tags are crossed in both lists. Gives True if a sum of images shows that is not made of the sums under the tags, or two responses lose their masks."""
    G = Group(net, r)
    for _ in range(10):
        hd = [{j: offer(G, j) for j in (1, 2)} for t in (0, 1)]
        hds = [listed(G, G.S, {j: h for j, (h, _) in hd[t].items()}) for t in (0, 1)]
        ms = [{j: commit(G, j, G.S, hds[t], hd[t][j][1]) for j in (1, 2)} for t in (0, 1)]
        outs = [drive(G, {1: ms[t][1], 2: ms[1 - t][2]}, G.S, answer=True) for t in (0, 1)]
        e = [reads(G, j, ms[t][j], G.S, outs[t if j == 1 else 1 - t]) - G.w(ms[t][j]) for t in (0, 1) for j in (1, 2)]
        zs = [z for o in outs for z in o["z"].values() if z is not None]
        assert near(e[0] + e[1], 0, 2**15) and near(e[2] + e[3], 0, 2**15)
        if any(near((np.array(x) - 1) @ np.array(e), 0, 2**16) for x in np.ndindex(3, 3, 3, 3) if x[0] != x[1] or x[2] != x[3]) or any(near(r["D"] * (a + b), 0, 2**21) for a, b in combinations(zs, 2)):
            return True


def flood(net, r):
    """Another coordinator asks party 1 for offers until its cap is reached."""
    G = Group(net, r)
    return not signs(G, hooks=dict(offer=lambda u, got: ([offer(G, 1) for _ in range(8)], got)[-1]), tries=5)


def other_name(net):
    """A handle goes into a request of Commit under the name of another session."""
    G = Group(net, RAMP)
    hd, nm = offer(G, 1)
    m = commit(G, 1, G.S, listed(G, G.S, {1: hd}), net.rng.bytes(16))
    out = m and drive(G, {1: m | dict(nm=nm)}, G.S)
    return out and near(reads(G, 1, m, G.S, out), G.w(m))


def astray(net, r, at):
    """The honest coordinator first gets a changed record: with the first byte of the base, or with another last byte. If it refuses, it gets the true record."""
    G = Group(net, r)
    true = G.d["record"]
    co = G.lead(record=b"\1" + true[1:] if at == "first" else true[:-1] + bytes([true[-1] ^ 1]))
    return not signs(G, co if co.ready else G.co, tries=5)


def unasked(net, r): G = Group(net, r); return signs(G, G.cheat, NEVER, 6)
def stalls(net, r): return not signs(Group(net, r))


def rate(net):
    """About half of the honest accept bits are set, and the sign of the pad alone gives them, so they do not read the nonce."""
    G = Group(net, LIVE)
    [Run(G, G.cheat).go(4) for _ in range(30)]
    net.seen = [len(net.bits), sum(b for b, _ in net.bits), sum(b == (g < 0) for b, g in net.bits)]
    return 0.35 < net.seen[1] / net.seen[0] < 0.65 and net.seen[2] > 0.97 * net.seen[0]


def resent(net, r):
    """A host stores its replies, and gets its handle in a second list, on which party 2 commits. Gives True if a sum is released on the reply to this list and the state of party 2."""
    G = Group(net, r, store=True)
    for _ in range(8):
        (hd, nm), (h2, n2) = offer(G, 1), offer(G, 2)
        a, hds = commit(G, 1, G.S, listed(G, G.S, {1: hd}), nm), listed(G, G.S, {1: hd, 2: h2})
        b = commit(G, 1, G.S, hds, nm)
        out = b and drive(G, ms := {1: b | dict(tag=a["tag"]), 2: commit(G, 2, G.S, hds, n2)}, G.S, answer=True)
        if not out or out["k"] is not None:
            return bool(out) and bared(G, ms, out)


def short_list(net, r):
    G = Group(net, r)
    hd, nm = offer(G, 1)
    m = commit(G, 1, G.S, hd + b"x", nm)
    out = m and drive(G, {1: m}, G.S)
    return out and near(reads(G, 1, m, G.S, out), G.w(m))


def spent(net, r):
    """Another coordinator reads the handles and uses them up."""
    G = Group(net, r)
    steal = lambda u, got: ([commit(G, j, G.S, b"".join(m["hd"] for _, _, m in got), u.co.x) for j in G.good], got)[-1]
    return not signs(G, hooks=dict(offer=steal), tries=5)


# ---- Table C: an honest coordinator ----
def late(net, r, how):
    """A late or false reply comes before the true one."""
    G, old = Group(net, r), {}
    def early(u, got):
        old.setdefault(0, got[0])
        return [old[0]] + got
    hooks = dict(offer=dict(offer=early), commit=dict(commit=early), ride=dict(commit=lambda u, got: u.got["offer"][:1] + got),
                 link=dict(offer=lambda u, got: [(1, b"", got[0][2] | dict(hd=b""))] + got))[how]
    [Run(G, G.co, hooks=hooks).all() for _ in range(how in ("offer", "commit"))]
    done = signs(G, hooks=hooks, tries=5)
    return not done if how in ("offer", "commit") else G.co.blamed in G.good


def short_handle(net, r):
    G = Group(net, r)
    cutoff = lambda u, got: got[:-1] + [G.seal(4, got[-1][2] | dict(hd=got[-1][2]["hd"][1:]))]
    return not signs(G, hooks=dict(offer=cutoff), tries=3) and G.co.blamed is None


def twice(net, r): G = Group(net, r); Run(G, G.co).all(); return not signs(G)


def walk(net, r, moves=300):
    """A lying coordinator mixes handles, sets, digests and states, repeats requests, asks for bits early and restarts parties. Gives True if a fact that the argument reads fails."""
    G, g = Group(net, r), net.rng
    one = lambda xs: xs[g.integers(len(xs))]
    hd, lists, ms = {i: [] for i in G.good}, [], []
    for _ in range(moves):
        move, i = g.integers(12) if g.random() < 0.3 else 3 * (_ % 4), one(G.good)      # mostly in the order of a session
        move = 11 if _ % 40 == 39 else move
        if move < 3 or not all(hd.values()):
            nm = G.cheat.start(G.S)["name"]
            [hd[j].append(offer(G, j, nm)) for j in G.good if g.random() < 0.9]
        elif move < 5:
            S = one([[1, 2, 3], [1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4], [1, 4]]) if r["ramp"] else one([[1, 2, 3, 4]] * 4 + [[1, 3, 4]])
            own = {j: hd[j][-1] if g.random() < 0.8 else one(hd[j]) for j in G.good if j in S}
            copy = {4: hd[i][-1][0]} if g.random() < 0.2 else {}      # a copy of an honest handle at the place of a cheater
            lists.append((S, listed(G, S, {j: h for j, (h, _) in own.items()} | copy), own))
        elif move < 8 and lists:
            S, hds, own = one(lists[-2:])
            ms.append((S, {j: m for j in own if g.random() < 0.9 for m in [commit(G, j, S, hds, own[j][1])] if m}))
        elif move < 11 and ms:
            S, got = ms.pop(-1 if g.random() < 0.8 else g.integers(len(ms)))
            other = one(ms)[1] if ms and g.random() < 0.3 else {}
            T = (one([[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]) if g.random() < 0.3 else S) if r["ramp"] else [1, 2, 3, 4]
            got = {j: m for j, m in (got | {j: m for j, m in other.items() if j == i}).items() if j in T}
            if g.random() < 0.8:
                got and drive(G, got, T, answer=True, early=i if i in got and len(got) > 1 and g.random() < 0.2 else None)
                ms += [(S, got)] * (g.random() < 0.2)
            else:
                ms.insert(0, (S, got))      # it waits
        elif move == 11:
            G.boot(i)
    st = [s for v in net.states.values() for s in v]
    whole = [(T, who) for T, who in released(net) if set(who) >= set(T) - G.C]
    net.seen = (len(st), len(whole))
    true = lambda s: [1, 2, 3, 4] == s["S"] or r["ramp"] and len(s["S"]) == 3
    tags = {net.states[cm][-1]["tag"] for _, who in whole for cm in who.values()}
    first = any(("sd", t) in net.log[net.log.index(("bits", t)):] for t in tags)
    return (first or len({(s["i"], s["tag"]) for s in st}) < len(st) or any(len(s["labels"]) > 1 or s["labels"] and not true(s) for s in st)
            or any(len({net.states[cm][-1]["tag"] for cm in who.values()}) > 1 or any(net.states[cm][-1]["S"] != list(T) for cm in who.values()) for T, who in whole))


def honest(r, count):
    """All are honest. Offers are made ahead, replies to Commit are lost, for good or until they are sent again, parties restart, and the ramp signs on each set."""
    def run(net):
        G, n = Group(net, r, (), store=True), 0
        net.refused.clear()      # a key that failed its check was made again
        again = dict(commit=lambda u, got: [G.seal(j, G.p[j].commit(via="coordinator", **u.q)) for j in u.co.S])
        while n < count:
            msg, S = b"message %d" % n, list(sets(r, 1 + n % 4)[n % 3]) if r["ramp"] else None
            G.approve(msg)
            n % 5 or Run(G, G.co, S, msg, dict(commit=lambda u, got: got[1:])).all()      # a reply is lost for good, and the next run starts at Offer
            ahead = [Run(G, G.lead(), S, msg) for _ in range(2 * (n % 2))]
            [u.go(1 + n % 4 // 2) for u in ahead]
            sigs = [sig for u in reversed(ahead) if (sig := u.all())]
            if not (all(_mldsa.stock_verify(ps, G.g["pk"], b"", msg, s) for s in sigs) and (sigs or signs(G, msg=msg, tries=30, S=S, hooks=again if n % 4 else {}))):
                break
            n += 1
            n % 3 or [G.boot(i) for i in G.p]
        print("     %s: signatures on %d messages verify" % ("ramp" if r["ramp"] else "all live", n), flush=True)
        return n == count and {x for _, _, x in net.refused} <= {"silence"} and G.co.blamed is None
    return run


P = lambda f, *a: [lambda n: f(n, *a)] * 2
B = lambda f, *a: [lambda n: f(n, LIVE, *a), lambda n: f(n, RAMP, *a)]
TABLE = (
    ("printed row", "A1, a printed row with h >= 2: one image and one response show", [lambda n, r=r: alone(n, r) for r in LONE]),
    ("reserve at the dealer, reserve at Load", "A2 and A4, the reserve at both ends: a piece beyond the bound loads", P(long_piece, LIVE, "loads")),
    ("reserve at the dealer", "A2, the reserve at the dealer: an honest parcel never loads", P(long_piece, LIVE, "lost")),
    ("reserve at Load", "A3 and A4, the reserve on a ramp: a rest beyond the bound loads", P(long_piece, RAMP, "loads")),
    ("shared reserve at Load", "A4, the reserve of this form: a sound key never loads", B(long_piece, "lost")),
    ("seal", "A4, the tie of parcel and record: approvals for the base's row sign under the key", B(relabel)),
    ("gid compared", "A4, the coordinator compares gid: no sum signs", B(astray, "last")),
    ("form from the row", "B2, the form from the row: the Commit of the base shows one image", B(base_commit)),
    ("bytes of Offer", "B1, own bytes: a difference of two images shows", B(twins, "name")),
    ("requester", "B1 and B4, the link of the offer: honest runs stall", B(spent)),
    ("cap for each link", "B1, a cap for each link: the same", B(flood)),
    ("step of Offer", "B1, the step in the head, on a ramp: an honest party is named", P(late, RAMP, "ride")),
    ("S formed", "B3, all N: one image shows", P(alone, LIVE, [1, 3, 4], "image")),
    ("size at Commit, size at Reveal", "B3 and B7, T parties: one image and one response show", P(alone, RAMP, [1, 4])),
    ("range at Commit, range at Reveal, held key", "B3, B6, B7 and B11, parties among 1 to N, with the refusal of a pair key that is not held: the same", P(alone, RAMP, [1, 4, 9])),
    ("handle at its place", "B4, the own handle at its place: a difference of two images shows", B(twins, "place")),
    ("handle once", "B4, a handle serves once: the same", B(twins, "again")),
    ("one act", "B4, one act: the same", B(twins, "race")),
    ("tag reads handles", "B6, the tag reads the handles: the same", B(twins, "list")),
    ("tag reads S", "B6, the tag reads S: a signer has two states under one tag, and a sum of images off its tag shows", P(two_sets)),
    ("tag reads gid", "B6, the tag reads gid, beside two keys with equal pair keys: a sum across two keys shows", B(two_keys, "list")),
    ("mask reads tag", "B6, a mask reads the tag: a difference of two images shows", B(twins, "list")),
    ("mask reads k", "B6, a mask reads k: the same, on two attempts", B(twins, "attempts")),
    ("mask width", "B6, ten bytes for a value: at two bytes one image shows within 2^18", B(alone, None, "wide")),
    ("mask before the cut", "B6, masks before Cell: the sum shows the cells of single images", B(after_cut)),
    ("masks over S", "B6, masks over S: honest runs stall", P(stalls, RAMP)),
    ("fresh bytes", "B6, own bytes at Commit: a forgery", B(two_challenges, "head")),
    ("head reads the request, fresh head", "B6 and C4, the whole request in a head, with the fresh head of Commit: late replies stall each session", P(late, LIVE, "commit")),
    ("approval", "B7, the message from the application: a forgery", B(unasked)),
    ("kept set", "B8, the kept set: a sum is released without a signer of its tag", P(swap)),
    ("tag in ssid", "B9, ssid hashes the tag: a sum is released on nonces under two tags, also among four states", B(cross) + B(four)),
    ("seeds", "B10, seeds open their digests: bits come before the last Reveal", B(early_bit)),
    ("used up", "B7 to B11, a state serves once: a forgery", B(two_challenges, "again")),
    ("pad variance", "B10, the variance of four draws: accept bits are fair coins", P(rate)),
    ("handles in memory", "B12, handles end at a restart: a difference of two images shows", B(twins, "restart")),
    ("handles in memory, bytes of Commit", "B12 and B6, the same with the bytes of the offer at Commit: a forgery", B(two_challenges, "handle")),
    ("states in memory", "B12, states end at a restart: a forgery", B(two_challenges, "state")),
    ("fresh request", "C1, a fresh request of Offer: a late offer stalls each session", B(late, "offer")),
    ("reply link", "C2, the link of a reply: an honest party is named", B(late, "link")),
    ("reply head", "C2, the head of a reply: a late offer stalls each session", B(late, "offer")),
    ("length of a handle", "C3, the length of a handle: a cheater ends sessions with no name", B(short_handle)),
    ("one list", "C4, a handle enters one list: honest runs stall", B(twice)))
IDLE = (("row at the coordinator", "the row at the coordinator", B(astray, "first")),
        ("handle names gid and party", "gid and party in a handle", B(two_keys, "list")), ("kept with gid and party", "gid and party kept with a handle", B(two_keys, "host")),
        ("mask label", "the label of masks", B(twins, "list") + B(after_cut)), ("bytes of Commit", "further bytes at Commit alone", B(two_challenges, "handle")),
        ("size at Commit", "the size of S at Commit alone", P(alone, RAMP, [1, 4])), ("size at Reveal", "the size of S at Reveal alone", P(alone, RAMP, [1, 4])),
        ("range at Commit, range at Reveal", "the range of S at both steps", P(alone, RAMP, [1, 4, 9])),
        ("range at Commit, held key", "the range at Commit and the refusal of a key that is not held", P(alone, RAMP, [1, 4, 9])),
        ("range at Reveal, held key", "the range at Reveal and the refusal of a key that is not held", P(alone, RAMP, [1, 4, 9])),
        ("lengths at Commit", "exact lengths at Commit", B(short_list)), ("same request", "stored bytes for the same request only", B(resent)),
        ("head reads the request", "the whole request in a head alone", P(late, LIVE, "commit")), ("fresh head", "the fresh head of Commit alone", P(late, LIVE, "commit")),
        ("name in the head", "the name in the head of B2", P(other_name) + P(late, RAMP, "commit") + P(cross, RAMP)),
        ("reserve at Load", "the reserve at Load alone, if all are live", P(long_piece, LIVE, "loads")),
        ("step of Offer", "the step in the head of Offer, if all are live", P(late, LIVE, "ride")))
controls(say, TABLE, IDLE, [honest(LIVE, 40), honest(RAMP, 40)], World)
print("rows with a play: %d; idle: %d" % (len(TABLE), len(IDLE)))
for rule, more, plays in (("row at the coordinator", ["gid compared"], B(astray, "first")), ("kept with gid and party", ["handle once", "tag reads gid"], B(two_keys, "host")),
                          ("same request", ["tag in ssid"], B(resent))):
    say("control: the try on the rule %s works if these are dropped too, and fails if only these are dropped: %s" % (rule, ", ".join(more)),
        all(p(World(s, more + [rule])) and not p(World(s, more)) for s, p in enumerate(plays)))
for play, rule, text in ((B(after_cut)[0], "mask before the cut", "places of 1,536 where the best read of the sum of cells is right"), (rate, "pad variance", "accept bits, those set, those that the sign of the pad gives")):
    nets = [World(0), World(0, [rule])]
    [play(n) for n in nets]
    print("     %s: %s under all rules, %s without the rule %s" % (text, nets[0].seen, nets[1].seen, rule))
for r, text in ((LIVE, "all live"), (RAMP, "on the ramp")):
    nets = [World(s) for s in range(8)]
    bad = sum(walk(n, r) for n in nets)
    say("random walks, %s, under all rules: a fact fails in %d of 8, with %d honest states and %d releases" % (text, bad, *np.sum([n.seen for n in nets], 0)), not bad)
for rule, r in (("handle once", LIVE), ("S formed", LIVE), ("tag in ssid", LIVE), ("seeds", LIVE), ("handles in memory", RAMP), ("kept set", RAMP), ("used up", RAMP)):
    say("control: some walk of 8 fails a fact without the rule " + rule, any(walk(World(s, [rule]), r) for s in range(8)))
sys.exit(0 if all(checks) else 1)
