"""A group, its sessions and its falls for late_ramp_inputs.py. The adversary acts on messages and leaks only. The truth on nonces and bits only judges a play."""
import hashlib
from _late_ramp_parties import *
from _late_ramp_parties import _mldsa, _steer

MSG, NEVER, S5 = b"approved", b"never approved", [1, 2, 3, 4, 5]
def near(a, b, bound=2**15): return abs(centred((a - b) % Q)).max() < bound


class Group:
    """A key on a description. Falls obey the premises: a count, and for each kind of fall a condition on its time."""

    def __init__(G, net, r=PLAIN, v=2, C=(1,), seeds=None, clock=False, store=False, tries=20):
        G.net, G.r, G.seeds, G.named, G.clock = net, r, seeds or {i: net.rng.bytes(64) for i in ALL}, {}, clock
        G.desc = r["name"] + Role(net, "caller").digest(r, v) + b"".join(enrol(net, G.seeds[i])[1] for i in ALL)
        G.pairs, G.C, G.up, G.names, G.gated = {i: net.pair("sig") for i in ALL}, set(), False, [], r["bound"]
        for _ in range(tries):      # a failed check ends the run, and a new one starts
            runs = {i: Member(net, i, G.seeds[i]) for i in ALL}
            G.one = {i: u.one(desc=G.desc) for i, u in runs.items()}
            if not all(G.one.values()):
                return
            G.two = {i: u.two(entries=G.one) for i, u in runs.items()}
            [u.three(entries=G.two) for u in runs.values()]
            G.record = rest_of_keygen(net, G.desc, r, {m: runs[U[0]].held[m] for m, U in enumerate(SETS)})
            G.p = {i: Signer(net, u, store) for i, u in runs.items()}
            G.loaded = {i: G.p[i].load(record=G.record) for i in ALL}
            if all(G.loaded.values()):
                break
        else:
            return
        G.up, G.g, G.co, G.cheat = True, group(G.record), G.lead(), G.lead(True)
        for p in G.p.values():
            p.limit = (DELAY - 10 if Role(net, "caller").forms("limit under the delay") else 2 * DELAY) if clock else None
        G.approve()
        G.leak = {j: G.fall(j) for j in C}

    good = property(lambda G: [i for i in ALL if i not in G.C])
    def lead(G, corrupt=False): return Coordinator(G.net, {i: vk for i, (_, vk) in G.pairs.items()}, G.desc, G.record, corrupt)
    def approve(G, msg=MSG): [p.words.update({G.g["gid"]: msg}) for p in G.p.values()]
    def seal(G, j, m): return (j, G.net.sign(G.pairs[j][0], "reply", m), m)
    def waits(G, j): return any(k[0] > 1 and j in st["M"] for i in G.good if i != j for k, st in G.p[i].states.items())

    def counts(G, j):
        on = G.net.fallen.setdefault(G.desc if Role(G.net, "caller").forms("falls under all keys") else G.record, set())
        return (j in on or len(on) < G.r["f"]) and not on.add(j)

    def name(G, j):
        if G.counts(j):
            G.named[j] = G.net.now
            G.net.log.append(("fall", j))

    def fall(G, j, how="any"):
        """Gives the leak, or None if the premise bars this fall. The kinds any, quiet and delayed show the history, and memory, window and read show what the process holds.
        After a read the party runs its honest code on."""
        p = G.p[j]
        barred = dict(any=False, quiet=G.waits(j), delayed=G.net.now < G.named.get(j, G.net.now) + DELAY, memory=any(k[0] == 2 for k in p.states), window=False, read=False)[how]
        if barred or not G.counts(j):
            return None
        p.corrupt = how != "read"
        G.C.add(j)
        how == "delayed" or G.net.log.append(("fall", j))
        held = dict(keys=p.keys, pieces=p.pieces, seed=G.seeds[j])
        if how not in ("memory", "window", "read"):
            return held | dict(tokens=dict(p.history))
        return held | dict(states=[st for st in p.states.values()] + [x[2] for x in p.junk if x[0] == "state"], junk=list(p.junk), source=(p.root, p.count), handles=dict(p.handles), sent=dict(p.sent))


class Run:
    """One session. A hook may change the replies of a step on their way, or the requests of the next."""

    def __init__(u, G, co=None, S=S5, msg=MSG, hooks={}):
        u.G, u.co, u.msg, u.hooks, u.got = G, co or G.lead(True), msg, hooks, {}
        u.q, u.next = u.co.start(S), ["offer", "commit", "reveal", "flag", "respond"][not u.co.version:]
        G.names.append(u.co.nm)
        if not u.co.version:
            u.next[0] = "plain"

    def send(u, what, j, q): return getattr(u.G.p[j], what)(via=u.co.name, **q, **(dict(msg=u.msg) if what == "reveal" and j in u.G.C else {}))

    def go(u, steps=1):
        for _ in range(steps):
            what, co = u.next.pop(0), u.co
            if u.q:
                got = [u.G.seal(j, u.send(what, j, q)) for j, q in u.q.items()]
                got = u.hooks.get(what, lambda u, g: g)(u, got)
                u.got[what] = {j: m for j, _, m in got}
                u.q = co.committed(replies=got, msg=u.msg) if what in ("commit", "plain") else dict(offer=co.offered, reveal=co.revealed, flag=co.flagged, respond=co.responded)[what](replies=got)
        return u.q

    def all(u): return u.go(len(u.next))
    def hear(u, what, ms): return dict(reveal=u.co.revealed, flag=u.co.flagged)[what](replies=[u.G.seal(j, m) for j, m in ms.items()])
    def end(u): [u.G.p[j].drop(m["cm"]) for j, m in u.got["commit"].items() if m]
    def refused(u, j): return [k for k in range(K) if u.co.picked[k] and not u.co.bit[j][k] and all(b[k] for i, b in u.co.bit.items() if i != j)]


def signs(G, co=None, msg=MSG, tries=10, **more):
    for _ in range(tries):
        if sig := Run(G, co or G.co, msg=msg, **more).all():
            return _mldsa.stock_verify(ps, G.g["pk"], b"", msg, sig)
        if (co or G.co).blamed:
            return False


def nonce(G, leak, cm, hds, S, k):
    """The first part of a nonce, from a leak and from public values."""
    A, r, gid = G.cheat, G.r, G.g["gid"]
    if "tokens" in leak:
        return A.nonce(r, leak["tokens"][cm], k)[:1280]
    j = next(i for i in ALL if G.p[i].keys is leak["keys"])
    for st in (st for st in leak["states"] if st["cm"] == cm):
        if st["y"][k] is not None:
            return st["y"][k][:1280]
        if st["tk"]:
            return A.nonce(r, st["tk"], k)[:1280]
        if st.get("y2"):
            return solve(G.g["a"], st["w"][k] - st["y2"][k])
    kept = {what: x for what, on, x in leak["junk"] if on == hds or on in cut(hds, 48)}
    tried = [H("counter", leak["source"][0], le(n, 8), n=48) for n in range(1, leak["source"][1] + 1)]
    offers = [H("offer", gid, le(j), leak["keys"][j], nm, x, n=112) for x in ([kept["offered"]] if "offered" in kept else tried) for nm in G.names]
    vs = [kept["v"]] if "v" in kept else [x[:64] for x in offers if x[64:] in cut(hds, 48)]
    fresh = [kept["fresh"]] if "fresh" in kept else tried
    for tk in (H("bound-token", gid, le(j), v, bitset(S), hds, x) if v else H("token", gid, le(j), leak["keys"][j], x) for v in (vs if r["bound"] else [None]) for x in fresh):
        if A.cm(gid, j, H("seed", tk, n=48), A.tag(gid, S, hds)) == cm:
            return A.nonce(r, tk, k)[:1280]


def solve(a, b):
    """The vector y with A y = b on the first five rows, slot by slot."""
    bh, out = np.array([_mldsa.ntt(p % Q, ZETAS) for p in b.reshape(6, 256)]), np.zeros((5, 256), np.int64)
    for t in range(256):
        m = [[int(x) for x in a[r, :, t]] + [int(bh[r, t])] for r in range(5)]
        for c in range(5):
            p = next(r for r in range(c, 5) if m[r][c])
            m[c], m[p] = m[p], m[c]
            m[c] = [x * pow(m[c][c], -1, Q) % Q for x in m[c]]
            m = [x if r == c else [(e - x[c] * d) % Q for e, d in zip(x, m[c])] for r, x in enumerate(m)]
        out[:, t] = [x[5] for x in m]
    return centred(np.concatenate([_mldsa.intt(p, ZETAS) for p in out]))


def part(G, j, leak, co, S, k, y1):
    """The response at place j, formed from a leak."""
    return G.cheat.answer(G.r, leak["keys"], j, S, co.lb, k, co.picked[k][3], y1, share(G.r, leak["pieces"], S))


def valid(G, co, k, z, msg=MSG):
    sig = co.combine(k, z % Q)
    return bool(sig) and _mldsa.stock_verify(ps, G.g["pk"], b"", msg, sig)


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


def due(G, st):
    """The bits that the Flag of this state sends or would send on its session."""
    picks, lb, M = G.net.picks[st["ssid"]]
    return G.cheat.bits(G.r, st, picks, lb, share(G.r, st["pieces"], M))


def releases(G):
    """Reads the log. Gives for each release whether its tag was open, whether it is waived, whether a fallen member of H explains the waiver as in Lemma 1, and the states that waive it.
    With gates a tag opens once all honest signers have bound one session, as in section 2 of proofs/resets-lift-ramp.md."""
    net, C, shown, H_, said, out = G.net, set(), {}, {}, {}, {}
    for e in net.log:
        if e[0] == "fall":
            C.add(e[1])
        elif e[0] == "reveal":
            shown.setdefault(net.states[e[2]]["tag"], {})[e[1]] = net.states[e[2]]
        else:
            said.setdefault((e[3], e[4]), {})[e[1]] = net.states[e[2]]
        for tag, who in shown.items():
            S = next(iter(who.values()))["S"]
            if tag not in H_ and set(S) - C <= set(who) and (not G.gated or len({who[i]["ssid"] for i in set(S) - C}) == 1):
                H_[tag] = {i: who[i] for i in set(S) - C}
        for (lb, k), who in said.items():
            st = next(iter(who.values()))
            if (lb, k) not in out and set(net.picks[st["ssid"]][2]) - C <= set(who):
                bad = [i for i, x in H_.get(st["tag"], {}).items() if x["ssid"] != st["ssid"] or not due(G, x)[k]]
                out[lb, k] = (st["tag"] in H_, st["tag"] not in H_ or bool(bad), any(i in C for i in bad), [(H_[st["tag"]][i], k) for i in bad])
    return out
