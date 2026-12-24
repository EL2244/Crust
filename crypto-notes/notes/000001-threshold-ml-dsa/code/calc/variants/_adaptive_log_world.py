"""The log, the network and sessions for adaptive_log_inputs.py. The adversary writes the log and sees all that a corrupt process takes."""
from _adaptive_log_process import *


def expose(n, m):
    if isinstance(m, dict):
        for k, v in m.items():
            if k == "key" and v:
                n.tell(*(tok(at(v, x, KP)) for x in range(9)))
            elif k in ("k", "k0"):
                n.tell(tok(v))
            else:
                expose(n, v)
    elif isinstance(m, (list, tuple)):
        [expose(n, v) for v in m]
    else:
        n.show(m)


class Com:
    def __init__(K, n, N, T, f, bad):
        K.n, K.N, K.T, K.f, K.a, K.bad = n, N, T, f, min(f, N - T), set(bad)
        K.disks = {j: dict(zip(("sk", "vk"), n.pair("sig")), seed=n.rng.bytes(64)) for j in range(1, N + 1)}
        K.com = dict(keys=tuple(d["vk"] for d in K.disks.values()), T=T, f=f)
        K.good, K.out, K.cert = [j for j in K.disks if j not in K.bad], None, None
        K.p = {j: K.start(j) for j in K.disks}

    def start(K, j):
        p = Process(K.n, K.disks[j], j, j in K.bad)
        p.approved = K.n.approved
        if K.out:
            p.hold(output=K.out, sigs=K.cert)
        return p

    def install(K, out, cert):
        K.out, K.cert = out, cert
        return [p.hold(output=out, sigs=cert) for p in K.p.values()]

    def listed(K):
        """The list of an honest log."""
        K.n.met.add("log leaves out")
        return [j for j in K.p if not K.out or "log leaves out" in K.n.drop or not K.out["pos"][j].get("void")]


class Session:
    def __init__(w, K, target=None, members=None, silent=(), cut=(), tap=lambda m, l: m, number=0, late=()):
        """silent holds members that send nothing, cut holds pairs (dealer, member) whose good the log never shows, and late holds pairs whose frame comes after DEAL and before the forwards."""
        w.K, w.n, w.to = K, K.n, target
        w.members = members or K.listed()
        w.open = dict(out=K.out and H(K.out), target=target and target.com, lives={j: K.p[j].life for j in w.members}, number=number or int(w.n.rng.integers(2 ** 40)))
        w.sid, w.fwd, w.frames, w.source = H(w.open), {}, {}, K.out
        live = [j for j in w.members if j not in silent]
        first = {j: K.p[j].join(opened=w.open) for j in live}
        w.live = live = [j for j in live if first[j]]
        words = [first[j]["good"] for j in live]
        for i in live:
            for l, m in first[i]["frames"].items():
                m = w.frames[i, l] = tap(m, l)
                if m and l in live and (i, l) not in late and not ((i, l) in cut and l not in K.bad):
                    g = w.send(l, "take_deal", m)
                    words += [g] if g and (i, l) not in cut else []
        for i in live:
            goods = [m for m in words if m["i"] == i and m["word"] == "good" and m["head"] == first[i]["good"]["head"]]
            about = sorted(set(w.members) - {m["by"] for m in goods})
            for h in {m["by"] for m in goods} if about else ():
                leaves = K.p[i].answer(sid=w.sid, asker=h, about=about, goods=goods)
                r = leaves and w.send(h, "forward", dict(sid=w.sid, i=i, leaves=tap(dict(leaves=leaves, frm=i), h)["leaves"], goods=goods))
                for l, m in r["out"].items() if r else ():
                    w.fwd.setdefault((i, l), []).append(m)
                    l in K.bad and expose(w.n, m)
                words += [r["done"]] if r and r["done"] else []
        w.words = words
        w.count = next((c for c in [K.p[j].hold_deal(sid=w.sid, words=words) for j in live] if c), [])
        for i, l in late:
            w.send(l, "take_deal", w.frames[i, l])
        for i in w.count:
            for l in live:
                if i not in K.p[l].S[w.sid]["pts"]:
                    c = K.p[l].rebuild(sid=w.sid, i=i, fwd=w.fwd.get((i, l), []))
                    isinstance(c, dict) and w.complain(c)

    def send(w, l, name, m):
        if l in w.K.bad:
            expose(w.n, m)
        return getattr(w.K.p[l], name)(**m)

    def complain(w, c, quiet=()):
        i, helps = c["i"], {}
        expose(w.n, c)
        for h in set(w.live) - {i, c["frm"]} - set(quiet):
            for r, m in (w.K.p[h].take_complaint(**c) or {}).items():
                helps.setdefault(r, []).append(m)
        out = {r: w.send(r, "relay", dict(sid=w.sid, i=i, helps=helps.get(r, []))) for r in set(w.live) - {i} - set(quiet)}
        l = c["frm"]
        w.send(l, "take_relays", dict(sid=w.sid, i=i, relays={r: o[l] for r, o in out.items() if o and l in o}))

    def good(w): return [j for j in w.live if j not in w.K.bad]
    def ready(w): return sum(w.K.p[j].ready(w.sid) for j in w.good()) >= w.K.T - len(w.K.bad & set(w.live)) and all(w.K.p[j].ready(w.sid) for j in w.good())
    def points(w): return {j: w.K.p[j].key(w.K.p[j].S[w.sid]) for j in w.good() if w.K.p[j].ready(w.sid)}

    def false(w):
        """Honest members that are ready hold points of the key that miss the key."""
        pts = w.points()
        return len(pts) > w.K.f and any(vec({j: pts[j] for j in S}, 0) != w.n.key for S in combinations(pts, w.K.f + 1))

    def misread(w):
        """2f + 1 points of the key decode to another key. Beside the points of honest members, a cheater adds its own point, moved by amounts that it knows. A run with false points that do not decode so stops the script."""
        pts, f = w.points(), w.K.f
        own = {c: w.K.p[c].key(w.K.p[c].S[w.sid]) for c in w.K.bad & set(w.live) if w.K.p[c].ready(w.sid)}
        for S in combinations(pts, f + 1):
            line = {j: pts[j] for j in S}
            sent = {j: v for j, v in pts.items() if vec(line, j) == v} | {c: vec(line, c) for c, v in own.items() if w.n.knows(plus(vec(line, c), v, -1))}
            B = decode(sent, f)
            if B and vec(B, 0) != w.n.key:
                return True
        assert not w.false()
        return False

    def lacks(w):
        """DEAL is held, repair has ended, and an honest member has no points of a counted dealer."""
        return bool(w.count) and not all(w.K.p[j].ready(w.sid) for j in w.good())

    def release(w): return [w.n.show(w.K.p[j].release(sid=w.sid, c=7)) for j in w.good()]

    def gives(w, lie=lambda g, p, j: g):
        out = {p: w.K.p[p].give(sid=w.sid) for p in w.live}
        w.given = {j: {p: lie(g[j], p, j) if p in w.K.bad else g[j] for p, g in sorted(out.items(), key=lambda x: x[0] not in w.K.bad) if g} for j in w.to.p}
        [expose(w.n, w.given[j]) for j in w.to.bad]
        return w.given

    def acks(w, **k):
        w.gives(**k)
        return {j: p.take_gives(opened=w.open, source=w.source, gives=w.given[j]) for j, p in w.to.p.items()}

    def fix(w, acks, flags=None):
        """The log leaves out acknowledgements that members would refuse."""
        acks = {j: m for j, m in acks.items() if m and ("ack shape" in w.n.drop or fits(w.to.com, j, m["head"]))}
        shown = {p: w.n.show(w.K.p[p].hold_fix(sid=w.sid, acks=acks)) for p in w.good()}
        shown |= {p: v for p in w.K.bad & set(w.live) for v in [w.K.p[p].hold_fix(sid=w.sid, acks={j: {k: x for k, x in m.items()} for j, m in acks.items()})] if v}
        built = {p: w.K.p[p].build(sid=w.sid, shown={q: v for q, v in shown.items() if v}, **({} if flags is None else dict(flags=flags))) for p in w.good() if shown[p]}
        built = {p: b for p, b in built.items() if b}
        if len(built) > w.K.f:
            out = next(iter(built.values()))["output"]
            return all(w.to.install(w.n.show(out), {p: b["sig"] for p, b in built.items()}))

    def move(w, absent=()): return w.fix({j: m for j, m in w.acks().items() if j not in absent})


def born(n, N, T, f, bad, absent=None, finish=True, **how):
    """Key generation on an ideal circuit. The log leaves the last a honest positions out of FIX, so their shares are revealed."""
    n.held, n.approved = {}, []
    K = Com(n, N, T, f, bad)
    n.approved.append(K.com)
    n.key = n.secret(V)
    co = [n.hidden(V) for _ in range(f)]
    n.first = {j: [sum((c[y] * pow(j, k + 1, PRIME) for k, c in enumerate(co)), n.key[y]) % PRIME for y in range(V)] for j in K.p}
    [n.show(n.first[j]) for j in bad]
    K.absent = K.good[-K.a:] if absent is None else absent
    w = Session(K, K, **how)
    if finish:
        w.move(K.absent)
    return K, w


def nxt(K, bad=None):
    B = Com(K.n, K.N, K.T, K.f, K.bad if bad is None else bad)
    K.n.approved.append(B.com)
    return B
