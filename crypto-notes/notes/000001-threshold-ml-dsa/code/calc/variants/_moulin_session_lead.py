"""The coordinator for _moulin_session_keys.py. It holds no secret, and a play may stop it after any round or change its replies."""
from _moulin_session_keys import *

BIG = arr([2 ** 110] + [0] * (n - 1))
NONE = arr([0] * n)
CALLS = ["commit-seed", "opened-seed", "second", "commit-last", "opened-last", "closed"]
STEPS = {"batch": ["named", "keyed", "checked", "proved", "loaded", "ready"],
         "keygen": ["named", "keyed", "checked", "listed", "answered", "proved", "loaded"] + CALLS,
         "move": ["named", "keyed", "checked", "listed", "answered", "proved", "loaded", "ready"] + CALLS + ["stored"]}
SENT, TAKES = {"start": 0, "named": 1, "keyed": 2, "loaded": 4}, ["named", "keyed", "checked", "loaded", "ready"]


def committee(net, T, N, form, bad=(), **caps):
    hosts = {i: Host(net, i, i in bad, **caps) for i in range(1, N + 1)}
    com = dict(T=T, eks=[h.ek for h in hosts.values()], form=form, label=net.rng.bytes(32))
    for h in hosts.values():
        h.disk["com"] = com
    return hosts


class Run:
    """One session. out[x][j] is the message of party j in step x, and ok says that nobody has refused.
    The numbers 0, 1, 2 and 4 also name the messages with nonces, uploads, key steps and loadings. upto(3) ends with the tags of the final check, and upto(5) with the session."""

    def __init__(r, net, kind, hosts, S, name=None, new=None, form=None, but=()):
        r.net, r.hosts, r.new, r.S, r.kind, r.out, r.ok, r.at = net, hosts, new, list(S), kind, {}, True, 0
        r.R = [128 + j for j in new or ()]
        old, com = hosts[S[0]].disk["com"], new and new[1].disk["com"]
        whole = "the hash names the variants" not in net.drop
        r.task = dict(kind=kind, com=chash(old, whole), S=r.S, name=name, new=com and chash(com, whole))
        r.p = {j: hosts[j].proc() for j in S if j not in but} | {128 + j: h.proc(True) for j, h in (new or {}).items() if 128 + j not in but}
        for j, p in r.p.items():
            if kind != "batch":
                p.h.consents.add((kind, name, r.task["new"]))
                p.h.told = (old, name) if j > 128 else com
        r.send("start", lambda j: dict(task=r.task, **({} if form is None else {"form": form})))

    def send(r, step, msg, who=None):
        if r.ok:
            out = r.out.setdefault(SENT.get(step, step), {})
            out.update({j: r.net.show(getattr(r.p[j], step.split("-")[0])(**msg(j))) for j in who or r.p})
            r.ok = all(x is not None for x in out.values())

    def hand(r, k, j, field): return {a: o[field][j] for a, o in r.out[k].items() if j in o.get(field, {})}
    def lists(r, k, field): return {a: o[field] for a, o in r.out[k].items() if field in o}
    def total(r, k, field, m, t=None): return sum(o[field] if t is None else o[field][t] for o in r.out[k].values() if field in o) % m
    def an(r, j): return r.out["checked" if r.kind == "batch" else "answered"][j]["an"]
    def steps(r, j): return [x for x in STEPS[r.kind] if x != ("loaded" if j > 128 else "stored")]

    def reply(r, k, j):
        """The true message that step k of party j takes. The numbers 0 to 4 name the steps of TAKES."""
        k, old = TAKES[k] if isinstance(k, int) else k, j < 128
        tags = lambda x: dict(tags=r.hand(x, j, "tags"))
        if k == "named":
            return dict(nonces=r.out[0])
        if k == "keyed":
            more = (dict(macs=r.hand(1, j, "macs")) if r.net.mac else {}) | (dict(fours=r.lists(1, "four")) if r.kind != "batch" else {})
            return dict(coms=r.lists(1, "com"), ct=r.total(1, "up", Q1, 0), Ka=r.total(1, "up", Q2, 1), Kb=r.total(1, "up", Q2, 2), cts=r.hand(1, j, "cts"), **more)
        handles = {a: H(r.out[1][a]["up"]) for a in r.S}
        if k == "checked":
            return dict(tags(2), pieces=r.lists(2, "piece"), Ko=r.total(2, "Ko", 2 ** 84), handles=handles, dealt=r.hand(2, j, "dealt"))
        if k == "listed":
            return dict(tags("checked"), four=r.lists("checked", "four"), slots=r.net.decode(H("sid", r.task, r.out[0]), r.S, handles, j) if old else {})
        if k == "answered":
            return dict(nine=r.lists("listed", "nine"), sums=r.total("listed", "sums", P))
        if k == "proved":
            return dict(ans={a: r.an(a) for a in r.S})
        if k == "loaded":
            return tags("proved")
        if k == "ready":
            return dict(D=r.total(4, "D", P), **(dict(dq=r.total(4, "dq", q)) if r.R else {}))
        if k == "commit-seed":
            return dict(y=r.total("ready" if r.R else 4, "y", P))
        if k == "commit-last":
            return dict(y=r.total("second", "y", P), **(dict(lists=r.lists("second", "list")) if not r.R else {} if old else tags("second")))
        if k in ("opened-seed", "opened-last"):
            return dict(coms=r.lists("commit" + k[6:], "com"), **(tags("commit" + k[6:]) if old else {}))
        if k == "second":
            return dict(opens=r.lists("opened-seed", "open"), **(tags("opened-seed") if old else {}))
        if k == "closed":
            return dict(opens=r.lists("opened-last", "open"), **(tags("opened-last") if old else {}), **(dict(lists=r.lists("opened-last", "list")) if r.R else {}))
        return tags("closed")

    def until(r, last):
        steps = STEPS[r.kind]
        return len(steps) if last == 5 or last == 4 and r.kind == "keygen" else steps.index(("named", "keyed", "proved", "loaded")[last - 1]) + 1 if last else 0

    def upto(r, last, who=None):
        for x in STEPS[r.kind][r.at:r.until(last)]:
            r.send(x, lambda j: r.reply(x, j), who or [j for j in r.p if x in r.steps(j)])
        r.at = max(r.at, r.until(last))
        return r

    def word(r):
        """The callers take the identifier from the coordinator that they chose, and give a word for it."""
        for p in r.p.values():
            p.h.consents.add(("word", H("sid", r.task, r.out[0])))
        return r

    def name(r): return r.ok and set(r.out[STEPS[r.kind][-1]].values()).pop()

    def first(r, a, msg):
        """All signers approve, and send the first online round. It gives the true sum."""
        for j in r.S:
            r.hosts[j].consents.add(("sign", r.p[j].m["sid"], msg))
        return sum(r.p[j].sign1(attempt=a, msg=msg) for j in r.S) % P

    def rest(r, W):
        delta = sum(r.p[j].sign2(W=W) for j in r.S) % P
        return delta, {j: r.p[j].sign3(delta=delta) for j in r.S}


def world(net, T=3, N=3, form="AB", bad=(), **caps):
    """A key generation. The judge keeps the key, which no play reads."""
    hosts = committee(net, T, N, form, bad, **caps)
    name = Run(net, "keygen", hosts, list(hosts)).upto(4).name()
    net.key = held(hosts, name, list(hosts)[:T])
    return hosts, name


def held(hosts, name, S): return [sum(lag(j, S, m) * hosts[j].disk["shares"][name][f] for j in S) % m for f, m in (("sh", P), ("sq", q))]
def wins(net, t, x): return x is not None and bool((x == net.key[t]).all())


def forged(net, p, name, true, xs={}):
    """Tags toward process p: made by the adversary where it can form the key, and else the recorded ones. true names the senders."""
    known, out = net.close(), {}
    for j in true:
        k, parts = p.tool(j, "tags", "echo", name, j, p.me, p.m["dg"], xs.get(j, b""))
        out[j] = prf(k, 32, *parts) if k in known else true[j]
    return out


ECHO = {"checked": ("toss-1", "pieces"), "listed": ("toss-4", "four"), "loaded": ("final", None), "opened-seed": ("seed-commit", "coms"), "second": ("seed-open", "opens"),
        "commit-last": ("weights", None), "opened-last": ("last-commit", "coms"), "closed": ("last-open", "opens"), "stored": ("crs-seed", None)}


def feed(net, p, step, msg):
    """Process p takes msg in this step, with the tags that the adversary can make in place of those in msg. The adversary sees the answer."""
    if "tags" in msg and "dg" in p.m:
        name, field = ECHO[step]
        msg = dict(msg, tags=forged(net, p, name, msg["tags"], msg.get(field, {})))
    return net.show(getattr(p, step.split("-")[0])(**msg))


def walk(net, r, p, first, last):
    """Process p takes the recorded replies of run r from step first to step last. It gives the last message."""
    steps = r.steps(p.me)
    for x in steps[steps.index(first):steps.index(last) + 1]:
        out = feed(net, p, x, r.reply(x, p.me))
    return out


def secret(net, Ko):
    """sk from a key step on the reply Ka = 0, Kb = 2^110."""
    return None if Ko is None else arr((v + 2 ** 109) >> 110 for v in cen(((Ko["Ko"] << 41) - net.strip(Ko["Ko"])) % Q2, Q2))


def escrow(Ub, a, ca, b, cb):
    """sk from two responses of the final check on one mask, and the escrow field of round 1."""
    rk = cen(over(a - b, ca - cb), q)
    return arr((v + GAP // 2) // GAP for v in cen(Ub - mul(V, rk), Q3))


def posed(net, r, p, sent):
    """The replies to rounds 1 and 2 for process p, on uploads and pieces that the coordinator makes for all peers.
    Ko holds the key steps of these peers alone, not yet rounded. Ciphertexts and tags are left to the play."""
    fake = {j: upload(net, net.rng.bytes(64), p.m["sid"], j) for j in r.S if j != p.me}
    ups = {j: x[1] for j, x in fake.items()} | {p.me: sent}
    one = dict(coms={j: ups[j]["com"] for j in r.S}, **{f: sum(u["up"][t] for u in ups.values()) % m for t, (f, m) in enumerate((("ct", Q1), ("Ka", Q2), ("Kb", Q2)))})
    Ko = sum(keystep(x[0], one["Ka"], one["Kb"]) for x in fake.values())
    return one, dict(pieces={j: x[0]["piece"] for j, x in fake.items()}, Ko=Ko, handles={j: H(ups[j]["up"]) for j in r.S}, dealt={})


def joined(net, p, two, sent):
    """The reply to round 2 of posed, with the piece that p sent. The sum of the key steps is true if the adversary can strip the pad of p. Else it is 0, which passes E1 and fails the final check."""
    opens = all(k in net.close() for _, k, _ in net.pads[H(sent["Ko"])][3])
    return dict(two, pieces={**two["pieces"], p.me: sent["piece"]}, Ko=(two["Ko"] + (sent["Ko"] << 41) - net.strip(sent["Ko"])) % Q2 >> 41 if opens else NONE)


def onward(net, r, p, two, sent):
    """Process p of a batch has sent round 2. The adversary tags for all peers as far as it can. It gives the response of p with its challenge, and the loading."""
    two, blank = joined(net, p, two, sent), {j: bytes(32) for j in r.S if j != p.me}
    out, c = feed(net, p, "checked", dict(two, tags=blank)), challenge(H("sid", r.task, r.out[0]), two["pieces"])
    if out is None:
        return None, None, None
    feed(net, p, "proved", dict(ans={j: out["an"] for j in r.S}))
    return out["an"], c, feed(net, p, "loaded", dict(tags=blank))


def whole(net, r, i, sk, load, disks):
    """The key modulo P from sk, the upload and the loading of i, and the shares on the disks that were read."""
    if sk is None or load is None:
        return None
    M = slots(cen(r.out[1][i]["up"][0] - mul(A, sk), Q1))
    return (load["D"] - net.strip(load["D"]) + M + sum(lag(j, r.S, P) * d["shares"][r.task["name"]]["sh"] for j, d in disks.items())) % P


def played(net, r, p, sent, upto=4, new={}):
    """After the reads the adversary runs all peers in S of process p on their old nonces. p has sent round 1, and sent is this message. new holds copies of the new parties after round 0."""
    x = Run(net, r.kind, r.hosts, r.S, r.task["name"], r.new, but=[p.me, *new])
    peers = list(x.p)
    x.p.update({p.me: p, **new})
    x.out[0] = r.out[0]
    for j in peers:
        x.p[j].m["nonce"] = r.out[0][j]
    x.upto(1, peers + list(new))
    x.out[1][p.me] = sent
    return x.upto(upto)


def reads(hosts, i, memory=False, wait=True):
    """Time passes, and then all signers but i are read."""
    for h in hosts.values():
        h.tick(LIFE * wait)
    return {j: h.read(memory) for j, h in hosts.items() if j != i}


def made(net, ek, js=(2, 3)): return {j: net.encaps(ek, net.show(net.rng.bytes(32)))[0] for j in js}
