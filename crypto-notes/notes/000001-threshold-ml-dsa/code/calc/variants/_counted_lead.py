"""The set-up of a group and a coordinator for glaze_counted_toy.py. The coordinator sees messages only. Plays bend its steps."""
from _counted_signer import *

ZERO = bytes(32)


class Group:
    """Hosts, an approved description and an honest dealer. C holds the corrupt parties, which are the last T - 1 or none."""

    def __init__(g, net, rows, sets=(), real=False, cheaters=True, born=True, more=(), liar=True, **extra):
        r = ROWS[rows[0]]
        g.net, g.r, g.rows, g.T, g.C, g.halves = net, r, rows, r["T"], list(range(r["N"] - r["T"] + 1, r["N"])) if cheaters else [], {}
        g.good = [j for j in range(r["N"]) if j not in g.C]
        net.ar = (Real if real else Light)(net)
        ids = [net.pair("sig") for _ in range(r["N"])]
        g.describe = lambda rows, **x: dict(rows=list(rows), sets=list(sets), cd=class_digest(list(rows), list(sets)), ids=[v for _, v in ids]) | x
        g.desc = g.describe(rows, **extra)
        net.seen = g.seen = Seen(net, r, served(g.desc, r), g.good)
        try:
            g.dealer = Dealer(net, g.desc)
        except Refused as e:
            net.refused.append(("dealer", "deal", e.args[0]))
            g.dealer = g.host = None
            return
        d = g.dealer
        g.liar = lambda desc: Dealer(net, desc or g.desc, True, (d.record["pk"], d.record["t"]))
        g.other = Dealer(net, g.desc, True)
        g.g, g.pub = H("g", d.record["pk"]), (d.record["pk"], d.record["t"])
        g.seen.g, g.seen.pub, g.seen.bodies = g.g, g.pub, d.bodies
        descs = {H(x): x for x in [g.desc, *(g.describe(x) for x in more)]}
        g.disk = [dict(name=i, corrupt=i in g.C, id=ids[i], descs=descs, dealers={d.vk} | ({g.other.vk} if liar else set()), reserved={}, keys={}, marks={}, tag={}, trace=set(), lock={}, shared=[], running=[])
                  for i in range(r["N"])]
        g.host = [Host(net, k) for k in g.disk]
        if born:
            [g.confirm(i) for i in range(r["N"])]
            [g.deliver(i) for i in range(r["N"])]

    def ask(g, who, step, **m):
        try:
            return g.net.show(getattr(who, step)(**g.net.show(m)))
        except (KeyError, IndexError, TypeError):
            if not who.corrupt:  # a cheater skips its tests, so it may lack a value
                raise

    def confirm(g, i, d=None):
        m = g.ask(g.host[i], "reserve", **(d or g.dealer).reserve(i))
        g.halves[i] = m["half"]  # the network sees it
        return g.ask(d or g.dealer, "confirm", **m)

    def false(g, i, desc=None):
        """The second listed dealer copies the public key and deals to host i."""
        d = g.liar(desc)
        d.sk, d.vk = g.other.sk, g.other.vk
        d.digest = H("reserve", d.vk, g.pub[0])
        m = g.ask(g.host[i], "reserve", **d.reserve(d.desc["ids"].index(g.desc["ids"][i])))
        return m and g.ask(d, "confirm", **m) and g.ask(g.host[i], "take", **g.ask(d, "hand", number=m["number"]))

    def deliver(g, i, **more):
        m = g.ask(g.dealer, "hand", number=i)
        return m and g.ask(g.host[i], "take", **m, **more) and g.load(i)

    def load(g, i): return g.host[i].load(g=g.g, name=g.dealer.vk)

    def restart(g, i):
        g.host[i].end()
        g.host[i] = Host(g.net, g.disk[i])
        return g.load(i)

    def set(g, t, first=0): return sorted([g.good[(first + x) % len(g.good)] for x in range(t)] + g.C[:g.T - t])
    def broke(g, *claims): return bool(g.seen.broken() & set(claims))
    def pair(g, c, h): return g.disk[c]["keys"][g.g, g.dealer.vk]["body"]["pair"][h]  # a pair key of the cheater c

    def given_up(g):
        """The host has lost its disk, or has dropped the key and passed the second time, so no test bars a false deal. The observer notes the birth apart from its claims."""
        if "false entry" in g.seen.bad:
            g.seen.bad = g.seen.bad - {"false entry"}
            g.net.born = True


class Lead:
    def __init__(L, g, S, B=6, row=None, file=b"file", who=None, asked=None, keys=None, approve=True, stale=(), number=None, deal=None, fitted=True, **more):
        L.g, L.n, L.S, L.B, L.row, L.file, L.more, L.blocks, L.asked = g, g.net, list(S), B, row or g.rows[0], file, more, {}, asked or B
        L.who, L.r, L.T, L.keys = who or [g.host[j] for j in S], ROWS[row or g.rows[0]], len(S), list(keys or S)
        L.approve, L.stale, L.number, L.deal, L.fitted, L.good = approve, stale, number or {}, deal or g.dealer.vk, fitted, [x for x, p in enumerate(L.who) if not p.corrupt]

    def told(L, field, x, plain):
        """The value that the request to place x held."""
        v = L.more.get(field, plain)
        return v(x) if callable(v) else v

    def each(L, step, at=None, **m):
        out = {x: L.g.ask(L.who[x], step, **{k: v(x) if callable(v) else v for k, v in m.items()}) for x in (range(L.T) if at is None else at)}
        return out if all(v is not None for v in out.values()) else None

    def start(L):
        sn = L.each("install", row=L.row, file=L.file) if L.each("keys", [x for x in range(L.T) if L.S[x] not in L.stale], row=L.row, S=L.keys) else None
        L.sn = sn and sn[L.good[0]]
        for p in L.who if sn else ():
            p.corrupt and p.tables.update({L.sn: (L.row, L.file)})
            L.approve and p.approve(L.g.g, L.S, L.asked, L.deal, L.number.get(p.name))
        L.task = sn and task(L.g.g, L.S, L.B, L.r, L.sn)
        L.runs = sn and L.each("start", **dict(S=L.S, B=L.asked, sn=L.sn, sent=L.task) | L.more)
        return L.runs

    def list(L):
        L.sid = H("sid", L.task, [*L.runs.values()])
        L.head, L.entries = L.sid[:HEAD], L.each("list", run=L.runs.get, nonces=[*L.runs.values()])
        return L.entries

    def toss(L, lists=None):
        L.lists = lists or (lambda x: [*L.entries.values()])
        L.secrets = L.each("toss", run=L.runs.get, entries=L.lists)
        return L.secrets

    def seed(L, x, secrets): return H("toss seed", L.g.g, L.told("sn", x, L.sn), H("view", L.sid, L.lists(x)), secrets)

    def link(L, shift=0):
        """Steps 4 and 5 and the final check. Cheaters fit their ties and tags to what each honest member was shown and to the keys that it reads."""
        secrets = [*L.secrets.values()]
        out = L.each("link", run=L.runs.get, secrets=secrets)
        if not out:
            return None
        L.l, S, bad = {x: v[0] for x, v in out.items()}, lambda x: L.told("S", x, L.S), lambda y: L.who[y].corrupt
        L.links = [(sum(v) + shift * (num(L.seed(L.good[0], secrets)) % P)) % P for v in zip(*L.l.values())]
        ties = lambda x: [tied(L.n, L.sid, S(x)[y], L.seed(x, secrets)) if bad(y) else out[y][1] for y in range(L.T)]
        tags = L.each("check", run=L.runs.get, links=L.links, ties=ties)
        last = lambda x: H("view", H("view", L.sid, L.lists(x)), secrets, L.links, ties(x))
        fit = lambda x, y: H("echo", L.g.pair((L.told("of", x, S(x)) if L.fitted else S(x))[y], S(x)[x]), S(x)[y], S(x)[x], last(x))
        return tags and L.each("ready", run=L.runs.get, tags=lambda x: {y: fit(x, y) if bad(y) and not bad(x) else v.get(x) for y, v in tags.items() if y != x})

    def take(L): return L.each("take_pool", sid=L.sid)
    def pool(L, **k): return L.start() and L.list() and L.toss() and L.link(**k) and L.take()

    def commit(L, b):
        out = L.each("commit", head=L.head, b=b)
        if out:
            L.blocks[b] = dict(cms=[v[0] for v in out.values()], cells=[v[1] for v in out.values()], seeds={}, o={}, said={}, z={})
            L.bind(b)
        return out

    def bind(L, b, skip=()):
        x = L.blocks[b]
        x["sums"] = [sum(c[k] for j, c in enumerate(x["cells"]) if j not in skip) % 2048 for k in range(L.r["K"])]
        x["path"] = [L.n.h("sum", L.sid, b, k, v) for k, v in enumerate(x["sums"])]
        x["pads"] = L.n.h("pads", x["cms"])
        x["e"] = L.n.h("bound", x["pads"], L.n.h("root", x["path"]))

    def reveal(L, b, msg, at=None, approve=True, S=None, key=None, **more):
        x, word = L.blocks[b], (key or L.g.g, tuple(S or L.S), msg)
        [L.who[j].approve(*word, L.deal, L.number.get(L.who[j].name)) for j in (range(L.T) if at is None else at) if approve]
        x["msg"], x["mu"] = msg, more.get("mu", ML.message_hash(L.g.pub[0], b"", msg))
        out = L.each("reveal", at, head=L.head, b=b, e=x["e"], word=word, **more)
        x["seeds"].update(out or {})
        return out

    def steer(L, b, seeds=None):
        x = L.blocks[b]
        x["shown"] = seeds or [x["seeds"].get(j, ZERO) for j in range(L.T)]
        opened = [(v - sum(L.n.pads(L.sid, j, b, s, k) for j, s in zip(L.S, x["shown"]))) % 2048 for k, v in enumerate(x["sums"])]
        x["picks"] = [L.n.ar.steer(L.g.pub, L.file, x["mu"], v, L.T) for v in opened]
        x["cts"] = [v[0] if v else bytes(48) for v in x["picks"]]

    def score(L, b, at=None):
        x = L.blocks[b]
        out = L.each("score", at, head=L.head, b=b, cts=x["cts"])
        x["o"].update(out or {})
        return out

    def inside(L, b, k): return L.blocks[b]["picks"][k] and L.n.ar.level <= sum(v[k] for v in L.blocks[b]["o"].values()) % P < L.n.ar.level + L.n.ar.width
    def find(L, b, good=True): return next((k for k in range(L.r["K"]) if L.blocks[b]["picks"][k] and bool(L.inside(b, k)) == good), None)

    def prove(L, b, k, at=None, scores=None, **more):
        x = L.blocks[b]
        x["k"], x["scores"] = k, scores or [x["o"][j][k] for j in range(L.T)]
        m = dict(head=L.head, b=b, k=k, sum=x["sums"][k], path=x["path"], seeds=x["shown"], scores=lambda j: x["scores"])
        out = L.each("prove", at, **m | more)
        x["said"].update(out or {})
        return out

    def answer(L, b, at=None, links=None, **more):
        x = L.blocks[b]
        a, none = b * L.r["K"] + x["k"], dict(path=[ZERO] * L.r["K"], at=0, stmt=(), proof=None)
        said = lambda j: x["said"].get(j, (L.l[j][a], none))
        out = L.each("answer", at, head=L.head, b=b, links=links or [said(j)[0] for j in range(L.T)], proofs=lambda j: [said((j - d) % L.T)[1] for d in range(1, L.T)], **more)
        x["z"].update(out or {})
        return out

    def scored(L, b, msg=b"m", **more): return (b in L.blocks or L.commit(b)) and L.reveal(b, msg, **more) and (L.steer(b) or L.score(b))
    def proved(L, b, msg=b"m", **more): return L.scored(b, msg, **more) and (k := L.find(b)) is not None and L.prove(b, k)

    def sign(L, b, msg=b"m", call={}, **more):
        """One block, as an honest coordinator runs it."""
        x = L.proved(b, msg, **more) and L.answer(b, **call) and L.blocks[b]
        return bool(x) and L.n.ar.combine(L.g.pub, x["picks"][x["k"]], x["z"].values(), msg)

    def signs(L, blocks=None, **more): return sum(L.sign(b, b"m%d" % b, **more) for b in (range(L.B) if blocks is None else blocks))


def collide(a, b):
    """Two sessions have begun. The cheater at the last place draws nonces for both until their heads are equal, which takes about the square root of the number of heads."""
    found = {}, {}
    while not (both := found[0].keys() & found[1].keys()):
        for L, at in zip((a, b), found):
            run = L.g.ask(L.who[-1], "start", S=L.S, B=L.B, sn=L.sn, sent=L.task)
            at[H("sid", L.task, [*(L.runs | {L.T - 1: run}).values()])[:HEAD]] = run
    a.runs[a.T - 1], b.runs[b.T - 1] = (at[min(both)] for at in found)
