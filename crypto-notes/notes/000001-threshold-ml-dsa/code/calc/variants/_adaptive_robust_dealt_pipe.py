"""A small pipeline of tasks, its coordinator and its replay, for adaptive_robust_inputs.py.
A block has the circuit of the small batch. Level 1 also opens a padded sum of integers that each party draws from a seed, as the move of key generation does."""
from _adaptive_robust_dealt_packed import *

SPAN, USES = 2, ("work", "pad")


def lid(x): return H("life", x["party"], x["keys"])
def pid(p): return H(p.pur["f"], p.pur["vk"], p.pur["form"] if forms(p, "form in the purpose") else 0)
def ends_of(p, i, l, a, b): return (i, l, a, b) if p.pur["form"] == "named" and forms(p, "names in labels") else ()
def leaf(p, k, names, co, b, use): return p.net.F(k, "leaf", names, co, b, use)
def mark(names, lf): return H("leaf", names, lf)
def tree(p, k, names, co, r): return [mark(names, leaf(p, k, names, co, b, u)) for b in range(r * SPAN, r * SPAN + SPAN) for u in USES]
def chan(ch): return ("channel", ch["from"], ch["to"], ch["key"], ch["co"], ch["range"], ch["ct"], ch["root"])
def name0(m): return H("name", m["co"], m["b"], m["task"], {j: lid(x) for j, x in m["lives"].items()}, m["dealers"], m["rows"])
def names(p, B, i, l): return ends_of(p, i, l, lid(B["lives"][i]), lid(B["lives"][l]))
def stream(p, B, i, l, lf): return vals(lf, len(ROW) + 1, "deal", names(p, B, i, l), B["V0"])
def follow(B, i, f): return [B["served"][(B["served"].index(i) + t) % len(B["served"])] for t in range(1, f + 2)]
def record(m): return dict(m, served=sorted(m["lives"]), V0=name0(m), V=name0(m), o={}, heads=None)


def deal(p, B, i, lf):
    """The f + 1 points that fix the dealing of i, and its items, from its leaves."""
    st, fo = {l: stream(p, B, i, l, x) for l, x in lf.items()}, follow(B, i, p.rec["f"])
    base = {l: st[l] for l in fo}
    items = {l: [] if l in fo else [(x - y) % P for x, y in zip(at(base, l), st[l])] for l in lf}
    return base, items


def head(B, i, base, items):
    hashes = {l: H(x) for l, x in items.items()}
    g = coin("gamma", B["V0"], i, hashes)
    return dict(hashes=hashes, sums={x: weigh(g, v) for x, v in base.items()})


def point(p, B, i, l, lf, item):
    """The points of l in the dealing of i, and whether the weighted sum passes."""
    st, h = stream(p, B, i, l, lf), B["heads"][i]
    p.form(vec(item, 0 if l in follow(B, i, p.rec["f"]) else len(st)))
    pts = [(x + y) % P for x, y in zip(st, item)] if item else st
    return pts, at({x: [v] for x, v in h["sums"].items()}, l)[0] == weigh(coin("gamma", B["V0"], i, h["hashes"]), pts)


def spot(B, use): return (B["b"] % SPAN) * len(USES) + USES.index(use)
def leads(p, B, i, l, use, x): return l in B["rows"].get(i, ()) and H(x["path"]) == B["rows"][i][l] and x["path"][spot(B, use)] == mark(names(p, B, i, l), x["leaf"])


def path(p, B, i, l, use, x, told=None, pre="base"):
    """The leaf of the channel from i to l. With pre = "base" the tests are those of the base."""
    root, place = B["rows"][i][l], spot(B, use)
    m = mark(names(p, B, i, l), x["leaf"])
    if pre == "base":
        p.form(leads(p, B, i, l, use, x))
    else:
        root = root if p.keeps("root of the view") else told.get((i, l, use), root)
        p.need(path_of_a_leaf=H(x["path"]) == root and m in x["path"], place_of_a_leaf=lambda: m not in x["path"] or x["path"][place] == m)
    return x["leaf"]


def terms(p, B, me, level, X, seed, pads):
    g = B["list"]
    t = padded(me, g, claims(X, level), lambda l, n: vals(H(*pads(min(me, l), max(me, l))), n, names(p, B, min(me, l), max(me, l)), level, B["V"], "sum"))
    if level == 1:
        w = vals(seed, 1, "wide", B["V0"])[0] * inv(lag(tuple(g), 0)[g.index(me)]) % P
        t += padded(me, g, [w], lambda l, n: vals(H(*pads(min(me, l), max(me, l))), n, names(p, B, min(me, l), max(me, l)), level, B["V"], "move"))
    return t


def absorb(B, m):
    """The public record after a message."""
    if m["what"] == "test":
        B["heads"] = {i: h["head"] for i, h in m["heads"].items()}
        B["V"] = H(B["V"], B["heads"])
    if m["what"] == "level" and B.get("asked") != m["level"]:
        B["asked"], B["list"], B["V"] = m["level"], m["list"], H(B["V"], "list", m["list"])
    if m["what"] == "reply":
        B["o"][B["asked"]], B["V"] = m["sums"], H(B["V"], m["sums"])


class Block:
    """The steps of a process on one block."""

    def __init__(c, p, B): c.p, c.B, c.f, c.text, c.pts, c.miss, c.done, c.dead, c.locked, c.seed = p, B, p.rec["f"], {}, {}, {}, set(), False, False, p.fresh()
    def sign(c, n, *m):
        c.text[n] = m
        return hedged(c.p, *m)
    def key(c, i, l): return c.p.sent[lid(c.B["lives"][l]), c.B["co"], c.B["b"] // SPAN][1] if i == c.p.me else c.p.got[lid(c.B["lives"][i]), c.B["co"], c.B["b"] // SPAN][1]
    def lf(c, i, l, use): return leaf(c.p, c.key(i, l), names(c.p, c.B, i, l), c.B["co"], c.B["b"], use)
    def shown(c, i, l, use): return dict(leaf=c.lf(i, l, use), path=tree(c.p, c.key(i, l), names(c.p, c.B, i, l), c.B["co"], c.B["b"] // SPAN))
    def X(c): return dict(zip(ROW, (sum(col) % P for col in zip(*c.pts.values()))))
    def tag(c, i, l, *m): return H("tag", c.lf(i, l, "tag"), names(c.p, c.B, i, l), c.B["V"], *m)

    def answer(c, m, n):
        p, B, f, me, what = c.p, c.B, c.f, c.p.me, m["what"]
        if what == "name":
            return "name", B["V0"], dict(sig=c.sign(n, "name", B["V0"]))
        if what == "deal":
            p.form(me in B["dealers"] and me not in c.pts)
            base, items = deal(p, B, me, {l: c.lf(me, l, "work") for l in B["served"] if l != me})
            p.lie.get("items", lambda x: 0)(items)
            c.pts[me], c.head = at(base, me), head(B, me, base, items)
            return "deal", B["V0"], dict(head=c.head, items=items, sig=c.sign(n, "deal", B["V0"], c.head))
        if what == "test":
            p.form(B["heads"] is None and set(m["heads"]) == set(B["dealers"]) and all(good(p, i, h["sig"], "deal", B["V0"], h["head"]) and len(h["head"]["sums"]) == f + 1 for i, h in m["heads"].items()))
            p.form(all(i == me or H(m["items"][i]) == h["head"]["hashes"][me] and vec(m["items"][i], 0 if me in follow(B, i, f) else len(ROW) + 1) for i, h in m["heads"].items()))
            absorb(B, m)
            c.items = m["items"]
            for i in set(B["dealers"]) - {me}:
                pts, ok = point(p, B, i, me, c.lf(i, me, "work"), m["items"][i])
                if ok:
                    c.pts[i] = pts
                else:
                    c.miss[i] = dict(c.shown(i, me, "work"), dealer=i, victim=me, item=m["items"][i])
            return ("proof", B["V"], dict(proofs=list(c.miss.values()))) if c.miss else ("empty", B["V"], {})
        if what == "show":
            x = m["proof"]
            i, v = x["dealer"], x["victim"]
            p.form(B["heads"] and i in B["heads"] and v in B["served"] and len({i, v, me}) == 3 and H(x["item"]) == B["heads"][i]["hashes"][v])
            p.form(not point(p, B, i, v, path(p, B, i, v, "work", x), x["item"])[1])
            return "shown", B["V"], dict(c.shown(i, me, "work"), item=c.items[i])
        if what == "recover":
            i = m["dealer"]
            p.form(i in c.miss)
            ok = {l: point(p, B, i, l, x["leaf"], x["item"]) for l, x in m["shown"].items() if l != me and leads(p, B, i, l, "work", x) and H(x["item"]) == B["heads"][i]["hashes"][l]}
            ok = {l: x for l, (x, passed) in ok.items() if passed}      # a leaf that fails is left out
            p.form(len(ok) > f)
            c.pts[i] = at(ok, me)
            del c.miss[i]
            return "empty", B["V"], {}
        if what == "level":
            k, g = m["level"], m["list"]
            p.form(B["heads"] and not c.dead and not c.locked and k == len(B["o"]) + 1 <= 2 and k not in c.done and rising(g) and len(g) == 2 * f + 1 and set(g) <= set(B["rows"]) and (B.get("asked") != k or g == B["list"]))
            absorb(B, m)
            if me not in g:
                return "empty", B["V"], {}
            if c.miss:
                return "proof", B["V"], dict(proofs=list(c.miss.values()))
            c.done.add(k)
            t = terms(p, B, me, k, c.X(), c.seed, lambda a, b: (c.lf(a, b, "pad"), c.lf(b, a, "pad")))
            return "terms", B["V"], dict(terms=[(x + p.lie.get(k, 0)) % P for x in t])
        if what == "reply":
            p.form(B.get("asked") == len(B["o"]) + 1 and vec(m["sums"], 2))
            absorb(B, m)
            return "empty", B["V"], {}
        if what == "ends":
            p.form(len(B["o"]) == 2 and not c.miss and not c.dead)
            e = ends(c.X(), B["o"], coin("fold", B["V"]))
            return "ends", B["V"], dict(points=e, sig=c.sign(n, "ends", B["V"], e))
        if what == "lock":
            e = {j: x["points"] for j, x in m["ends"].items() if good(p, j, x["sig"], "ends", B["V"], x["points"])}
            p.form(not c.dead and not c.miss and len(e) > 2 * f and fits(e, f) and (lambda v: v[0] * v[1] % P == v[2])(at(e, 0)))
            c.locked = True
            return "empty", B["V"], {}
        if what == "vote":
            p.form(not c.locked)
            c.dead = True
            return "vote", B["V0"], dict(sig=c.sign(n, "dead", B["V0"]))
        if what == "disclose":
            p.form(not c.locked and len({j for j, x in m["votes"].items() if good(p, j, x, "dead", B["V0"])}) > 2 * f)
            c.dead, peers = True, [l for l, x in m["names"].items() if l != me and good(p, l, x, "name", B["V0"])]
            out = {(me, l, "work"): c.shown(me, l, "work") for l in B["served"] if l != me and me in B["dealers"]}
            out |= {(a, b, u): c.shown(a, b, u) for l in peers if l in B["rows"] for a, b, u in [(me, l, "pad"), (l, me, "pad"), (l, me, "work")]}
            return "seed", B["V0"], dict(seed=c.seed, leaves=out)
        if what == "echo":
            p.form(c.locked and "echo" not in c.done and m["msg"] in p.approved)
            c.done.add("echo")
            c.msg = m["msg"]
            return "tags", B["V"], dict(tags={l: c.tag(me, l, "use", c.msg) for l in B["served"] if l != me})
        p.form(what == "open" and "echo" in c.done and len({me} | {j for j, t in m["tags"].items() if j in B["rows"] and j != me and t == c.tag(j, me, "use", c.msg)}) > 2 * f)
        return "points", B["V"], dict(z=[(B["o"][1][0] + c.X()["l"] + coin("c", B["V"], c.msg) * p.share) % P])


class Process(Numbered):
    def __init__(s, net, disk, corrupt=False, dk=None):
        Party.__init__(s, net, disk["me"], corrupt)
        s.pur, s.me, s.sk, s.share, s.lie = disk["pur"], disk["me"], disk["sk"], disk["share"], {}
        s.rec = dict(digest=H(pid(s), disk["name"]), f=s.pur["f"], vk=s.pur["vk"])
        s.dk = dk or {j: s.fresh() for j in s.pur["vk"] if j != s.me}
        net.sks.update({flow(32, "kem", k): k for k in s.dk.values()})
        keys = {j: flow(32, "kem", k) for j, k in s.dk.items()}
        s.life = dict(party=s.me, keys=keys, sig=s.base("life", keys))
        s.lives, s.sent, s.got, s.blocks, s.approved = {lid(s.life): s.life}, {}, {}, {}, set()

    def base(s, *m): return s.net.sign(s.sk, pid(s), s.me, *m)
    def signed(s, j, sig, *m): return j in s.pur["vk"] and s.net.valid(s.pur["vk"][j], sig, pid(s), j, *m)

    @step()
    def announce(s): return s.seal("life", 0, 0, s.life)

    @step("life", "co", "range")
    def send_channel(s, life, co, range):
        j = life["party"]
        s.form(j != s.me and s.signed(j, life["sig"], "life", life["keys"]))
        s.lives[lid(life)] = life
        if (lid(life), co, range) not in s.sent:
            ek = life["keys"][s.me]
            ct, k = s.net.encaps(ek, s.fresh())
            ch = {"from": lid(s.life), "to": lid(life), "key": H(ek), "co": co, "range": range, "ct": ct, "root": H(tree(s, k, ends_of(s, s.me, j, lid(s.life), lid(life)), co, range))}
            s.sent[lid(life), co, range] = dict(ch, sig=s.base(*chan(ch))), k
        return s.seal("channel", 0, H(j, co, range), s.sent[lid(life), co, range][0])

    @step("life", "ch")
    def take_channel(s, life, ch):
        i = life["party"]
        s.form(i != s.me and s.signed(i, life["sig"], "life", life["keys"]) and (ch["from"], ch["to"], ch["key"]) == (lid(life), lid(s.life), H(s.life["keys"][i])) and s.signed(i, ch["sig"], *chan(ch)))
        s.lives[lid(life)] = life
        k = s.net.decaps(s.dk[i], ch["ct"])
        if H(tree(s, k, ends_of(s, i, s.me, ch["from"], ch["to"]), ch["co"], ch["range"])) != ch["root"]:
            return dict(seed=s.dk[i])
        s.got.setdefault((ch["from"], ch["co"], ch["range"]), (ch, k))
        return True

    @step("name", "number", "msg")
    def deliver(s, name, number, msg):
        if name not in s.blocks:
            s.form(msg["what"] == "name" and number == 1 and name0(msg) == name and msg["task"] == s.rec["digest"] and lid(msg["lives"][s.me]) == lid(s.life) and all(x["party"] == j for j, x in msg["lives"].items()))
            s.form(all((c.B["co"], c.B["b"]) != (msg["co"], msg["b"]) for c in (x["core"] for x in s.blocks.values())) and len(msg["dealers"]) > 2 * s.rec["f"] and set(msg["rows"]) == set(msg["dealers"]) and s.me in msg["rows"])
            r, key = msg["rows"], lambda j: (lid(msg["lives"][j]), msg["co"], msg["b"] // SPAN)
            s.form(all(key(l) in s.sent and r[s.me][l] == s.sent[key(l)][0]["root"] and (l not in r or key(l) in s.got and r[l][s.me] == s.got[key(l)][0]["root"]) for l in msg["lives"] if l != s.me))
            s.blocks[name] = dict(name=name, n=0, run=name, sent={}, core=Block(s, record(msg)))
        return s.take(s.blocks[name], number, msg)

    @step("accused", "taken", "seed", "leaves", "items", "compared", "roots?")
    def replay(s, accused, taken, seed, leaves, items, compared, roots=None):
        """The replay, each batch and pipeline. leaves and items may come from anyone."""
        s.form(taken[0][1]["what"] == "name" and accused in taken[0][1]["lives"] and all(x["party"] == j for j, x in taken[0][1]["lives"].items()))
        B, h = record(taken[0][1]), accused
        s.need(task_of_the_replay=B["task"] == s.rec["digest"])
        s.read(compared, h)
        history(s, B["V0"], taken, compared)
        sd = s.read(seed, h, "seed_signed")
        s.need(kind_of_a_disclosure=seed["kind"] == "seed", seed_under_this_name=seed["view"] == B["V0"], kinds_that_are_compared=compared["kind"] in ("deal", "terms"))
        s.form("seed" in sd)
        for _, m in taken:
            absorb(B, m)
        differs(s, compared, lambda: s.again(B, h, taken[-1][1], sd["seed"], leaves, items, roots))
        return s.verdict(h)

    def again(s, B, h, last, seed, leaves, items, roots):
        """The answer of h to the last message, from leaves and items."""
        f = s.rec["f"]

        def lf(i, l, use):
            s.form((i, l, use) in leaves)
            return path(s, B, i, l, use, leaves[i, l, use], roots or {}, "replay")

        def pt(i, l, pre):
            s.form((i, l) in items)
            s.need(**{pre + "item": H(items[i, l]) == B["heads"][i]["hashes"][l]})
            return point(s, B, i, l, lf(i, l, "work"), items[i, l])
        if last["what"] == "deal" or h in B["dealers"]:
            base, its = deal(s, B, h, {l: lf(h, l, "work") for l in B["served"] if l != h})
        if last["what"] == "deal":
            return "deal", B["V0"], dict(head=head(B, h, base, its), items=its)
        s.form(last["what"] == "level" and B["heads"] and last["level"] == len(B["o"]) + 1 and h in B["list"])
        pts = {h: at(base, h)} if h in B["dealers"] else {}
        for i in set(B["dealers"]) - {h}:
            own, ok = pt(i, h, "own_") if (i, h, "work") in leaves else (None, False)
            if not (ok or own and not s.keeps("sum at the accused")):
                others = {l: pt(i, l, "others'_") for l in B["served"] if l not in (i, h) and (i, l, "work") in leaves}
                others = {l: x for l, (x, passed) in others.items() if passed or not s.keeps("sum at the others")}
                s.need(count_of_the_others=len(others) > f)
                s.form(others)
                own = at(dict(sorted(others.items())[-f - 1:]), h)
            pts[i] = own
        X = dict(zip(ROW, (sum(col) % P for col in zip(*pts.values()))))
        return "terms", B["V"], dict(terms=terms(s, B, h, last["level"], X, seed, lambda a, b: (lf(a, b, "pad"), lf(b, a, "pad"))))


class Hub(Lead):
    """The coordinator of blocks. p maps parties to processes."""

    KINDS = dict(name=["name"], deal=["deal"], test=["proof", "empty"], show=["shown"], recover=["empty"], level=["terms", "empty", "proof"], reply=["empty"], ends=["ends"], lock=["empty"],
                 vote=["vote"], disclose=["seed"], echo=["tags"], open=["points"])
    early = ()

    def view(s, B, msgs):
        R = record(msgs[0])
        for m in msgs:
            if m["what"] == "reply" and "asked" not in R:      # a history with a reply and no list gives no view
                raise Refused("form")
            absorb(R, m)
        return R["V0"] if msgs[-1]["what"] in ("name", "deal", "vote", "disclose") else R["V"]

    def count(s, B): return 2
    def waits(s, B, j, msg): return False
    def excused(s, msg): return msg["what"] == "show"      # nobody owes a shown leaf

    def inside(s, B, j, msg, kind, b):
        p = s.p[s.me]
        if msg["what"] not in ("vote", "disclose"):
            s.need(earlier_messages_taken=not any(i == j and h != H(msg) and what in ("test", "level", "reply") for (i, h), what in B.get("left", {}).items()))
        if kind == "name":
            s.need(signature_on_the_name=lambda: good(s, j, b["sig"], "name", B["V0"]))
        if kind == "deal":
            s.need(signature_on_a_header=lambda: good(s, j, b["sig"], "deal", B["V0"], b["head"]),
                   hashes_in_a_header=lambda: len(b["head"]["sums"]) == s.f + 1 and set(b["items"]) == set(B["served"]) - {j}
                   and all(H(x) == b["head"]["hashes"][l] and vec(x, 0 if l in follow(B, j, s.f) else len(ROW) + 1) for l, x in b["items"].items()))
        if kind == "shown":
            i = msg["proof"]["dealer"]
            s.need(path_of_a_shown_leaf=lambda: leads(p, B, i, j, "work", b), item_of_a_shown_leaf=lambda: H(b["item"]) == B["heads"][i]["hashes"][j], sum_of_a_shown_leaf=lambda: point(p, B, i, j, b["leaf"], b["item"])[1])
        if kind == "ends":
            s.need(signature_on_ends=lambda: good(s, j, b["sig"], "ends", B["V"], b["points"]))
        if kind == "vote":
            s.need(signature_on_a_vote=lambda: good(s, j, b["sig"], "dead", B["V0"]))
        if kind == "seed":
            owed = {(j, l, "work") for l in B["served"] if l != j} | {x for l in msg["names"] if l != j for x in [(j, l, "pad"), (l, j, "pad"), (l, j, "work")]}
            s.need(paths_in_a_disclosure=lambda: all(leads(p, B, *x, y) for x, y in b["leaves"].items()), a_disclosure_is_whole=lambda: "seed" in b and owed <= set(b["leaves"]))

    def proves(s, j, msgs, body):
        """The tests of the base on the proofs of party j. The labels are those of the coordinator's own process."""
        R, p = record(msgs[0]), s.p[s.me]
        [absorb(R, m) for m in msgs]
        xs = body.get("proofs")
        p.form(xs and all(x["victim"] == j and x["dealer"] != j and x["dealer"] in R["heads"] and H(x["item"]) == R["heads"][x["dealer"]]["hashes"][j] for x in xs))
        return not any(point(p, R, x["dealer"], j, path(p, R, x["dealer"], j, "work", x), x["item"])[1] for x in xs)

    def open(s, b, served=None, dealers=None, co="hub"):
        """Each served party takes its channels, and only dealers take numbered messages. A party toward which some dealer sends no channel is not served. Gives None if a dealer gives no name or no dealing."""
        served = served or sorted(s.p)
        dealers = dealers or served
        lives = {j: s.p[j].life for j in served}
        chans = {(i, l): s.net.show(s.p[i].send_channel(life=lives[l], co=co, range=b // SPAN)) for i in dealers for l in served if i != l}
        served = [l for l in served if all(chans[i, l] for i in dealers if i != l)]
        if not set(dealers) <= set(served):
            return None
        lives, s.sealed = {j: lives[j] for j in served}, chans
        chans = {x: ch["body"] for x, ch in chans.items() if x[1] in served}
        for (i, l), ch in chans.items():
            s.net.show(s.p[l].take_channel(life=lives[i], ch=ch))
        m = dict(what="name", co=co, b=b, task=s.rec["digest"], lives=lives, dealers=dealers, rows={i: {l: chans[i, l]["root"] for l in served if l != i} for i in dealers})
        B = dict(record(m), name=name0(m), M=served, n=dict.fromkeys(served, 0), taken={j: [] for j in served}, got={j: [] for j in served}, chans=chans, first=m)
        B["names"] = {j: x["body"]["sig"] for j in dealers for x in [s.send(B, j, m)] if x}
        B["M"] = sorted(B["names"])
        if B["M"] != dealers:
            return None
        B["deals"] = {j: x["body"] for j in dealers for x in [s.send(B, j, dict(what="deal"))] if x}
        if sorted(B["deals"]) != dealers:
            return None
        B["items"] = {(i, l): x for i, d in B["deals"].items() for l, x in d["items"].items()}
        heads = {j: dict(head=d["head"], sig=d["sig"]) for j, d in B["deals"].items()}
        B["fit"] = {j: s.send(B, j, dict(what="test", heads=heads, items={i: B["items"][i, j] for i in heads if i != j})) for j in B["M"]}
        absorb(B, dict(what="test", heads=heads))
        B["leaves"] = {}
        return B

    def recover(s, B, j, told=None):
        """All others are asked once. The parties in s.early answer first, and an honest coordinator stops at f + 1 leaves that pass its tests."""
        for x in (told or B["fit"][j])["body"].get("proofs", ()):
            got = [(l, y["body"]) for l in sorted(B["M"], key=lambda l: l not in s.early) if l not in (x["dealer"], j) for y in [s.send(B, l, dict(what="show", proof=x))] if y]
            shown = dict(got if s.corrupt else got[:s.f + 1])
            B["leaves"] |= {(x["dealer"], l, "work"): dict(leaf=y["leaf"], path=y["path"]) for l, y in (shown | {j: x}).items()}
            if len(shown) > s.f or s.corrupt:      # with fewer it waits
                s.send(B, j, dict(what="recover", dealer=x["dealer"], shown=shown))

    def all(s, B, m):
        got = {j: s.send(B, j, m) for j in B["M"]}
        absorb(B, m)
        return got

    def run(s, B, group=None):
        g = group or B["M"][-2 * s.f - 1:]
        for level in (1, 2):
            m = dict(what="level", level=level, list=g)
            got = s.all(B, m)
            for j in [j for j in g if got[j] and got[j]["kind"] == "proof"]:      # leaves are shown on the proof, and the request is asked again
                s.recover(B, j, got[j])
                got[j] = s.send(B, j, m)
            if any(got[j]["kind"] == "proof" if got[j] else j in B.get("silent", ()) for j in g):      # the task stays outstanding, and its debtor is not free
                return False
            s.all(B, dict(what="reply", sums=s.total(got, g)))
        e = {j: x["body"] for j, x in s.all(B, dict(what="ends")).items() if x}
        on = s.fitting(e)
        if not on:      # a step that does not yet decode waits
            return False
        if (lambda v: v[0] * v[1] % P == v[2])(at({j: e[j]["points"] for j in on}, 0)):
            got = s.all(B, dict(what="lock", ends={j: e[j] for j in on}))
            return all(got[j] for j in on)
        s.kill(B)
        return False

    def kill(s, B, hide=()):
        votes = {j: x["body"]["sig"] for j, x in s.all(B, dict(what="vote")).items() if x}
        if len(votes) <= 2 * s.f and s.keeps("count of votes"):
            return
        B["seeds"] = {j: x for j, x in s.all(B, dict(what="disclose", votes=votes, names={j: x for j, x in B["names"].items() if j not in hide})).items() if x}
        for x in B["seeds"].values():
            B["leaves"] = x["body"]["leaves"] | B["leaves"]

    def use(s, B, msg):
        got = s.all(B, dict(what="echo", msg=msg))
        B["z"] = {j: x["body"]["z"] for j in B["M"] for x in [got[j] and s.send(B, j, dict(what="open", tags=s.tags(got, j)))] if x}
        return at(B["z"], 0)[0] if len(B["z"]) > 2 * s.f and fits(B["z"], s.f) else None

    def case(s, B, j, k): return dict(accused=j, taken=B["taken"][j][:k + 1], seed=B["seeds"][j], leaves=dict(B["leaves"]), items=dict(B["items"]), compared=B["got"][j][k])
