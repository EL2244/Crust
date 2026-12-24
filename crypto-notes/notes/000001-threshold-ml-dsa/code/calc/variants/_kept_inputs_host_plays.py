"""A coordinator for section 2, honest runs, and the moves of a lying one beside two cheaters at 3 of 5."""
from _kept_inputs_host import *


class Cheat(Rime):
    plan = None

    def pieces(s, st, t, tk, d):
        p = Rime.pieces(s, st, t, tk, d)
        s.plan and s.plan(p, d)
        return p


class Group:
    def __init__(G, net, form="proved", bad=(1, 2), T=3, N=5, full=False, K=6, b=None, nw=2):
        G.net, G.g, G.d = net, Key(net, T, N, full), dict(form=form, K=K, b=b or dict(proved=3, two=2, sent=1)[form], nw=nw, options=0)
        G.p = {i: (Cheat if i in bad else Rime)(net, G.g, i, i in bad) for i in range(1, N + 1)}
        G.ok = all([p.join(**G.d) for p in G.p.values()])


class Run:
    """One session. fake maps a place of the list to the cheater who commits there."""

    def __init__(r, G, msg, S=(1, 2, 3), h=1, host=None, at_commit=None, fake={}, approve=True):
        r.G, r.net, r.g, r.d, r.msg, r.S, r.h, r.mu = G, G.net, G.g, G.d, msg, S, None if G.d["form"] == "sent" else h, G.g.mu(msg)
        approve and r.net.approved.add(msg)
        r.host, r.rest = host or r.h, [l for l in S if l != r.h]
        r.hd = {l: G.p[l].offer() for l in set(r.rest) | {r.host} - {None}}
        r.salt = r.net.rng.bytes(32)
        r.c, r.sd, r.y, r.fake = {l: G.p[l].commit(hd=r.hd[l], salt=r.salt) for l in r.rest if l != r.host}, {}, {}, fake
        for l in fake:
            r.y[l], r.sd[l] = np.rint(r.net.rng.standard_normal((r.d["K"], 2816))*np.sqrt(r.g.var)).astype(np.int64), r.net.rng.bytes(48)
            r.c[l] = dict(cm=r.net.h("commit", r.g.gid, l, r.sd[l]), sw=np.array([cell(r.g.image(v)) for v in r.y[l]]) + pads(r.g.gid, l, r.sd[l], r.d["K"]))
        r.root = r.host and G.p[r.host].hcommit(hd=r.hd[r.host], salt=r.salt, S=at_commit or S) or dict(nm=None, rt=None)
        r.sum(sum((r.c[l]["sw"] for l in r.rest), np.zeros((r.d["K"], 1536), np.int64)))

    def sum(r, total): r.total, r.tree = total % 1024, sums(r.net, r.g, total % 1024)
    def st(r, l): return r.G.p[l].states[r.hd[l]]      # for cheaters only

    def reveal(r, **over):
        r.f = dict(S=r.S, h=r.h, cms=tuple(r.c[l]["cm"] for l in r.rest), sr=r.tree.root, msg=r.msg, **r.root) | over
        got = {l: r.G.p[l].reveal(hd=r.hd[l], **r.f) for l in r.rest if l != r.host and (l == 3 or l not in r.fake)}
        r.sd |= {l: x for l, x in got.items() if x and l not in r.fake}
        r.mu, f = over.get("mu", r.mu), r.f
        r.ssid = r.net.h("session", r.g.gid, r.mu, f["S"], f["h"], f["cms"], f["nm"], f["rt"], f["sr"])
        return all(r.sd.get(l) for l in r.rest) and (not r.host or r.G.p[r.host].corrupt or r.G.p[r.host].hreveal(hd=r.hd[r.host], total=r.total, **f))

    def sds(r): return [r.sd[l] for l in r.rest]
    def w(r, j, hi=0): return r.g.point(beside(r.g, (r.total[j] - sum(pads(r.g.gid, l, r.sd[l], r.d["K"])[j] for l in r.rest)) % 1024, hi))
    def pick(r, j, k, mu=None): return r.g.run(mu or r.mu, r.w(j, r.st(r.host)["p"][j, k]["hi"] if r.host else 0))[1]
    def cts(r, k, mu=None): return [(r.pick(j, k, mu) or (0, NONE))[1] if (j, k) in r.st(r.host)["p"] else NONE for j in range(r.d["K"])] if r.host else [(r.pick(j, 0, mu) or (0, NONE))[1] for j in range(r.d["K"])]
    def parts(r, want): return {j: dict(v=r.total[j], salt=b"", path=r.tree.path(j)) for j in want}

    def ask(r, want, k, said=None, view=None, sizes=SIZES, other={}):
        """The request of Respond from the state of a cheating host, for leaf k of each wanted attempt. said lists (leaf, verdict)."""
        d = r.d
        if not r.host:
            return dict(want=want, sds=r.sds(), sums=r.parts(want), ks={}, cells={}, rules={}, pf=None)
        o, st = r.G.p[r.host], r.st(r.host)
        said = [(m, "no") for m in range(k)] + [(k, "yes")]*(k != d["b"] - 1) if said is None else said
        rows = [((j, m), st["p"][j, m].get("slot", slot(d, j, m)), st["p"][j, m]["rule"]["v"], other.get(m) or r.pick(j, m)[1], v) for j in want for m, v in said if d["form"] == "proved" and r.pick(j, m)]
        show = lambda kind, a: o.show(st, kind, a) | dict(pos=st["p"][a][kind]["pos"])
        return dict(want=want, sds=r.sds(), sums=r.parts(want), ks=dict.fromkeys(want, k), cells={(j, m): show("cell", (j, m)) for j in want for m in (range(k + 1) if d["form"] == "proved" else [k])}, rules={x[0]: show("rule", x[0]) for x in rows},
                    pf=dict(digest=st["digest"], path=st["tree"].path(0), pos=0, pi=r.net.prove(st["digest"], view or r.ssid, r.h, st["nm"], False, rows, sizes) or b"", slots={x[0]: x[1] for x in rows}, sizes=sizes) if rows else None)

    def cheats(r, j, ct, lb, y):
        """The responses of the cheaters, on the nonces y."""
        g = r.g
        return [(y[l][:1280] + times(ball(ct), g.share(l, r.S)[:1280])*pow(g.L, -1, Q) + sum(r.G.p[l].mask(m, lb, j) for m in r.S if m != l)) % Q for l in y]


def honest(net, form, T, N, signatures, got):
    G, done = Group(net, form, (), T, N, True, 8), 0
    for m in range(signatures):
        msg, S, sig = b"message %d" % m, tuple(sorted(map(int, 1 + net.rng.choice(N, T, replace=False)))), None
        while not sig:
            r = Run(G, msg, S, S[m % T])
            r.reveal()
            cts = G.p[r.h].pick(hd=r.hd[r.h], sds=r.sds()) if r.h else r.cts(0)
            flags = [G.p[l].sign(hd=r.hd[l], cts=cts) for l in r.rest]
            live = [j for j in range(8) if all(f[j] for f in flags)]
            want = sorted({j % 2: j for j in live}.values()) if form == "proved" else live[:4]
            o = G.p[r.h].prove(hd=r.hd[r.h], want=want) if r.h else dict(ks={}, cells={}, rules={}, pf=None, z={j: 0 for j in want})
            z = o.pop("z")
            want = sorted(z)
            zs = [G.p[l].respond(hd=r.hd[l], want=want, sds=r.sds(), sums=r.parts(want), **o) for l in r.rest] + [z]
            for j in want:
                w = r.w(j, o["cells"][j, o["ks"][j]]["v"] if r.h else 0)
                sig = sig or G.g.join(w, G.g.run(r.mu, w)[1], [x[j] for x in zs])
        done += net.forged(G.g, msg, sig) and not ML.stock_verify(ps, G.g.pk, b"", msg + b"x", sig)
    got.append((form, T, N, done, signatures))
    return done == signatures and not net.events and not net.refused


def says(*v, more=None):
    """The rules of a cheating host, by leaf."""
    def plan(p, d):
        for (j, k), x in p.items():
            x["r"] = rule(v[min(k, len(v) - 1)])
        more and more(p, d)
    return plan


def push(net, plan, k, early=None, late=None, last=None, only=lambda j: True, size=1, tries=3, run={}, over={}, ask={}, flag=True, **group):
    """A cheating host and one more cheater lead the remote signer 3 to leaf k. early, late and last change the run before Reveal, after it, and the request of Respond."""
    G = Group(net, **group)
    G.p[1].plan = plan
    for n in range(tries if G.ok else 0):
        r = Run(G, b"m %d" % n, **run)
        early and early(r)
        if r.reveal(**over):
            late and late(r)
            cts = r.cts(k)
            flags = G.p[3].sign(hd=r.hd[3], cts=cts) or []
            want = [j for j, f in enumerate(flags) if f == flag and cts[j] != NONE and only(j)][:size]
            if len(want) == size:
                req = r.ask(want, k, **ask)
                last and last(r, req, want[0])
                G.p[3].respond(hd=r.hd[3], **req)
        if net.events:
            return


def forge(net, form, how, me):
    """A signature on a message that was never approved, beside the honest party me, or at an input that the roots of the session do not give."""
    G, other = Group(net, form, tuple({1, 2, 3} - {me}), full=True), b"other"
    G.p[1].plan = says("yes")
    for n in range(8):
        r = Run(G, other if how == "approval" else b"m %d" % n, approve=how != "approval", **(dict(h=2, host=1, fake={1: 2}) if how == "host" else {}))
        if how == "seeds":
            r.c[2]["cm"] = net.h("commit", G.g.gid, 2, b"x")
        if not r.reveal(**dict(mu=dict(mu=G.g.mu(other)), root=dict(rt=bytes(32)), sum=dict(sr=bytes(32))).get(how, {})):
            continue
        mu, bad = G.g.mu(other) if how == "value" else r.mu, {l: G.p[l].states[r.hd[l]]["y"] for l in r.rest if l not in (me, r.host)} | {r.fake[l]: r.y[l] for l in r.fake}
        cts = G.p[1].pick(hd=r.hd[1], sds=r.sds()) if me == 1 else r.cts(0, mu)
        flags = [x != NONE for x in cts or []] if me == 1 else G.p[3].sign(hd=r.hd[3], cts=cts)
        want = sorted({j % 2: j for j, f in enumerate(flags) if f}.values())
        o = cts and (G.p[1].prove(hd=r.hd[1], want=want) if me == 1 else dict(z=G.p[3].respond(hd=r.hd[3], **r.ask(want, 0)) or {}))
        for j, z in o["z"].items() if o else ():
            p = r.host and me != 1 and r.st(1)["p"][j, 0]
            w = r.w(j, o["cells"][j, o["ks"][j]]["v"] if me == 1 else p["hi"] if p else 0)
            (x, pick), lb = G.g.run(mu, w), net.h("challenges", r.ssid, cts)
            sig = G.g.join(w, pick, [z] + r.cheats(j, cts[j], lb, {l: y[j] for l, y in bad.items()} | ({1: p["y"]} if p else {})))
            if net.forged(G.g, other if mu == G.g.mu(other) else r.msg, sig) and picks(net, G.g, G.d, r.f | dict(mu=r.mu), j, net.now, None, False).get(cts[j]) != x[pick[0]]:
                net.events.add("unreleased")
        if net.events & {"forgery", "unreleased"}:
            return


def at_host(net, how, form="proved", tries=4):
    """Two cheaters beside the honest host 1."""
    G = Group(net, form, (2, 4) if how == "set" else (2, 3))
    G.p[1].band = 1.0 if how == "soft" else None
    for n in range(tries):
        r = Run(G, b"m %d" % n, **dict(set=dict(S=(1, 2, 4), at_commit=(1, 2, 3)), alone=dict(S=(1,))).get(how, {}))
        cts = r.root["rt"] and r.reveal() and G.p[1].pick(hd=r.hd[1], sds=r.sds())
        live = [j for j, x in enumerate(cts or []) if x != NONE and (how not in ("slots", "twice") or j % 2 == 0)]
        if how in ("again", "commit") and cts:
            how == "commit" and G.p[1].hcommit(hd=r.hd[1], salt=r.salt, S=r.S)
            r.sum(r.total + 1)
            G.p[1].hreveal(hd=r.hd[1], total=r.total, **r.f | dict(sr=r.tree.root)) and G.p[1].pick(hd=r.hd[1], sds=r.sds())
        if how == "pick" and cts:
            G.p[1].pick(hd=r.hd[1], sds=r.sds())
        for want in [live] if how == "slots" else [[j] for j in live] if how == "twice" else [sorted({j % 2: j for j in live}.values())]:
            cts and G.p[1].prove(hd=r.hd[1], want=want)
        if net.events:
            return


def twice(net, how):
    """Steps of the remote signer 3 come again, on the other leaf."""
    G = Group(net, "two")
    for n in range(4):
        r = Run(G, b"m %d" % n)
        r.reveal()
        for k in (0, 1):
            if k and how == "commit":
                G.p[3].commit(hd=r.hd[3], salt=r.salt) and r.reveal()
            if not k or how != "respond":
                flags = G.p[3].sign(hd=r.hd[3], cts=r.cts(k))
            if flags and how in ("both", "respond"):
                G.p[3].respond(hd=r.hd[3], **r.ask([j for j, f in enumerate(flags) if f][:4], k))


def label(net):
    """One label for the masks of two sessions, beside an honest signer that never responds."""
    G, got = Group(net, "two", (1,)), {}
    g, lb = G.g, bytes(32)
    for n in range(4):
        r = Run(G, b"m %d" % n)
        r.reveal()
        cts = r.cts(0)
        flags = G.p[3].sign(hd=r.hd[3], cts=cts, lb=lb)
        for j, z in (G.p[3].respond(hd=r.hd[3], **r.ask([j for j, f in enumerate(flags) if f][:4], 0)) or {}).items():
            c, z2 = got.setdefault(j, (ball(cts[j]), z))
            seen, true = ML.centred(g.L*(z - z2) % Q) % g.L, times(ball(cts[j]) - c, g.share(3, r.S)[:1280]) % g.L
            if true.any() and (seen == true).all():
                net.events.add("share")


def unfit(net):
    """The challenges with the largest autocorrelation among 4,000."""
    G = Group(net, "sent", K=20)
    r = Run(G, b"m")
    r.reveal()
    G.p[3].sign(hd=r.hd[3], cts=sorted((net.rng.bytes(48) for _ in range(4000)), key=lambda x: -(K.auto(ball(x))[1:128]**2).sum())[:20])


# ---- changes to a run or to a request ----
def twin(p, d): [p[j, 1].update(at=(j, 0)) for j in range(d["K"])]
def shifted(p, d): [p[j, 0].update(slot=(slot(d, j, 0) + 1) % (d["nw"]*d["b"])) for j in range(d["K"])]
def hidden(p, d): [x.update(r=rule("no" if j and not k else "yes")) for (j, k), x in p.items()]      # a false refusal in attempt 0 stands behind a true one on its slot
def equal(p, d): [p[j, 1].update(hi=p[j, 0]["hi"]) for j in range(d["K"])]


def beyond(p, d):
    """Leaf b of an even attempt stands at the position of leaf 0 of the next one."""
    for j in range(0, d["K"], 2):
        p[j, d["b"]] = p.pop((j + 1, 0)) | dict(put=(j + 1, 0), r=rule("yes"))


def swap(r):
    """Leaf 1 is shown as leaf 0."""
    p = r.st(1)["p"]
    for j in range(r.d["K"]):
        p[j, 0] = p[j, 0] | dict(cell=p[j, 1]["cell"], hi=p[j, 1]["hi"])


def ahead(r):
    r.sd |= {l: r.st(l)["sd"] for l in r.rest if l != 3}
    r.cts(0)


def reseed(r): r.sd[2] = r.net.rng.bytes(48)


def resum(r, bind=False):
    tree = r.tree
    r.sum(r.total + r.net.rng.integers(0, 1024, 1536))
    if bind:
        r.reveal()
    else:
        r.tree = tree


def recell(r):
    for x in r.st(1)["p"].values():
        x["hi"] = x["cell"]["v"] = r.net.rng.integers(0, 1024, 1536)


def rerule(r):
    for (j, k), x in r.st(1)["p"].items():
        x["rule"]["v"] = (rule("no" if k == 0 else "yes") - r.st(1)["u"][slot(r.d, j, k)]) % P


def reblock(r):
    st = r.st(1)
    u = st["u"].copy()
    for j in range(r.d["nw"]):
        u[slot(r.d, j, 0)] = (rule("no") - st["p"][j, 0]["rule"]["v"]) % P
    st["digest"] = r.net.leaf("block", r.g.gid, 1, st["nm"], 0, (u, None), b"late")


def rename(r): r.st(1)["nm"] = bytes(32)      # the true root was bound under this name


def lent(net):
    """The cheater 1 is named as host, with the name and root of a host state of the honest party 3. The cells open later, in a session whose host is 3."""
    G = Group(net, "two")
    for n in range(4):
        a, r = Run(G, b"a %d" % n, h=3), Run(G, b"m %d" % n)
        r.root = a.root
        r.reveal(), a.reveal()
        cts = G.p[3].pick(hd=a.hd[3], sds=a.sds())
        o = G.p[3].prove(hd=a.hd[3], want=[j for j, x in enumerate(cts) if x != NONE][:4])
        ks, cells = o["ks"], o["cells"]
        cts = [(G.g.run(r.mu, r.w(j, cells[j, ks[j]]["v"]))[1] or (0, NONE))[1] if j in ks else NONE for j in range(G.d["K"])]
        want = [j for j, f in enumerate(G.p[3].sign(hd=r.hd[3], cts=cts)) if f]
        want and G.p[3].respond(hd=r.hd[3], want=want, sds=r.sds(), sums=r.parts(want), ks={j: ks[j] for j in want}, cells={(j, ks[j]): cells[j, ks[j]] for j in want}, rules={}, pf=None)


def elsewhere(r, req, j):
    x = value(r.net, rule("mixed"), "no", lambda _: True)
    req.update(r.ask([j], 1, other={0: x}), rows={(j, 0): x})


def rows():
    yes, even, two = says("yes"), lambda j: j % 2 == 0, dict(form="two")
    past = [play("choice", push, says("no", more=beyond), 3, only=even), play("choice", push, beyond, 2, only=even, form="two")]
    table = (("two leaves", "(V1) b = 2: a response on leaf 3 of four", [play("choice", push, None, 3, form="two", b=4)]),
             ("room", "(V1) M > 2: a pick among two values at M = 1.985", [play("choice", push, None, 1, form="two", N=4)]),
             ("form", "the form comes from the description: a response off the choice", [play("choice", push, yes, 1, last=lambda r, q, j: q.update(form=two, cells={(j, 1): q["cells"][j, 1]}, rules={}, pf=None))]),
             ("once commit", "Commit comes once for a handle: a nonce is tested twice", [play("two tests", twice, "commit"), play("two tests", at_host, "commit")]),
             ("once reveal", "Reveal comes once: off the choice", [play("choice", push, yes, 0, late=lambda r: resum(r, True))]),
             ("once sign", "Sign comes once: a nonce is tested twice", [play("two tests", twice, "sign")]), ("once sign, once respond", "Sign and Respond come once, both: the share", [play("key", twice, "both")]),
             ("once host reveal", "Reveal comes once at the host: a nonce is tested twice", [play("two tests", at_host, "again")]),
             ("once prove", "Prove comes once: a difference of rules", [play("rules", at_host, "twice")]),
             ("draw labels", "labels hold the leaf: a nonce is tested twice", [play("two tests", at_host, "", "two")]),
             ("position", "positions are formed: off the choice", [play("choice", push, says("yes", more=twin), 0, late=swap), play("choice", push, says("yes", more=twin), 0, late=swap, b=2)]),
             ("leaf party", "a leaf names its party: off the choice", [play("choice", lent)]),
             ("slot", "slots are formed: off the choice", [play("choice", push, says("no", "yes", more=shifted), 1, tries=6)]),
             ("proof sizes", "the counts of a proof are formed: off the choice", [play("choice", push, yes, 1, ask=dict(sizes=0))]),
             ("proof", "the proof is tested: off the choice", [play("choice", push, yes, 1)]),
             ("host set", "(V12) at the Commit of the host: a shift over the bound", [play("long shift", at_host, "alone")]),
             ("approval", "approval: a forgery", [play("forgery", forge, f, "approval", me) for f, me in (("proved", 3), ("proved", 1), ("sent", 3))]),
             ("mu", "the party forms mu: a forgery", [play("forgery", forge, f, "mu", me) for f, me in (("proved", 3), ("proved", 1), ("sent", 3))]),
             ("own digest", "(V13): a response on an input that was known ahead", [play("old", push, yes, 0, early=ahead, run=dict(fake={3: 2}), form=f) for f in ("proved", "sent")]),
             ("same set", "the host keeps S: a response on a share that was not tested", [play("other share", at_host, "set")]),
             ("host is me", "the host is named: a signature at an input that is not released", [play("unreleased", forge, "proved", "host", 1)]),
             ("own root", "its own name and root: the same", [play("unreleased", forge, "proved", "root", 1)]), ("sum root", "the root of the sum: the same", [play("unreleased", forge, "proved", "sum", 1)]),
             ("seeds at pick", "(V15) at Pick: the same", [play("unreleased", forge, "proved", "seeds", 1)]),
             ("lb", "the party forms lb: two responses show the share modulo L", [play("share", label)]),
             ("wanted", "wanted attempts differ modulo n_w: a difference of rules", [play("rules", at_host, "slots")]),
             ("firm", "a firm leaf only: a response on a soft one", [play("not firm", at_host, "soft")]),
             ("wanted again", "the wanted set at Respond: off the choice", [play("choice", push, hidden, 1, only=even, size=2, tries=20)]),
             ("seeds", "(V15) at Respond: off the choice", [play("choice", push, yes, 0, late=reseed, form=f) for f in ("proved", "two", "sent")]),
             ("sum path", "the path of a sum: the same", [play("choice", push, yes, 0, late=resum, form=f) for f in ("proved", "two", "sent")]),
             ("cell path", "the path of cells: the same", [play("choice", push, yes, 0, late=recell, form=f) for f in ("proved", "two")]),
             ("leaf range, address range", "k below b and the range of addresses, both: the same", past),
             ("repeats", "no input at two leaves: the same", [play("choice", push, says("no", more=equal), 2)]),
             ("kept value", "the pick has the value of Sign: a forgery", [play("forgery", forge, f, "value", 3) for f in ("proved", "two", "sent")]),
             ("no before", "no at each earlier leaf: off the choice", [play("choice", push, yes, 1, ask=dict(said=[(1, "yes")]))]),
             ("yes at stop", "yes at the last leaf: the same", [play("choice", push, says("no", "yes"), 0, ask=dict(said=[]))]),
             ("own picks", "values in the statement are the own picks: the same", [play("choice", push, says("mixed", "yes"), 1, last=elsewhere, tries=6)]),
             ("rule path", "the path of a rule leaf: the same", [play("choice", push, yes, 1, late=rerule)]),
             ("block path", "the path of the block: the same", [play("choice", push, yes, 1, late=reblock, only=lambda j: j < 2, tries=5)]),
             ("own flag", "the own flag: a response on a refused piece", [play("not firm", push, yes, 0, flag=False)]))
    idle = (("host in set", "the host in S", [play("choice", push, yes, 0, run=dict(S=(2, 3, 4), fake={4: 2}, at_commit=(1, 2, 3)))]), ("not host", "a remote state that refuses to be the host", [play("choice", push, yes, 0, over=dict(h=3))]),
            ("once pick", "single use at Pick alone", [play("two tests", at_host, "pick", f) for f in ("proved", "two")]), ("once respond", "single use at Respond alone", [play("key", twice, "respond")]),
            ("filter", "the filter at Sign", [play("long shift", unfit)]),
            ("leaf range", "k below b alone", past), ("address range", "the range of addresses alone", past),
            ("leaf address", "the address in a leaf", [play("choice", push, yes, 0, late=swap)]), ("leaf name", "the name in a leaf", [play("choice", push, yes, 0, over=dict(nm=bytes(32)), late=rename)]),
            ("view", "the view in a statement", [play("choice", push, yes, 0, ask=dict(view=b"other"))]))
    return table, idle


def runs(got): return [lambda n, a=a: honest(n, *a, got) for a in (("proved", 3, 5, 6), ("proved", 3, 3, 6), ("two", 3, 5, 6), ("sent", 3, 5, 6))]
