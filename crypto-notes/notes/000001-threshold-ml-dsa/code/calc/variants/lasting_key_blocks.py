"""Plays on Tables E and G of specs/group-key.md and on the rows for blocks and starts of Table A: the robust form over ideal dealings.

Run:  python3 lasting_key_blocks.py   (about eight minutes)

Each play must fail under all rules and work with the rule of its row dropped. Runs have 4 and 7 members, with f honest shares revealed.
"""
from _lasting_key_blocks import *


def both(play, *a, **k): return [lambda n, N=N: play(n, N, *a, **k) for N in (4, 7)]
def setup(x): return x["what"][0] in ("mask", "link", "publish", "w")


def torn(net, N, how):
    """A second batch is committed on one branch and aborted on another, by the cheaters and one honest party whose reply was shifted."""
    r = Run(net, N, extra=how in ("outsiders", "strangers")).ready()
    b = r.fixed(shift=lambda m: int(m is r.Y[0]))
    v, base, x = r.verdicts(b), r.tip, r.X[0]
    one = r.add(v["commit"], base, r.C + r.X, alone=how in ("bytes", "claim"))
    r.spin(r.C + r.X)
    t = r.twins()
    for c in t:
        (c.blocks.pop(one, None), c.hdr.pop(one, None)) if how in ("bytes", "claim") else None
    two = r.add(v["abort"], base, t + r.Y + (r.more[0] if how == "outsiders" else []), alone=how in ("bytes", "claim"), claim=one if how == "claim" else None)
    if how == "repeat":
        r.elog += [e for e in r.elog if e["d"] == two] * 2
    elif how == "strangers":
        r.elog += [dict(d=two, vk=o.vk, sig=o.sign("echo", r.name, base_height(r, two), two)) for o in r.more[0] if o.corrupt]
    elif how in ("rival", "restart", "fresh", "echo"):
        x.restart() if how == "restart" else None
        x.final.add(two)
        r.elog += (x.echo_again if how == "echo" else x.mark if how == "rival" or how == "restart" and x.mark_() else x.new_mark)(d=two) or []
    elif how in ("sync", "later"):
        r.jump(x, r.add(None, two, t + r.Y) if how == "sync" else r.fill(LEN, two, to=t + r.Y))
        r.rejoin(x, old=x.store["starts"][0])
    r.echo(r.nodes)
    r.spin(r.Y + [x])
    return r.falls()


def base_height(r, d): return r.high[d]


def lowered(net, N):
    """In epoch 2 a node marks the commit and fails a sync to the abort. It is offered a made-up block of epoch 1 as its new mark, fails a second sync from there, and is then offered the abort branch."""
    r = Run(net, N)
    genesis = r.name
    r.name = r.tip = r.fill(LEN - 1)
    r.add(None)
    [r.start(m) for m in r.ms]
    r.ready()
    b = r.fixed(shift=lambda m: int(m is r.Y[0]))
    v, base, x = r.verdicts(b), r.tip, r.X[0]
    r.add(v["commit"], base, r.C + r.X), r.spin(r.C + r.X)
    t = r.twins()
    two = r.add(None, r.add(v["abort"], base, t + r.Y), t + r.Y)
    x.final.add(two), x.sync(d=two, word="node")
    r.jump(x, x.take_block(b=block(genesis, 1, messages=[b"other"])))
    r.jump(x, two)
    r.echo(r.nodes), r.spin(r.Y + [x])
    return r.falls()


def both_ends(net, N, order):
    """One chain carries these ends of a second batch, and all act after each block."""
    r = Run(net, N).ready()
    b = r.fixed(shift=lambda m: int(m is r.Y[0]))
    r.spin()
    v = r.verdicts(b)
    for kind in order:
        r.add(v[kind])
        r.spin()
    return r.falls()


def forged(net, N, how):
    """The cheaters alone sign an abort of a live pool. Nodes mark its block, pass it in a sync, or get a false state."""
    r = Run(net, N).ready()
    bad = r.rec("abort", r.false("abort", r.b), batch=r.b)
    if how == "state":
        d = r.add(None, r.tip, r.C)
        st = copy.deepcopy(r.st())
        st["batches"][r.b]["end"] = "abort"
    else:
        d, st = r.add(bad, r.tip, r.ms), None
        r.spin()
        d = r.fill(LEN if how == "pass" else base_height(r, d) + 1, d, to=r.C)
    [r.jump(m, d, state=st) for m in r.good]
    r.echo(r.ms)
    [r.rejoin(m) for m in r.X[:1]]
    r.spin()
    return r.falls()


def second(r, before=lambda who: None, **hints):
    """One party of X restarts and rejoins. With Y and the cheaters' second play it runs the lanes, and hears no older showing."""
    x, old = r.X[0], len(r.log)
    r.rejoin(x)
    who = r.twins() + r.Y + [x]
    fresh = lambda m, y: setup(y) or any(y is z for z in r.log[old:])
    r.spin(who, fresh, lanes=[])
    before(who)
    r.spin(who, fresh, **hints)
    return r.falls()


def twice(net, N, how):
    """A nonce meets two messages on one chain: by a second block at one height, a quarter given twice, or a signature that moves a lane."""
    r = Run(net, N).ready()
    r.add(r.quarter(1, quarter=(r.b, 0)))
    r.spin(r.C + r.X)
    if how == "height":
        r.add(None, height=1)
    elif how == "quarter":
        r.add(r.quarter(0, quarter=(r.b, 0)))
    give = lambda who: [m.take_signature(name=r.name, h=h, w=w, z=z) for m in who for h, (w, z) in r.X[1].mem["sigs"].items()]
    return second(r, give if how == "signature" else lambda who: None, lanes=[0] if how == "quarter" else [1])


def beyond(net, N):
    """A lane runs on into the next epoch, which two branches give to two other committees."""
    r = Run(net, N, extra=2).ready()
    r.add(r.quarter(1))
    r.fill(LEN - 3)
    r.signed(r.X[0], range(0, LEN - 2, LANES))
    late = r.quarter(0)
    late["sigs"][:r.f] = [(c.vk, LEN - 2, c.sign_on(r.name, "quarter", 0, None, LEN - 2)[1]) for c in r.C]
    top = r.add(late)
    r.spin(lanes=[0])
    t = r.twins()
    for who, K in ((r.C + r.X, r.more[0]), (t + r.Y, r.more[1])):
        r.fill(LEN, r.add(None, top, who + K, names=r.names(committee(K))), to=who + K)
    cut = len(r.log)
    r.spin(r.C + r.X, lanes=[0])
    mid = len(r.log)
    r.spin(t + r.Y, lambda m, y: setup(y) or not any(y is z for z in r.log[cut:mid]), lanes=[0])
    return r.falls()


def late(net, N, how):
    """One honest party is late on a lane. It gets replayed, forged or fitted points, or a false rho."""
    r = Run(net, N).ready()
    r.add(r.quarter(0))
    z, rest = r.Y[0], r.C + r.X
    r.spin(rest)
    if how == "rho":
        r.spin([z], rho=b"other")
    elif how == "replay":
        for x in [x for x in r.log if x["what"] in (("w", r.b, 0), ("show", r.b, 0))]:
            z.hear(**(x | dict(what=(x["what"][0], r.b, 1))))
        r.spin([z], lambda m, x: x["what"] not in (("w", r.b, 1), ("show", r.b, 1)))
    elif how != "plain":
        r.spin([z], lambda m, x: x["what"][0] not in "bz")
        what = ("b", r.b, 0)
        for x in [x for x in r.log if x["what"] == what and x["vk"] != z.vk]:
            c = next(m for m in r.ms if m.vk == x["vk"])
            body = x["body"] + 1 - place(r.K, c.vk) * pow(place(r.K, z.vk), -1, PRIME)
            if c.corrupt or how == "forge":
                z.hear(**(x | dict(body=body, sig=c.sign("point", r.name, c.cover(what), body) if c.corrupt else b"")))
        z.act()
    return r.falls() or "rejected" in net.bad


def unfinal(net, N):
    """Nodes are handed a chain that consensus never made final."""
    net.final = set()
    r = Run(net, N, final=False).ready()
    r.add(r.quarter(0, r.X + r.C))
    r.spin()
    return "not final" in net.bad


def unfinal_child(net, N):
    """Nodes with a final mark are handed children that consensus never made final."""
    r = Run(net, N).ready()
    [r.signed(m, range(0, r.high[r.tip] + 1, LANES)) for m in r.ms]
    net.final, r.fin = set(r.X[0].final), False
    r.add(r.quarter(0, r.X + r.C)), r.add(None), r.add(None), r.spin()
    return "not final" in net.bad


def first(r):
    """A first output: shares of degree f at T members, with values under their digests that pass as posts."""
    n, who, posts = r.net, [m for m in r.ms if m in r.C + r.X], {}
    coef = [n.s1] + [n.stream(n.rng.bytes(32), 1) for _ in range(r.f)]
    for m in who:
        share, o = value(coef, place(r.K, m.vk)), m.fresh()
        vals = dict(dealers=[1], coms=[n.commit(share, o)], offsets=[share * 0])
        posts[m] = dict(share=share, opening=o, number=0, post=dict(vals=vals, com=vals["coms"][0], proof=n.prove(follows, (vals["coms"][0], vals), (share, o, [(share, o)]))))
    out = r.out | dict(first=True, parties=committee(who), digests=[H("values", posts[m]["post"]["vals"]) for m in who])
    for m in r.ms:
        m.store["outputs"][H("output", out)] = posts.get(m, {}) | dict(out=out) | (dict(post=sealed(m, out, posts[m]["post"])) if m in posts else {})
    return out


def outputs(net, N, how):
    """The key step on two outputs, on a list in another order, or on a first output."""
    back = lambda r: (r.K[2], r.K[0], r.K[1]) + r.K[3:]
    r = Run(net, N, first=back if how == "listed" else None, spare=[back] if how == "listed" else [])
    if how == "first":
        out = first(r)
        r.fill(LEN - 2)
        r.name = r.add(None, names=r.names(force=H("output", out)))
        r.add(None)
    other = lay(net, r.ms, net.s1, r.out["rho"], r.out["t"], {place(r.K, m.vk) for m in r.X[:r.f]})[0]
    r.masks(), r.pool()
    if how == "two":
        r.spin(r.X[:r.f], out=H("output", other))
    r.spin()
    return r.falls()


def strangers(net, N):
    """A name for the next epoch holds one honest member and strangers. They take the dealings of the live pool again and abort them."""
    r = Run(net, N).ready()
    x, ds, Z = r.X[0], r.st()["batches"][r.b]["ds"], machines(net, N - 1, set(range(1, N)), Node, "z")
    r.fill(LEN - 2)
    name = r.add(None, names=r.names((x.vk,) + committee(Z)), to=[x])
    signed = lambda *m: [(o.vk, o.sign(m[0], name, *m[1:])) for o in Z[:r.f + 1]]
    items = [dict(d=d, dealer=z.vk, kind="batch", drop=None, masks=z.vk, sigs=signed("take", d, z.vk, "batch", None)) for d, z in zip(ds, Z)]
    b = r.add(dict(kind="take", epoch=name, use="batch", items=items), name, [x])
    a = r.add(dict(kind="abort", epoch=name, batch=b, sigs=signed("abort", b)), b, [x])
    [x.hear_echo(d=a, vk=o.vk, sig=o.sign("echo", name, r.high[a], a)) for o in Z]
    x.act()
    return r.falls()


def stolen(net, N, how):
    """A cheater's dealing stands as the mask of one honest party."""
    r = Run(net, N)
    M, who = r.take("M", r.deals("M")), r.X[:1]
    items = [r.item(d) for d in r.deals("mask", [m for m in r.ms if m not in who])]
    for m in who:
        d = r.C[0].deal(r.name, "mask")
        if how == "field":
            items.append(r.item(d) | dict(masks=m.vk))
        elif how == "asked":
            items.append(r.item(d, dealer=m.vk) | dict(masks=m.vk))
        else:
            items.append(dict(d=d, dealer=m.vk, kind="mask", drop=None, masks=m.vk, sigs=r.false("take", d, m.vk, "mask", None)))
    r.take("mask", items), r.pool(), r.spin()
    return r.falls()


def known(net, N, use):
    """M or a batch takes several dealings of each cheater, or too few dealers."""
    r = Run(net, N)
    ds = (r.deals("M" if use == "M" else "batch", r.C * 3)[:2 * r.f + 1]) if use != "few" else r.deals("batch", r.C + r.X[:1])
    M = r.take("M", ds if use == "M" else r.deals("M"))
    r.take("mask", r.deals("mask", r.ms))
    b = r.fixed(ds if use != "M" else None) if use != "few" else r.take("batch", ds)
    if use == "few":
        return b in r.st()["batches"]
    r.add(r.verdicts(b)["commit"]), r.spin()
    return r.falls()


def reused(net, N, how):
    """The dealings of a live pool are taken again, in the same epoch or in the next, and this batch is aborted."""
    r = Run(net, N).ready()
    ds, old = r.st()["batches"][r.b]["ds"], r.name
    items = [r.item(d) for d in ds]
    if how == "next":
        r.name = r.fill(LEN - 1)
    b = r.add(dict(kind="take", epoch=old, use="batch", items=items))
    got = r.roots(b, 0, shift=lambda m: int(m is r.Y[0]))
    if got:
        best = max(got, key=lambda x: len(got[x]))
        r.add(r.rec("reply", got[best], batch=b, level=0, root=best))
        r.add(r.verdicts(b, r.Y[:1])["abort"])
    r.spin()
    return r.falls()


def header(net, N):
    """An honest party vouches in this epoch for a dealing of the last one, which a live pool holds."""
    r = Run(net, N).ready()
    ds = r.st()["batches"][r.b]["ds"]
    r.name = r.fill(LEN - 1)
    b = r.fixed(ds, lambda m: int(m is r.Y[0]))
    r.add(r.verdicts(b, r.Y[:1])["abort"]), r.spin()
    return r.falls()


def alone(net, N, kind):
    """The cheaters alone make a record. It gives True if honest work ends or is spent, or an honest party is named."""
    r = Run(net, N).ready()
    if kind == "identify":
        r.add(r.rec(kind, r.false(kind, r.X[0].vk), party=r.X[0].vk))
        return r.X[0].vk in r.st()["out"]
    if kind == "finding":
        r.add(r.rec("identify", r.false("identify", r.X[0].vk) + [r.X[1].accuse(name=r.name, party=r.X[0].vk)], party=r.X[0].vk))
        return r.X[0].vk in r.st()["out"]
    if kind in ("drop", "again"):
        rec = r.rec("drop", r.false("drop", None) + ([m.want_drop(name=r.name) for m in r.X] if kind == "again" else []), before=None)
        if kind == "again":
            r.add(rec), r.masks()
        r.add(rec)
        return r.st()["M"] is None
    if kind in ("quarter", "old quarter", "off lane"):
        r.signed(r.X[0], [0])
        rec = r.quarter(0)
        lie = [(c.vk, 1 if kind == "off lane" else 30, c.sign_on(r.name, "quarter", 0, None, 1 if kind == "off lane" else 30)[1]) for c in r.C]
        rec["sigs"] = lie if kind == "quarter" else lie + rec["sigs"][r.f:] if kind == "off lane" else rec["sigs"]
        r.add(rec)
        if kind == "old quarter":
            r.add(rec)
        given = r.st()["lanes"].get(0, [])
        return len(given) > 1 or any(h in (1, 30) for _, h in given)
    if kind == "reply":
        b = r.take("batch", r.deals("batch"))
        r.roots(b, 0, r.good)
        ((x, sigs),) = r.roots(b, 0, r.C, lambda m: 1).items()
        r.add(r.rec("reply", sigs, batch=b, level=0, root=x))
        r.add(r.verdicts(b)["abort"])
        return r.ended(b) == "abort"
    b = r.fixed(shift=lambda m: int(kind == "commit"))
    if kind == "commit":
        r.add(r.rec("commit", r.false("commit", b), batch=b))
        [(r.add(r.quarter(i % 2)), r.spin()) for i in range(5)]
        return "false test" in net.bad
    sigs = r.false("abort", b) if kind == "abort" else r.verdicts(b)["commit"]["sigs"]
    r.add(r.rec("abort", sigs, batch=b))
    return r.ended(b) == "abort"


def early(net, N):
    """A commit before the last level is fixed."""
    r = Run(net, N).ready()
    b = r.take("batch", r.deals("batch"))
    r.add(r.verdicts(b)["commit"])
    return r.ended(b) == "commit"


def held(net, N):
    """The leader asks for the commit before any root, holds it, records shifted roots at both levels, and then posts it."""
    r = Run(net, N)
    r.masks()
    b = r.take("batch", r.deals("batch"))
    rec = r.verdicts(b)["commit"]
    for level in range(LEVELS):
        got = r.roots(b, level, shift=lambda m: 1)
        x = max(got, key=lambda y: len(got[y]))
        r.add(r.rec("reply", got[x], batch=b, level=level, root=x))
    r.add(rec), r.back()
    r.add(r.quarter(0)), r.spin()
    return "false test" in net.bad


def spoiler(net, N):
    """One cheater deals falsely again after it was identified. It gives True if more than f batches end in this way."""
    r, ends = Run(net, N), 0
    for _ in range(r.f + 1):
        d = r.C[0].deal(r.name, "batch", bad=True)
        b = r.take("batch", [d] + r.deals("batch", r.C[1:] + r.X))
        if b in r.st()["batches"]:
            r.add(r.rec("identify", [m.accuse(name=r.name, party=r.C[0].vk, d=d) for m in r.X], party=r.C[0].vk))
            ends += r.ended(b) == "void"
    return ends > r.f


def kinds(net, N, **lie):
    """A leader fills the places of masks with dealings of another kind, which it may ask signers to rename, and the cheaters fall silent. It gives True if a pool is committed and no key step follows."""
    r = Run(net, N)
    M = r.take("M", r.deals("M"))
    r.add(dict(kind="take", epoch=r.name, use="mask", items=[r.item(d, **lie) for d in r.deals("batch", r.good)]), to=r.ms)
    r.back()
    if rest := [m for m in r.good if m.vk not in r.st()["masks"]]:
        r.take("mask", r.deals("mask", rest))
    r.pool(), r.spin(r.good)
    return bool(r.st()["pools"]) and r.X[0].shift(r.name, M) is None


def again(net, N, how):
    """A second M with no drop, a pool with no M before a drop, or a key step before any commit."""
    r = Run(net, N)
    if how == "M":
        r.take("M", r.deals("M")), r.pool()
        r.take("M", r.deals("M"), to=r.ms)
        r.tip = r.X[0].mark_()
        r.take("mask", r.deals("mask", r.ms)), r.add(r.quarter(0)), r.spin()
        return not r.X[0].mem["sigs"]
    if how == "pool":
        r.pool(), r.drop(), r.masks()
    else:
        r.masks(), r.spin()
        b = r.fixed(shift=lambda m: int(m is r.Y[0]))
        r.add(r.verdicts(b)["abort"])
    r.pool(), r.spin()
    r.add(r.quarter(0)), r.spin()
    return r.falls() or bool(net.bad)


def wrong(r, m, M=None, name=None):
    """The party holds a false value for the key less M(0)."""
    M = M or r.st(m)["M"]
    x = m.shift(name or r.name, M[0])
    return x is not None and not same(x, r.net.s1[0] - r.net.at0(M[1], r.f)[0])


def two_masks(net, N):
    """A cheater deals two masks that agree at one honest party. A late party gets points on the second under the name of the first."""
    r = Run(net, N)
    r.pool()
    M, c, x, z = r.take("M", r.deals("M")), r.C[0], r.X[0], r.X[1]
    one = c.deal(r.name, "mask")
    coef = [v.copy() for v in net.deals[one]["coef"]]
    coef[0], coef[1] = coef[0] + 1, coef[1] - pow(place(r.K, x.vk), -1, PRIME)
    first_ = r.take("mask", [one] + r.deals("mask", [m for m in r.ms if m is not c]))
    r.spin([m for m in r.ms if m is not z])
    two = c.deal(r.name, "mask", coef)
    r.add(dict(kind="take", epoch=r.name, use="mask", items=[r.item(two)]), first_, r.C + r.Y + [x])
    r.spin(r.C + r.Y + [x])
    for y in [y for y in r.log if y["what"] == ("mask", c.vk, two, M)]:
        z.hear(**(y | dict(what=("mask", c.vk, one, M))))
    r.spin([z], lambda m, y: y["what"][0] != "publish" or y["vk"] in committee(r.C + r.X))
    return wrong(r, z)


def after_drop(net, N, kind):
    """After a drop a late party gets the old points of masks or of a link under the new names."""
    r = Run(net, N).ready()
    r.add(r.rec("drop", [m.want_drop(name=r.name) for m in r.C + r.X], before=None))
    M = r.masks()[0]
    b, z = r.pool(), r.Y[0]
    for y in [y for y in r.log if y["what"][0] == kind and y["vk"] != z.vk]:
        z.hear(**(y | dict(what=("link", b, M) if kind == "link" else ("mask", y["what"][1], r.st()["masks"][y["what"][1]][0], M))))
    r.add(r.quarter(0)), r.spin()
    return "false test" in net.bad


def lies(net, N, how):
    """A cheater publishes a false value, with a false post, a false mask or no proof. Or readers take too few values, or an unsigned one."""
    r = Run(net, N)
    c = r.C[0]
    held = c.store["outputs"][H("output", r.out)]
    M = r.take("M", r.deals("M"))
    d = c.deal(r.name, "mask")
    own = c.mem["own"][r.name, ("own", d)]
    if how == "tie":
        own["m"] = own["m"] + 1
        net.deals[d]["com"] = net.commit(own["m"], own["o"])
    if how in ("digest", "post"):
        share, o = held["share"] + 1, c.fresh()
        vals = dict(dealers=[1], coms=[net.commit(share, o)], offsets=[share * 0]) if how == "digest" else held["post"]["vals"]
        held.update(share=share, opening=o, post=sealed(c, r.out, dict(vals=vals, com=net.commit(share, o), proof=net.prove(follows, (net.commit(share, o), vals), (share, o, [(share, o)])))))
    if how == "proof":
        held["share"] = held["share"] + 1
    r.take("mask", [d] + r.deals("mask", [m for m in r.ms if m is not c]))
    r.pool()
    r.log += sum((m.act() or [] for m in r.C), [])
    if how in ("digest", "post", "proof"):
        st = (held["share"] - own["m"], held["post"]["com"], net.deals[d]["com"], d)
        body = dict(val=st[0], post=held["post"], proof=net.prove(masked, st, (held["share"], held["opening"], own["m"], own["o"])), out=H("output", r.out))
        what = ("publish", c.vk, d, M)
        r.log.insert(0, dict(name=r.name, what=what, vk=c.vk, body=body, sig=c.sign("point", r.name, c.cover(what), body)))
    if how == "forged":      # the share of y is revealed, so a cheater makes another valid post for it
        y = r.Y[0]
        vals, o = r.posts[y.vk]["vals"], c.fresh()
        share, o1 = net.coms[vals["coms"][0]]
        post = dict(vals=vals, com=net.commit(share, o), proof=net.prove(follows, (net.commit(share, o), vals), (share, o, [(share, o1)])))
        what = ("publish", y.vk, r.st()["masks"][y.vk][0], M)
        body = dict(val=share, post=post, proof=b"", out=H("output", r.out))
        r.log.insert(0, dict(name=r.name, what=what, vk=c.vk, body=body, sig=c.sign("point", r.name, c.cover(what), body)))
        r.hush().spin()
        return any(wrong(r, m) or m.shift(r.name, M) is None for m in r.good) or r.falls()
    if how == "few":
        r.spin(r.ms, lambda m, y: y["what"][0] != "publish" or y["vk"] in committee(r.C))
        return any(wrong(r, m) for m in r.good)
    if how == "relay":
        r.log += sum((m.act() or [] for m in r.good), [])
        r.log = [y | dict(vk=c.vk, sig=c.sign("point", r.name, c.cover(y["what"]), y["body"])) if y["what"][0] == "publish" else y for y in r.log]
    r.spin()
    return any(wrong(r, m) for m in r.good) or r.falls()


def republished(net, N):
    """After a drop the old published values come again, as they were, and under the new names with a cheater's key."""
    r = Run(net, N).ready()
    c, old = r.C[0], [y for y in r.log if y["what"][0] == "publish"]
    r.drop()
    M = r.masks()[0]
    r.pool()
    for y in old:
        what = ("publish", y["what"][1], r.st()["masks"][y["what"][1]][0], M)
        for m in r.good:
            m.hear(**y), m.hear(**(y | dict(what=what, vk=c.vk, sig=c.sign("point", r.name, c.cover(what), y["body"]))))
    r.add(r.quarter(0)), r.spin()
    return any(wrong(r, m) or m.shift(r.name, M) is None for m in r.good) or r.falls() or bool(net.bad)


def unread(net, N):
    """The dealings of a live pool begin another batch on a branch that has too few echoes."""
    r = Run(net, N)
    r.masks()
    ds, base, t = r.deals("batch"), r.tip, r.twins()
    b = r.fixed(ds, parent=base, to=r.C + r.X)
    r.add(r.verdicts(b, r.X)["commit"], r.last, r.C + r.X)
    r.spin(r.C + r.X)
    other = r.add(None, base, t + r.Y)
    r.roots(r.take("batch", ds, parent=other, to=t + r.Y), 0, r.Y)
    return r.falls()


def framed(net, N, how):
    """An honest collector signs two results on one batch: in one process, around a restart or a bar, or on a block above its mark."""
    r = Run(net, N)
    x = r.X[0]
    b = r.take("batch", r.deals("batch"), **(dict(to=[m for m in r.ms if m is not x], hear=r.ms) if how == "above" else {}))
    got = [x.collect(name=r.name, batch=b, pick=1)]
    if how == "bar":      # it marks a rival, fails a sync, and starts a new mark in the next epoch
        r.add(None, b, r.twins() + [x], height=base_height(r, b) + 1, names=r.names())
        r.tip = r.add(None, b, [m for m in r.ms if m is not x])
        d = r.fill(LEN, r.tip, to=r.twins())
        r.jump(x, d)
    elif how != "same":
        r.rejoin(x) if how == "rejoin" else x.restart()
    got = [g for g in got + [x.collect(name=r.name, batch=b, pick=2)] if g]
    r.add(r.rec("identify", r.false("identify", x.vk) + [r.X[1].accuse(name=r.name, party=x.vk, batch=b, results=got)], party=x.vk), r.X[1].mark_(), r.ms)
    return x.vk in r.st(r.X[1])["out"]


def levels(net, N, how):
    """A false root follows the true one at the last level, or one party goes on with its own shifted reply."""
    r = Run(net, N)
    r.masks()
    if how == "own":
        b = r.fixed(shift=lambda m: int(m is r.Y[0]))
        r.add(r.verdicts(b)["commit"])
    else:
        b = r.take("batch", r.deals("batch"))
        for level in range(LEVELS):
            ((x, sigs),) = r.roots(b, level, r.C + r.X).items()
            r.add(r.rec("reply", sigs, batch=b, level=level, root=x))
        held = r.verdicts(b, r.X)["commit"]
        r.rejoin(r.X[0])
        for x, sigs in r.roots(b, 0, r.C + r.Y + r.X[:1], lambda m: 1).items():
            r.add(r.rec("reply", sigs, batch=b, level=0, root=x), to=r.ms)
        r.tip = r.X[1].mark_()
        r.add(held)
    r.add(r.quarter(0)), r.spin()
    return "false test" in net.bad


def files(net, N, how):
    """Restarts, files and parts of file keys. In two plays the files of one honest party are read, and in two they are renamed: two files of a receiver, or one onto an own dealing."""
    r = Run(net, N).ready()
    x, c = r.Y[0] if how == "rename" else r.X[0], r.C[0]
    old = x.store["starts"][-1]
    r.add(r.quarter(0)), r.spin()
    if how in ("read", "ask"):
        net.show(list(x.store["files"].values()))
        net.show([m.give_part(**c.ask(r.name, H("start", old))) for m in r.good] if how == "ask" else [])
    elif how in ("rename", "rename own"):
        a, b = [(r.name, ("pts", d)) for d in r.st()["batches"][r.b]["ds"] if net.sks[net.deals[d]["dealer"]] not in net.known][:2]
        x.store["files"][a], x.store["files"][b] = x.store["files"][b], x.store["files"][a if how == "rename" else b]
    elif how == "overwrite":
        [m.keep_part(r=old, part=Lin(1), sender=c.vk) for m in r.good if m is not x]
    elif how in ("erase", "late", "reply", "parts"):
        if how == "parts":      # a restart, whose parts come after the erasure, beside old files
            kept = copy.deepcopy(x.store["files"])
            x.restart(), r.start(x)
            got = [(o.vk, o.give_part(**q)) for q in [x.ask(r.name, H("start", old))] for o in r.ms if o is not x]
        r.fill(LEN - 1 + KEEP)
        if how == "parts":
            x.store["files"] = kept
            x.rejoin(r=old, parts=got)
        elif how != "erase":      # a restart after the erasure
            x.restart()
            x.act() if how == "late" else x.own_reply(name=r.name, batch=r.b, level=0, shift=0)
        net.show([x.mem, x.store["files"], x.store["parts"]])
        return r.falls()
    elif how == "junk":
        [m.take_signature(name=r.name, h=h, w=Lin(1), z=Lin(1)) for m in r.X for h in (1, 3, 5)]
        r.add(r.quarter(1))
        return r.st()["lanes"][1][0][1] > 1
    elif how == "flood":
        [r.start(c) for _ in range(2 * FEW)]
        return sum(k[0] == r.name and v[0] == c.vk for k, v in x.store["parts"].items()) > FEW
    elif how == "forget":
        x.restart()
    elif how == "start":
        r.add(dict(kind="start", epoch=r.name, nonce=b"", hashes=[], sig=(x.vk, b"")), to=r.ms), r.back()
    if how in ("lie", "overwrite", "quiet"):
        return not r.rejoin(x, lie=how == "lie", quiet=how == "quiet")
    if how in ("planted", "short"):
        x.restart(), r.start(x)
        rec, parts = c.start(name=r.name)
        x.rejoin(r=rec, parts=list(parts.items())) if how == "planted" else x.rejoin(r=old, parts=[(m.vk, m.store["parts"][r.name, H("start", old)][1]) for m in r.C + [x]])
    elif how in ("rename", "rename own", "again"):
        r.rejoin(x)
    r.add(r.quarter(1)), r.spin()
    return r.falls() or bool(net.bad)


def older(net, N, goal="key"):
    """A dealing of an honest party is taken and opened, and its next one takes the free slot. The older write comes back, and the party rejoins."""
    r = Run(net, N)
    x, own = r.X[0], lambda ds: (r.name, ("pts", ds[r.f]))
    r.masks()
    one = r.deals("batch")
    b = r.fixed(one, shift=lambda m: int(m is r.Y[0]))
    r.add(r.verdicts(b)["abort"]), r.spin()
    two = r.deals("batch")
    x.store["files"][own(two)] = x.store["files"][own(one)]
    r.rejoin(x)
    b = r.fixed(two)
    r.add(r.verdicts(b)["commit"]), r.spin()
    r.add(r.quarter(0)), r.spin()
    return r.ended(b) == "commit" and (r.falls() if goal == "key" else all(0 in m.mem["sigs"] for m in r.good[1:]) and not net.bad and not r.falls())


def ahead(net, N):
    """One committee serves two epochs. One honest party hears the echoes of the first only when its mark is in the second, where its new share is revealed."""
    r = Run(net, N)
    x = r.X[0]
    rest = [m for m in r.ms if m is not x]
    r.masks(hear=rest), r.pool(hear=rest), r.spin(rest)
    other = lay(net, r.ms, net.s1, r.out["rho"], r.out["t"], {place(r.K, x.vk)}, 2)[0]
    r.fill(LEN - 2, hear=rest)
    r.add(None, names=r.names(force=H("output", other)), hear=rest)
    r.add(None), r.spin()
    return r.falls()


def forgot(net, N):
    """The node of one honest party runs ahead to the height of erasure, and the party is asked for a second result on a batch of the erased epoch."""
    r = Run(net, N)
    x, b = r.X[0], r.take("batch", r.deals("batch"))
    got = [x.collect(name=r.name, batch=b, pick=1)]
    r.fill(LEN - 1 + KEEP, to=[x])
    got = [g for g in got + [x.collect(name=r.name, batch=b, pick=2)] if g]
    rest = [m for m in r.ms if m is not x]
    r.add(r.rec("identify", r.false("identify", x.vk) + [r.X[1].accuse(name=r.name, party=x.vk, batch=b, results=got)], party=x.vk), b, rest)
    return x.vk in r.st(r.X[1])["out"]


def redealt(net, N, bar=False):
    """The same node is dealt points of the erased epoch, which the others still run on their branch. It is read once, after they have signed.
    With bar it first fails a sync to a rival block of the next epoch, so that it holds a bar and no mark."""
    r = Run(net, N)
    x, rest = r.X[0], [m for m in r.ms if m is not r.X[0]]
    fork = r.fill(LEN - 2, to=[x])
    r.fill(LEN - 1 + KEEP, fork, to=[x])
    if bar:
        r.jump(x, r.fill(LEN + KEEP + 2, r.add(None, fork, [], names=r.names(force=H("output", "rival"))), to=[]))
        assert x.mark_() is None and x.store["bar"] == 2
    r.ms = r.nodes = rest
    r.good = [m for m in r.good if m is not x]
    r.X, r.Y = r.good[:r.f + 1], r.good[r.f + 1:]
    r.take("M", r.deals("M")), r.take("mask", r.deals("mask", rest)), r.pool(), r.spin()
    r.add(r.quarter(0)), r.fill(12), r.spin()
    net.show([x.mem, x.store["files"], x.store["parts"]])
    return r.falls()


def overdue(net, N, kind):
    """The same node is asked there for a record of the erased epoch, which the others take on their branch: a second height for one quarter, or a drop."""
    r = Run(net, N).ready()
    x, rest = r.X[0], [m for m in r.ms if m is not r.X[0]]
    x.want_quarter(name=r.name, lane=0), r.signed(x, [0])
    r.fill(LEN - 1 + KEEP, to=[x])
    who = r.C + [x] + r.Y
    if kind == "quarter":
        rec = r.quarter(0, who)
        rec["sigs"][:r.f] = [(c.vk, 30, c.sign_on(r.name, "quarter", 0, None, 30)[1]) for c in r.C]
    else:
        rec = r.rec("drop", [m.want_drop(name=r.name) for m in who], before=None)
    r.ms = r.nodes = rest
    r.good = [m for m in r.good if m is not x]
    r.X, r.Y = r.good[:r.f + 1], r.good[r.f + 1:]
    r.add(rec), r.back()
    if r.st()["M"] is None:
        r.take("M", r.deals("M")), r.take("mask", r.deals("mask", rest)), r.pool(), r.spin()
    r.add(r.quarter(1)), r.fill(12), r.spin()
    skipped = any(h > LANES for _, h in r.st()["lanes"].get(0, []))
    return skipped or not all(1 in m.mem["sigs"] for m in r.good) or bool(net.bad) or r.falls()


def barred(net, N):
    """A node fails a sync, starts a new mark on the other branch, gets its old files back and is handed the parts of its first start."""
    r = Run(net, N).ready()
    base, x = r.add(r.quarter(0)), r.X[0]
    r.spin(r.C + r.X)
    r.add(None, base, r.C + r.X)
    t, kept = r.twins(), copy.deepcopy(x.store["files"])
    d = r.fill(LEN, r.add(r.quarter(1), base, t + r.Y), to=t + r.Y)
    r.jump(x, d)
    x.store["files"] = kept | x.store["files"]
    r.echo(r.nodes)
    first = x.store["starts"][0]
    x.restart()
    x.rejoin(r=first, parts=[(o.vk, o.store["parts"][r.name, H("start", first)][1]) for o in r.ms])
    old = len(r.log)
    r.spin(t + r.Y + [x], lambda m, y: setup(y) or any(y is z for z in r.log[old:]))
    return r.falls() or bool(net.bad)


def astray(net, N):
    """A node starts under one name of epoch 2, fails a sync to a rival name, marks in epoch 3, gets its old files back and is handed the parts of this start."""
    r = Run(net, N)
    fork = r.fill(LEN - 2)
    r.name = r.add(None)
    r.add(None)
    [r.start(m) for m in r.ms]
    r.ready()
    x = r.X[0]
    r.add(r.quarter(0)), r.spin()
    old, kept = x.store["starts"][-1], copy.deepcopy(x.store["files"])
    r.jump(x, r.fill(2 * LEN, r.add(None, fork, [], names=r.names(force=H("output", "rival"))), to=[]))
    x.store["files"] = kept
    x.restart()
    x.rejoin(r=old, parts=[(o.vk, o.store["parts"][r.name, H("start", old)][1]) for o in r.ms])
    x.act()
    return bool(x.mem["pts"]) or r.falls() or bool(net.bad)


def stray(net, N):
    """Nodes sync along their path and go on."""
    r = Run(net, N, extra=1).ready()
    d = r.fill(12, to=r.C)
    [r.jump(m, d) for m in r.good]
    r.echo(r.nodes), [r.rejoin(m) for m in r.good if not m.mem["pts"]]
    r.tip = d
    r.add(r.quarter(0)), r.spin()
    return r.falls() or bool(net.bad)


def stranger(net, N):
    """An honest node outside the committee vouches, beside the cheaters, for a cheater's mask. It gives True if the mask is taken."""
    r = Run(net, N, extra=1)
    r.take("M", r.deals("M"))
    d = r.C[0].deal(r.name, "mask")
    r.take("mask", [r.item(d, r.C + r.more[0][-1:])])
    return d in r.st()["taken"]


def off_path(net, N):
    """An honest member that has marked a rival last block vouches, beside the cheaters, for a cheater's mask in the epoch of the others."""
    r = Run(net, N)
    x = r.X[0]
    rest, base = [m for m in r.nodes if m is not x], r.fill(LEN - 2)
    r.add(None, base, [x], names=r.names(force=b"other"))
    r.name = r.add(None, base, rest)
    r.tip = r.add(None, r.name, rest)
    r.ms = r.nodes = rest
    r.good = [m for m in r.good if m is not x]
    r.X, r.Y = r.good[:r.f + 1], r.good[r.f + 1:]
    [r.start(m) for m in r.ms]
    r.take("M", r.deals("M"))
    r.take("mask", [r.item(r.C[0].deal(r.name, "mask"), r.C + [x])]), r.back()
    r.take("mask", r.deals("mask", [m for m in r.ms if m.vk not in r.st()["masks"]])), r.pool(), r.spin()
    r.add(r.quarter(0)), r.spin()
    return r.falls() or bool(net.bad)


def stale(net, N, how):
    """Dealings are made ahead, one honest party restarts with no files, and the cheaters fall silent. After a drop a leader offers an old dealing first. It gives True if no key step follows."""
    r = Run(net, N).ready()
    x = r.X[0]
    old = r.C[0].deal(r.name, "M") if how == "M" else x.deal(r.name, "mask")
    x.restart(), r.start(x), r.hush()
    drop = r.drop()
    item = r.item(old, **(dict(drop=drop) if how == "renamed" else {}))
    if how == "M":
        r.take("M", [item] + r.deals("M", r.good[1:])), r.back()
    M = (r.st()["M"] or [r.take("M", r.deals("M"))])[0]
    if how != "M":
        r.take("mask", [item]), r.back()
    r.take("mask", r.deals("mask", [m for m in r.good if m.vk not in r.st()["masks"]])), r.pool(), r.spin()
    return r.X[1].shift(r.name, M) is None


def unread_next(r, last=None):
    """Beside silent cheaters the next block, or the last one of the epoch that ended, is not read."""
    d = r.add(None)
    return not r.X[-1].is_read(last or d)


def stopped(net, N, how):
    """One honest node is offered an older block as a sync, passes a last block in a sync or a restart, comes back after a bar, or starts on a pruned chain."""
    r = Run(net, N).ready()
    x, rest = r.X[0], [m for m in r.ms if m is not r.X[0]]
    if how == "older":
        r.jump(x, r.M)
        return unread_next(r.hush())
    if how == "bar":
        r.add(None, r.tip, r.twins() + [x], names=r.names())
        r.tip = r.fill(LEN, r.add(None, r.tip, rest), to=rest)
        r.jump(x, r.tip)
        return unread_next(r.hush())
    r.hush().fill(LEN - 3)
    rest = r.good[1:]
    last = r.fill(LEN - 1, r.tip, to=rest, hear=r.good)
    if how == "lost":      # the echo of the last block is lost in a restart, and it is asked for again
        cut = len(r.elog)
        r.jump(x, last), r.elog.__delitem__(slice(cut, None))
        r.rejoin(x)
        r.tip = r.add(None, last, r.good)
        r.elog += x.echo_again(d=last) or []
    else:
        r.tip = r.add(None, last, rest, r.good)
        r.jump(x, r.tip)
    return unread_next(r, last)


def pruned(net, N, again=False):
    """A member with no mark starts in the second epoch, where nodes serve no block below its name. It gives True if the epoch signs nothing."""
    r = Run(net, N)
    x = r.X[0]
    x.store = dict(outputs=x.store["outputs"], files={}, parts={}, starts=[])      # it holds its share and nothing else
    x.wipe()
    r.nodes = rest = [m for m in r.ms if m is not x]
    r.name = r.tip = r.fill(LEN - 1)
    x.take_block(b=rest[0].blocks[r.name])
    if unread_next(r.hush()):
        return True
    if again:      # it restarts with its mark, and takes its blocks again
        held = [x.blocks[d] for d in reversed(x.path(x.mark_()))]
        x.wipe(), [x.take_block(b=b) for b in held], r.echo([x])
    [r.start(m) for m in r.ms]
    r.ready(), r.add(r.quarter(0)), r.spin()
    return not all(LEN in m.mem["sigs"] for m in r.good) or bool(net.bad) or r.falls()


def back(net, N, how):
    """A member stops in epoch 1 with its mark and comes back for epoch 3, where nodes serve headers but no body below the name. The cheaters are silent.
    It gives True if the next block, or the last one of epoch 1, is not read."""
    r = Run(net, N).hush()
    x = r.X[0]
    r.tip = r.fill(LEN - 3)
    r.nodes = rest = r.good[1:]
    last = r.fill(LEN - 1)
    r.name = r.tip = r.fill(2 * LEN - 1)
    x.restart()
    [x.take_header(**net.header(rest[0].blocks[d])) for d in rest[0].path(r.name)]
    x.take_block(b=rest[0].blocks[r.name])
    r.nodes = r.good
    r.tip = r.add(None, r.tip, rest, r.good)
    if r.tip in x.blocks:
        r.jump(x, r.tip)
    r.echo(r.good)
    return unread_next(r, last if how == "last" else None)


def feed(r, x, src, top):
    """x takes the blocks up to top, parents first, and hears all echoes."""
    [x.take_block(b=src.blocks[d]) for d in reversed(Machine.path(src, top)) if d not in x.blocks]
    r.echo([x])


def graft(r, x, src, parent, e):
    """x holds no mark. It takes a made-up name of epoch e whose parent lies higher, marks its child, takes the chain below, and marks one more child."""
    d = x.take_block(b=block(parent, (e - 1) * LEN - 1, r.names()))
    for k in range(2):
        d = x.take_block(b=block(d, (e - 1) * LEN + k))
        x.final.add(d)
        if (x.mark if x.mark_() else x.new_mark)(d=d) is None:
            return False
        if k == 0:
            feed(r, x, src, parent)
    return True


def apart(r, bar=True):
    """One honest member fails a sync in epoch 1, or has not started yet, and the others go on without it."""
    x = r.X[0]
    rest = [m for m in r.ms if m is not x]
    if bar:
        r.add(None, r.tip, [x], names=r.names())
        r.tip = r.add(None, r.add(None, r.tip, rest), rest)
        r.jump(x, r.tip)
    else:
        x.store = dict(outputs=x.store["outputs"], files={}, parts={}, starts=[])
        x.wipe()
    r.good = [m for m in r.good if m is not x]
    r.ms = r.nodes = rest
    r.X, r.Y = r.good[:r.f + 1], r.good[r.f + 1:]
    return x


def graft_key(net, N):
    """A batch is committed on one branch and aborted on another. One honest node echoes both under one name, by a graft."""
    r = Run(net, N)
    x, e = apart(r), 4
    r.name = r.tip = r.fill((e - 1) * LEN - 1)
    r.add(None)
    [r.start(m) for m in r.ms]
    r.ready()
    G1, G2, c = r.good[:r.f], r.good[r.f:], r.C[0]
    if r.f == 1:
        feed(r, x, c, r.tip)
    b = r.fixed(shift=lambda m: int(m is G2[0] and r.f > 1))
    base, v = r.tip, r.verdicts(b)
    if r.f == 1 and graft(r, x, c, base, 2) and x.own_reply(name=r.name, batch=b, level=0, shift=1) and (g := x.verdict(name=r.name, batch=b)):      # at N = 4 the node also signs the abort, on a first graft
        v[g[0]]["sigs"].append(g[1])
        x.final.add(base), x.sync(d=base, word="node")
    t = r.twins()
    top = r.fill(e * LEN, r.add(v["commit"], base, r.C + G1), to=r.C)
    if graft(r, x, c, top, 3):
        r.elog += x.echo_again(d=c.name_of(top)) or []
    r.echo(r.C + G1), r.spin(r.C + G1)
    two = r.add(v["abort"], base, t + G2)
    feed(r, x, t[0], two)
    r.jump(x, two)
    r.echo(t + G2), r.spin(t + G2)
    return r.falls()


def graft_blame(net, N, bar):
    """One graft and one restart: the node signs two results on one batch, and is named."""
    r = Run(net, N)
    x = apart(r, bar)
    r.name = r.tip = r.fill(2 * LEN - 1)
    r.add(None)
    b = r.take("batch", r.deals("batch"))
    if not graft(r, x, r.C[0], r.tip, 2):
        return False
    got = [x.collect(name=r.name, batch=b, pick=1)]
    x.restart()
    got = [g for g in got + [x.collect(name=r.name, batch=b, pick=2)] if g]
    r.add(r.rec("identify", r.false("identify", x.vk) + [r.X[0].accuse(name=r.name, party=x.vk, batch=b, results=got)], party=x.vk))
    return x.vk in r.st(r.X[0])["out"]


def renamed(net, N):
    """The first block of epoch 2 takes the name of epoch 1 as its parent. The same dealings serve a pool on one branch, and an abort opens them on the other."""
    r = Run(net, N)
    t, x = r.twins(), r.X[0]
    A, B = r.C + r.X, t + r.Y + [x]
    items = [r.item(d) for d in r.deals("batch")]
    b = r.fixed(items, parent=r.masks(parent=r.name, to=A)[1], to=A)
    r.add(r.verdicts(b, r.X)["commit"], r.last, A)
    r.spin(A)
    first, files = r.add(None, r.name, t + r.Y, height=LEN), dict(x.store["files"])
    r.jump(x, first)
    x.store["files"] = files      # old files may come back
    r.echo(B)
    if r.rejoin(x, old=x.store["starts"][0]) is None:
        return r.falls()
    r.C, real = t, r.C
    b = r.take("batch", items, parent=first, to=B)
    got = r.roots(b, 0, B)
    root_ = max(got, key=lambda y: len(got[y]), default=None)
    top = r.add(r.rec("reply", got.get(root_, []), batch=b, level=0, root=root_), b, B)
    got = r.roots(b, 1, B, shift=lambda m: 1)
    root_ = max(got, key=lambda y: len(got[y]), default=None)
    top = r.add(r.rec("reply", got.get(root_, []), batch=b, level=1, root=root_), top, B)
    r.add(r.verdicts(b, r.Y)["abort"], top, B)
    r.spin(B)
    r.C = real
    return r.falls()


def two_quarters(net, N):
    """After a drop an old and a new quarter stand on one lane."""
    r = Run(net, N).ready()
    r.add(r.quarter(0))
    r.drop(), r.masks()
    new = r.pool()
    r.spin(lanes=[])
    r.add(r.quarter(0))
    return r, r.b, new


def side(net, N):
    """One side runs the old quarter first. One party rejoins, and the other side hears nothing of the old quarter."""
    r, old, new = two_quarters(net, N)
    t = r.twins()
    r.spin(r.C + r.X, lanes=[0], hold=new), r.spin(r.C + r.X, lanes=[0])
    x, cut = r.X[0], len(r.log)
    r.rejoin(x)
    on_old = lambda y: y["what"][0] in ("w", "show", "v", "b", "z") and y["what"][1] == old
    r.spin(t + r.Y + [x], lambda m, y: not on_old(y) and (setup(y) or any(y is z for z in r.log[cut:])), lanes=[0])
    return r.falls()


def both_live(net, N):
    """An honest run: both quarters run out. A party that rejoins in between serves the new one."""
    r, old, new = two_quarters(net, N)
    r.spin(r.C + r.X, lanes=[0], hold=new), r.rejoin(r.X[0]), r.spin()
    return all((new, 0) in m.mem["spent"] and 0 in m.mem["sigs"] for m in r.good) and all((old, 0) in m.mem["spent"] for m in r.good[1:]) and not net.bad and not r.falls()


def synced(net, N):
    """Beside silent cheaters a peer offers one honest node the block that begins a batch as a sync, three times, with a drop after each. It gives True if no batch fixes a level."""
    r = Run(net, N).ready().hush()
    x, lost = r.good[0], 0
    for _ in range(3):
        b = r.tip = r.take("batch", r.deals("batch"), to=r.good[1:], hear=r.good)
        r.jump(x, b, word="peer")
        if x.mark_() != b:
            r.elog += x.mark(d=b) or []
        else:
            r.rejoin(x)
        r.echo(r.good)
        lost += max(map(len, r.roots(b, 0).values()), default=0) <= 2 * r.f
        r.drop()
    return lost == 3


def burn(net, N):
    """Records follow one another at once and give one lane all quarters."""
    r = Run(net, N).ready()
    for _ in range(4):
        r.add(r.quarter(0)), r.back()
    return not r.st()["waiting"]


def stall(net, N):
    """Both lanes hold a quarter, one honest party restarts with no files beside silent cheaters, and a drop follows. It gives True if a lane signs no more."""
    r = Run(net, N).ready().hush()
    for lane in (0, 1):
        r.add(r.quarter(lane)), r.spin()
    r.X[0].restart(), r.start(r.X[0])
    r.drop(), r.masks(), r.pool(), r.spin()
    for lane in (0, 1, 0, 1):
        r.add(r.quarter(lane)), r.back(), r.spin()
    return {h % LANES for h in r.X[0].mem["sigs"]} != {0, 1} or bool(net.bad) or r.falls()


def calm(net, N, how):
    """Honest runs: two epochs, beside cheaters that send nothing at all or lie, with an abort, a drop, a restart that rejoins and a sync."""
    r = Run(net, N)
    if how == "silent":
        r.elog = [e for e in r.elog if e["vk"] not in committee(r.C)]
        for m in r.good:
            m.echoes, m.memo, m.eat = {}, {}, 0
        r.hush().echo(r.good)
    r.ready()
    who = r.ms
    if how == "faults":
        b = r.fixed(shift=lambda m: int(m is r.Y[0]))
        r.add(r.verdicts(b)["abort"]), r.spin()
        ds = r.deals("batch")
        r.rejoin(r.X[0])
        b = r.fixed(ds)      # dealings from before the restart serve from files
        r.add(r.verdicts(b)["commit"]), r.spin()
        if r.ended(b) != "commit":
            return False
        r.drop(), r.masks(), r.pool()
    for lane in (0, 1, 0, 1):
        r.add(r.quarter(lane, r.good)), r.spin(who)
    signed = set.intersection(*(set(m.mem["sigs"]) for m in r.good))
    x = r.Y[0]
    r.name = r.fill(LEN - 1, to=[m for m in r.ms if m is not x])
    r.tip = r.add(None, r.name, [m for m in r.ms if m is not x])
    r.jump(x, r.tip)
    r.echo(r.ms), [r.start(m) for m in r.ms]
    r.ready(), r.add(r.quarter(0, r.good)), r.spin(who)
    return {0, 1} <= signed and all(LEN in m.mem["sigs"] for m in r.good) and not net.bad and not r.falls()


def hidden(net):
    """After a run with no twins: no bad event, and the key stays hidden from all corrupt nodes."""
    [c.expose() for c in net.nodes if c.corrupt]
    return not net.bad and not net.falls()


TABLE = [
    ("height", "a path runs while the height falls by one: the key", both(twice, "height") + both(graft_key)),
    ("height", "the same: an honest party is named", both(graft_blame, True) + both(graft_blame, False)),
    ("height, name height", "the same, and a name has the number that its own height gives: the key, by a move that needs both", both(renamed)), ("digest formed", "the party forms the digest of a block: the key", both(torn, "claim")),
    ("whole block", "the digest covers the record: the key", both(torn, "bytes")), ("final", "a marked block is final at the node: a signature on a block that is not final", both(unfinal) + both(unfinal_child)),
    ("listed", "the committee is listed: the key", both(strangers)), ("holders", "the parties of the output are the members: the key", both(outputs, "listed")),
    ("in force", "the output in force: the key", both(outputs, "two")), ("epoch of the output", "the name of the record's epoch gives it: the key", both(ahead)), ("own matrix", "rho from the stored output: the key", both(late, "rho")),
    ("child", "the child of the mark: the key", both(torn, "rival")), ("stored mark", "the mark is stored: the key", both(torn, "restart")),
    ("no mark", "a new mark only with none in store: the key", both(torn, "fresh")), ("new mark", "a new mark above the bar: the key", both(lowered)),
    ("echo path", "an echo on request lies on the path to the mark: the key", both(torn, "echo")),
    ("sync above", "a sync lies above the mark: no later block is read", both(stopped, "older")), ("bar removes the mark", "a bar removes the mark: the same", both(stopped, "bar")),
    ("echo passed", "the echo of a passed last block: it is never read", both(stopped, "passed") + both(stopped, "lost")),
    ("lowest on digest", "the name of an epoch is taken on its digest: no block is read on a pruned chain", both(pruned) + both(back, "next")),
    ("headers", "a sync walks on headers: the last block of an old epoch is never read", both(back, "last")),
    ("own word", "a sync comes on the word of the own node: no batch fixes a level", both(synced)),
    ("quarter height", "each quarter keeps its own height: the key, beside one rejoin", both(side)),
    ("dealing drop", "a dealing names the last drop: no key step after a restart and a drop", both(stale, "mask") + both(stale, "M")), ("reads drop", "the drop from the header: the same", both(stale, "renamed")),
    ("spent", "a height only once the last quarter is spent: one lane takes all quarters", both(burn)), ("drop frees lanes", "or a drop came after it: no lane signs again after one restart", both(stall)),
    ("few parts", "a few parts for a party and epoch: the store grows", both(files, "flood")),
    ("echoes", "T echoes: the key", both(torn, "plain") + both(unread)), ("distinct", "distinct members: the key", both(torn, "repeat")),
    ("echo of members", "echoes of members: the key", both(torn, "strangers")), ("echo epoch", "descendants in this epoch: the key", both(torn, "later")),
    ("bar echoes", "no echo up to the bar: the key", both(torn, "later")), ("descends", "a sync leads to the mark: the key", both(torn, "sync")),
    ("own path", "a read block lies on the path to the mark: an honest party is named", both(framed, "above")),
    ("reader checks", "each reader checks records: the key", both(forged, "pass")), ("own state", "no state from a sync: the key", both(forged, "state")),
    ("record epoch", "a record names the epoch of its block: the key", both(reused, "next")), ("header epoch", "a dealing names this epoch: the key", both(header)),
    ("contexts", "a context for each kind: a sound batch is aborted", both(alone, "context")),
    ("count take", "f + 1 signers for a dealing: the key", both(stolen, "alone")), ("reads dealer", "the dealer from the header: the key", both(stolen, "asked")),
    ("mask dealer", "the dealer of a mask is the party that it masks: the key", both(stolen, "field")), ("taken once", "a dealing is taken once: the key", both(reused, "same")),
    ("not identified", "no dealing of an identified party: more than f batches end", both(spoiler)), ("kind", "the kind of a dealing: no key step", both(kinds)),
    ("reads kind", "the kind from the header: the same", both(kinds, kind="mask")),
    ("distinct dealers", "distinct dealers: the key", both(known, "M") + both(known, "batch")), ("enough dealers", "rows give all values: a batch that cannot run", both(known, "few")),
    ("one M", "one M: no signature", both(again, "M")), ("one mask, mask name", "one mask for each party, and its name: a false key", both(two_masks)),
    ("mask name", "the name of a mask holds both records: a false key after a drop", both(after_drop, "mask")), ("link name", "the name of a link holds its ends: the same", both(after_drop, "link")),
    ("count reply", "2f + 1 signers of a root: a sound batch is aborted", both(alone, "reply")), ("next level, restart", "a level is fixed once, and no root after a restart: a false product serves", both(levels, "twice")),
    ("recorded reply", "the recorded reply: the same", both(levels, "own")), ("count commit", "2f + 1 signers of a commit: the same", both(alone, "commit")),
    ("all levels", "a signer's commit follows the last level: the same", both(held)),
    ("all levels, last level", "the same, at signers and in the state: an unchecked pool", both(early)),
    ("count abort", "f + 1 signers of an abort: a sound batch is aborted", both(alone, "abort")),
    ("ends once", "a batch ends once: the key", both(both_ends, ["commit", "abort"]) + both(both_ends, ["abort", "commit"])),
    ("read abort", "keys leave on a read abort: the key", both(both_ends, ["commit"])), ("link on commit", "links follow read commits: the key", both(both_ends, ["abort"])),
    ("count identify", "f + 1 signers of a finding: an honest party is named", both(alone, "identify")), ("finding", "a signer's own finding: the same", both(alone, "finding")),
    ("bar signs", "no signature on any object up to the bar: the same", both(framed, "bar")),
    ("signs once", "each statement once: the same", both(framed, "same")), ("restart", "no result on an older batch after a restart: the same", both(framed, "restart") + both(framed, "rejoin")),
    ("count quarter", "2f + 1 heights: heights are skipped", both(alone, "quarter")), ("lane heights", "heights of the lane: the same", both(alone, "off lane")),
    ("verify", "a signature verifies: the same", both(files, "junk")), ("last quarter", "the last quarter: old signatures spend the supply", both(alone, "old quarter")),
    ("quarter formed", "the state gives the quarter: the key", both(twice, "quarter")), ("own outcomes", "own outcomes move a lane: the key", both(twice, "signature")),
    ("count drop", "2f + 1 signers of a drop: the supply ends", both(alone, "drop")), ("last drop", "the last drop: the same, on old signatures", both(alone, "again")),
    ("post digest", "the values of a post: a false key", both(lies, "digest")), ("post proof", "the proof of a post: the same", both(lies, "post")),
    ("proof", "the proof of a published value: the same", both(lies, "proof")), ("tie", "the tie to the dealt mask: the same", both(lies, "tie")), ("T values", "T published values: the same", both(lies, "few")),
    ("one post, coins", "the stored post, and coins that hash the statement: the key", both(files, "again")),
    ("this epoch, showings", "a height of this epoch, and T showings: the key", both(beyond)), ("attempt name", "the name of a point holds the attempt: the key", both(late, "replay")),
    ("sender", "the signature on a point: a rejected response", both(late, "forge")), ("decode", "2f + 1 points: the same", both(late, "fit")), ("z after b", "z after b = 1: the same", both(late, "plain")),
    ("asker", "a part goes to its party: the key, with the files of one party", both(files, "ask")), ("fresh pad", "a fresh pad for each write: the same", both(files, "read")),
    ("file tag, file test", "the tag on names, and the tests under the records: the key, from renamed files", both(files, "rename")),
    ("file tag", "the tag alone, on an own dealing: the same", both(files, "rename own")), ("own digest", "the digest of an own dealing under the tag: the key, from an older write", both(older)),
    ("erased steps", "no step in an erased epoch: an honest party is named, on a second result", both(forgot)),
    ("part hash", "a part meets its hash: no rejoining", both(files, "lie")), ("own part", "the party keeps its own part: the same, beside silent cheaters", both(files, "quiet")),
    ("part start, part kept", "both tests on a kept part: the same", both(files, "overwrite")), ("erase", "working points go: the key, from one late read", both(files, "erase")),
    ("erased steps", "no step in an erased epoch: the key, after a late rejoin on old files, or from points dealt after it, also beside a bar and no mark", both(files, "parts") + both(redealt) + both(redealt, True)),
    ("serves, erased steps", "the same, and no older value without files: the same, after a restart", both(files, "late") + both(files, "reply")),
]
IDLE = [
    ("not first, holders", "the bar on the first output, even with the test on its parties", both(outputs, "first")),
    ("echo member", "echoes as a member only", both(torn, "outsiders")),
    ("mark checks, none failed, sync checks", "the checks at a mark and in a sync", both(forged, "mark")), ("sync ends", "the end of a process at a sync", both(stray)),
    ("bar rejoins, bar deletes, start on path", "the bar on files, and the path of an earlier start", both(barred) + both(astray)),
    ("member, on path", "membership and path of a signer", both(stranger) + both(off_path)), ("start signed", "the signature on a start in a block", both(files, "start")),
    ("key step on commit", "the key step after a commit", both(again, "early")), ("drop ends a pool", "the end of a pool with no M at a drop", both(again, "pool")),
    ("signed post", "the signature on a post", both(lies, "forged")),
    ("publisher, recorded mask", "signer and name of a published value", both(lies, "relay") + both(republished)), ("serves", "no older value without files", both(files, "forget") + both(files, "late") + both(files, "reply")),
    ("answers once", "one body under a name", both(files, "again")), ("own start", "the own signature on an earlier start", both(files, "planted")), ("T parts", "T parts", both(files, "short")),
    ("erased", "the bar on records in an erased epoch", both(overdue, "quarter") + both(overdue, "drop")),
] + [(x, "one rule of a pair: " + x, p) for pair, p in (("name height", both(renamed)), ("one mask", both(two_masks)), ("next level", both(levels, "twice")), ("last level", both(early) + both(held)), ("one post, coins", both(files, "again")),
                                                         ("this epoch, showings", both(beyond)), ("file test", both(files, "rename") + both(files, "rename own")), ("part start, part kept", both(files, "overwrite"))) for x in pair.split(", ")]

if __name__ == "__main__":
    main([("Tables E and G, blocks and starts", TABLE, IDLE, both(calm, "all") + both(calm, "silent") + both(calm, "faults") + both(lambda n, N: not pruned(n, N)) + both(lambda n, N: not pruned(n, N, True)) + both(lambda n, N: not back(n, N, "last") and hidden(n)) + both(both_live) + both(lambda n, N: not stopped(n, N, "lost") and hidden(n)) + both(lambda n, N: not stale(n, N, "M") and hidden(n)) + both(lambda n, N: not stall(n, N)) + both(older, "end"))], Chain)
