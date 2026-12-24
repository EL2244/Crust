"""Honest runs and plays for local_cores_inputs.py on the steps after the message."""
import contextlib

from _local_inputs_plays import *


SIGNED = []


def signs(count, **more):
    def run(net):
        G = Group(net, **more)
        for i in range(count):
            G.approve(b"m%d" % i, b"ctx")
            if not G.until(200, lambda: G.got and G.output(*G.got, b"ctx", b"m%d" % i)[1]):
                return False
            SIGNED.append(G.P["T"])
        return not G.false()
    return full(run)


def quiet(**more):
    """An honest run at the small size, with carried blocks. The view holds what the functionality shows, and no more."""
    def run(net):
        G, done, names = Group(net, **more), 0, None
        G.approve(b"m")
        for _ in range(12):
            rid = G.batch([names] if names else 1)
            done += bool(G.sign((rid, 0)))
            G.close((rid, 0))
            names = [x if all(G.p[j].items[x]["state"] == "free" for j in G.req["S"]) else None for x in G.names(rid)]
        return done and not (net.more() or net.key() or G.false() or G.early())
    return run


WALKED = dict(batches=0, carried=0, attempts=0, releases=0)


def walk(WALKED=WALKED, **more):
    """A lying coordinator takes random steps under all rules. It gives True if nothing shows or passes that the functionality bars."""
    def run(net):
        r, names, atts, reqs, new, tried, work, seen = np.random.default_rng(net.rng.integers(2 ** 32)), [], [], [], [], [], [], set()
        G = Group(net, C={int(j) + 1 for j in r.choice(more.get("N", 5), 2, replace=False)}, **more)
        sets = [S for S in G.P["sets"] if G.C <= set(S)]

        def passed(rid, at):
            names.extend(G.names(rid, a) for a in range(len(at)))
            atts.extend((rid, a) for a in range(len(at)))
            new.extend(atts[-len(at):])
            WALKED["batches"] += 1
            WALKED["carried"] += any(x for a in at for x in a)
        pick = lambda xs: xs[r.integers(len(xs))]
        some = lambda xs: [x for x in xs if r.random() < .5]
        usable = lambda x: r.random() < .03 or all(x in p.items and p.items[x]["state"][0] in ("f", "bound") for p in G.p.values() if not p.corrupt)
        for _ in range(60):
            act = r.integers(9)
            G.approve(pick([b"m", b"another"]), who=some(G.good) if r.random() < .2 else None)
            if act < 3 or not (new or work):
                old = pick(tried[-2:]) if tried and r.random() < .7 else pick(names) if names else [None] * 10
                at = [[x if usable(x) else None for x in old]] + [[None if r.random() < .97 else pick(old) for _ in old]] * r.integers(2)
                skip = some(G.good) if r.random() < .2 else []
                later = r.random() < .25
                rid = G.batch(at, S=pick(sets[-1:] * 6 + sets[-3:]), word=lambda j: "fail" if j in skip else "pass", stop=later and "join", **(dict(req=pick(reqs)) if reqs and r.random() < .1 else {}))
                reqs.append(G.req)
                rid and (work.append((rid, at)) if later else passed(rid, at))
            elif work and (act == 8 or not new):      # a batch that waited beside others ends, or times out at some parties
                rid, at = work.pop(r.integers(len(work)))
                [G.p[j].fail(rid) for j in (some(G.good) if r.random() < .2 else [])]
                with contextlib.suppress(LookupError):
                    G.finish(rid) and passed(rid, at)
            elif act < 7 and (att := new.pop() if r.random() < .85 else pick(atts)) in G.p[max(G.C)].atts:
                net.lie = set(some(G.good)) if r.random() < .2 else set()
                S = G.p[max(G.C)].atts[att]["S"]
                tried.append(G.names(*att))
                on = pick([other_top, shift_one, lambda *a: a[2:], lambda *a: a[2:]])
                if att not in seen and any(G.p[j].atts.get(att, {}).get("step") == "ready" for j in G.good):      # each once, if an honest signer takes it up
                    WALKED["attempts"] += 1
                    seen.add(att)
                with contextlib.suppress(LookupError, ValueError):      # the coordinator lacks a message that its move reads
                    WALKED["releases"] += bool(G.sign(att, split=[pick([j for j in S if j in G.good])] if on is other_top else None, on=on, push=r.random() < .5, inside=r.random() < .5,
                                                      stop=pick([None] * 8 + ["top", "bit", "open0", "part0", "open1", "opened", "check", "points", "skip", "early"]),
                                                      lists=fitted(pick(["few", "own", "macs", "degree"])) if on is shift_one and r.random() < .7 else None))
            elif act == 7:
                [G.p[j].close(pick(atts)) if r.random() < .7 else G.p[j].drop(pick(pick(names))) for j in some(G.all)]
            elif r.random() < .2:
                G.p[pick(G.good)].restart()
        return not (net.more() or net.key() or G.false() or G.early() or G.refused() or net.events)
    return run


def walk_finds(net): return any(not walk(dict(WALKED), **x)(net) for x in (dict(), dict(parts=True, dither="own")))


def forged(net, how):
    """The stock verifier accepts a signature on a context and message that nobody approved for this key."""
    G = Group(net)
    other, extra, ctx, msg = G.generate(G.P, False), {}, b"", b"pay"
    if how == "none":
        extra = dict(ctx=ctx, msg=msg)
    elif how == "mu":
        G.approve(b"m")
        extra = dict(mu=ml.message_hash(G.p[1].keys[G.kid]["pk"], ctx, msg))
    elif how == "key":
        G.approve(msg, kid=other)
    elif how == "bare":
        G.approve(b"\x00\x03ctx" + msg)
        ctx = b"ctx"
    else:
        G.approve(msg, b"c" * 256)
        msg = b"c" * 256 + msg
    return G.until(40, lambda: G.got and G.output(*G.got, ctx, msg)[1], extra=lambda step, j: extra if step == "top" else {})


def bad_output(net):
    """A cheater moves one cell by two arcs. All tests pass, and the signature does not verify."""
    G = Group(net)
    terms = G.p[5].terms
    G.p[5].terms = lambda **m: (out := terms(**m), out["cells"][0].__setitem__(0, out["cells"][0][0] + 2 ** (G.P["r"] - 3)))[0]
    G.approve(b"m")
    return G.until(25, lambda: G.got and (out := G.output(*G.got, b"", b"m"))[0] and not out[1])


def two_bits(net, how):
    G = Group(net)
    for _ in range(9):
        G.approve(b"m")
        att = (G.batch(), 0)
        G.sign(att, stop="bit")
        G.approve(b"another")
        G.sign(att, stop="bit", push=True) if how == "top" else [G.p[j].bit(att=att, at=np.arange(30), v=net.rng.integers(0, 16, 30)) for j in G.good]
    return "two bits" in net.events


def other_top(step, view, at, v): return (at, (v + view) % 16) if step == "bit" else (at, v)


def split(net, how, test, stop="points", **more):
    """Two honest signers hold other messages or other tops."""
    G = Group(net, **more)
    u, v = G.good[:2]
    G.approve(b"m")
    how == "message" and G.p[v].approve(G.kid, b"", b"another")

    def extra(step, j):
        if how == "openers" and step == "go":
            return dict(run={0: (j, 4, 5)})
        if how == "reflect" and step == "points" and j in G.good and G.p[j].atts:
            A = next(iter(G.p[j].atts.values()))
            return dict(macs={l: G.p[j].mac(A, *((j, l) if l in G.good else (l, j)), 1) for l in G.all if l != j})
        return {}
    G.until(8, lambda: False, split=[v], on=other_top if how != "message" else lambda *a: a[2:], extra=extra, inside=True, push=True, stop=stop)
    return getattr(net, test)()


def turned(net, turn={1: 3, 3: 2}, hashed=False):
    """Signers 1 and 3 are told other turns of the runs, so that each opens the first block alone beside the cheaters, on a top of its own. The turns travel beside the request, or in it if hashed."""
    G = Group(net)
    G.approve(b"m")
    G.until(8, lambda: False, lambda: G.batch(turn=turn, hashed=hashed), split=[3], on=other_top, inside=True, push=True, stop="open0")
    return net.key()


def top_again(net):
    """A carried block, whose top one signer opens in its second attempt."""
    G = Group(net)
    G.approve(b"m")
    rid = G.batch()
    G.sign((rid, 0), stop="top")
    G.sign((G.batch([G.names(rid)]), 0), who=[G.good[0]], stop="top")
    return net.more()


def zero_bit(net, how):
    G = Group(net)
    G.approve(b"m"), net.lie.add(G.good[1])
    return (G.until(6, lambda: False, push=True, stop="open0") or net.more()) if how == "pads" else G.until(20, G.refused, push=True)


def shown(net, test, how={}, make={}, **more):
    G = Group(net, **more)
    return G.kid and (G.approve(b"m"), G.until(6, lambda: test(G), lambda: G.batch(**make), **how))[1]


def bare_top(G): return G.net.shows([x for B in G.net.batches.values() for t in B["tops"].values() for x in t["bare"].f])


def tie(net):
    G = Group(net)
    G.approve(b"m"), net.lie.add("tie")
    return G.until(30, G.false)


def hidden(G):
    """Replies to the top bits that leave each band empty."""
    return lambda step, view, at, v: (at, (Q // 2 - 16 * (Q - 1 >> G.P["r"]) * next(iter(G.p[5].atts.values()))["J"][at]) % Q >> CUT) if step == "part" else (at, v)


def out_of_band(net, test, named=False, **more):
    G = Group(net, parts=True, **more)
    G.approve(b"m")
    how = dict(extra=lambda step, j: dict(band=np.zeros(0, np.int64)) if step == "part" else {}) if named else dict(on=hidden(G))
    return G.until(40, lambda: test(G), **how)


def short_reply(net):
    G = Group(net)
    G.approve(b"m")

    def on(step, view, at, v):
        A = next(iter(G.p[5].atts.values()))
        keep = window(G.P, A["bl"], (v + 16 * (Q - 1 >> G.P["r"]) * A["J"][at]) % Q, at) if step == "low" else at >= 0
        return at[keep], v[keep]
    return G.until(40, G.false, on=on)


def lone_release(net):
    """Only one honest signer gets the lists of step 8, so it releases alone."""
    G = Group(net)
    G.approve(b"m")
    G.until(40, lambda: any(k[0] == "release" for k in net.log), lists=lambda step, view, j, told: dict(told, lists={}) if j in G.good[1:] else told)
    return net.more()


def new_seed(net, how):
    """A cheater opens another dither than it noted, or the coordinator lists another note for an honest signer."""
    G, seed = Group(net, dither="own"), net.rng.bytes(48)
    G.approve(b"m")
    if how == "note":
        u = G.good[0]

        def make():
            rid = G.batch(stop="join")
            net.pre[x := H("note", rid, 0, u, seed)] = seed
            return G.finish(rid, note=lambda v: v | {u: [x]})
        return G.until(40, lambda: G.false() or G.early() or net.key(), make, push=True,
                       lists=lambda step, view, j, told: dict(told, seeds=told["seeds"] | {u: seed}) if step == "third" else told)

    def on(step, view, at, v):
        att, A = next(iter(G.p[5].atts.items()))
        return (at, (v + expand(net, seed, *att, 5, A["bl"]).n - A["u"].n) % 16) if step == "bit" else (at, v)
    return G.until(30, G.false, on=on, lists=lambda step, view, j, told: dict(told, seeds=told["seeds"] | {5: seed}) if step == "third" else told)


def entered(net):
    G = Group(net)
    G.approve(b"m")
    rid = G.batch(stop="join")
    G.p[1].terms(rid=rid)
    return G.finish(rid) and (G.sign((rid, 0)), net.more())[1]


def two_keys(net):
    G = Group(net)
    other = G.generate(G.P, False)
    G.approve(b"m"), G.approve(b"m", kid=other)
    [G.sign((G.batch(kid=k), 0), push=True, inside=True) for k in (other, G.kid)]
    return net.key()


def plays(f, *a, n=2, wrap=lambda p: p, **k): return [wrap(lambda net: f(net, *a, **k))] * n
def false(n=2, **how): return plays(lifts, 30, how, n=n, wrap=bare)
def key(G): return G.net.key()
def more(G): return G.net.more()
