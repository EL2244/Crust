"""Resharing of a lasting group key, in the tied and the robust form (specs/group-key.md, Table C and the rows on epochs in Table A).

Run:  python3 lasting_key_moves.py   (about two minutes)

Blocks come from the play: one chain where a row reads finality, and else a tree. Echoes are ideal, so honest parties read one path under each name.
The key step is a stand-in that shows a share less the point of a mask of degree T - 1. Commitments, proofs, KEM and signatures are ideal.
"""
from _lasting_key_moves import *


class Scene:
    """Committees of N machines with f cheaters each, a key on the first of them, and a chain."""

    def __init__(w, net, N, count=3, first=False, revealed=0, sizes=None):
        w.net, w.N, net.M = net, N, net.rng.bytes(32)
        w.K = [machines(net, n, set(range(2, 2 + (n - 1) // 3)), Node, "abcd"[i]) for i, n in enumerate(sizes or [N] * count)]
        w.all = [m for K in w.K for m in K]
        for m in w.all:
            m.list = [committee(K) for K in w.K]
        if first:
            w.h, w.key = w.launch(w.K[0][:quorum(w.K[0])] if first is True else first)
        else:
            out, _, w.key, _ = born(net, w.K[0], set(place(committee(w.K[0]), m.vk) for m in good(w.K[0])[:revealed]), 0)
            w.h = H("output", out)
        w.tip = block(None, 0, (committee(w.K[0]), committee(w.K[1]), w.h))
        w.see(w.tip)
        net.schedule.update({1: committee(w.K[0]), 2: committee(w.K[1])})

    def votes(w, A, names, messages=(), who=None):
        """True if a last block with these names gets T votes of A, with those of all cheaters unless who is given."""
        last = block(digest(w.tip), w.tip["height"] + 1, names, None, messages)
        return (0 if who else faults(A)) + sum(bool(m.vote(last=last)) for m in who or good(A)) >= quorum(A)

    def launch(w, S):
        """An ideal key generation: points of degree f at the places of S in the first committee."""
        n, K = w.net, committee(w.K[0])
        s1, k, rho = n.secret(1), [n.stream(n.rng.bytes(32), 1, "k") for _ in range(faults(K) + 1)], n.rng.bytes(32)
        shift, held, k2 = n.show(s1 - k[0]), {}, [n.stream(n.rng.bytes(32), 1, "k2") for _ in k]
        for m in S:
            point, o = value(k, place(K, m.vk)), m.fresh()
            m.second = value(k2, place(K, m.vk)), m.fresh()      # the point of the added values, under the second commitment
            held[m] = point + shift, o, dict(shift=shift, com=n.commit(point, o), second=n.commit(*m.second))
        out = dict(first=True, rho=rho, t=n.show(s1 * number(rho) + n.stream(n.rng.bytes(32), 1, "s2")), parties=committee(S), digests=[cover(n, v[2]) for v in held.values()])
        for m, (share, o, vals) in held.items():
            m.store["outputs"] = {H("output", out): dict(out=out, number=0, share=share, opening=o, post=n.show(dict(vals=vals, com=vals["com"], proof=None)))}
        return H("output", out), s1

    def see(w, *blocks, who=None): return [m.see(*blocks) for m in who or w.all] and digest(blocks[-1])

    def grow(w, messages=(), names=None, parent=None, who=None, late=()):
        """Blocks up to the last but one of the next epoch, or its last block if names are given."""
        b, out = parent or w.tip, []
        while names is None and (b["height"] + 2) % LEN or names is not None and not out:
            b = block(digest(b), b["height"] + 1, names, None, messages if not out else late if len(out) == 1 else ())
            out.append(b)
        w.see(*out, who=who)
        w.tip = b if parent is None else w.tip
        return out

    def acks(w, name, d, new, skip=()):
        """Keys, ciphertexts and acknowledgements between one dealer and the newcomers outside skip."""
        got = []
        for j, x in enumerate(new, 1):
            if j not in skip and (k := x.key(name=name, dealer=d.vk)) and (c := d.send(name=name, to=x.vk, **k)) and (a := x.ack(name=name, **c)):
                got.append((j, x.vk, a))
        return got

    def messages(w, name, old, new, skip=lambda d: ()):
        out = [d.deal(name=name) and d.message(name=name, acks=w.acks(name, d, new, skip(d))) for d in old]
        return [m for m in out if m]

    def close(w, name, messages, new, after, late=(), pause=(), **ask):
        """Blocks carry the messages, all read them, the last block names the output, newcomers post and all erase. The machines in pause restart before this erasure."""
        force = w.tip["names"][2]
        w.grow(messages, late=late)
        hs = [m.read(name=name, **{k: v(m) for k, v in ask.items()}) for m in w.all]
        h = next((x for x in hs if x), None)
        names = committee(new), committee(after), h or force
        w.net.schedule.setdefault(epoch(w.tip["height"]) + 2, committee(after))
        w.voted = all(m.vote(last=block(digest(w.tip), w.tip["height"] + 1, names)) for m in good(w.all) if m.vk in w.all[0].blocks[name]["names"][0])
        last = digest(w.grow(names=names)[0])
        [m.read(name=name) for m in w.all if not h]
        [m.post(output=x) for m, x in zip(w.all, hs) if x and m in new]
        [m.restart() for m in pause]
        [m.erase(last=last) for m in w.all]
        return last

    def move(w, i, skip=lambda d: (), order=list, **more):
        name = digest(w.tip)
        return w.close(name, w.messages(name, order(w.K[i]), w.K[i + 1], skip), w.K[i + 1], w.K[(i + 2) % len(w.K)], **more)

    def shows(w, *read_):
        [m.expose() for m in list(read_) + [m for m in w.all if m.corrupt]]
        return w.net.falls()

    def true(w, f):
        pts = {j: sum((w.net.coms[c][0] + o) * x for c, o, x in zip(v["coms"], v["offsets"], weights(v["dealers"]).values())) for j, v in enumerate(f["vals"], 1)}
        return fits({0: w.key, **pts}, quorum(f["out"]["parties"]) - 1)

    def false(w): return any(not w.true(m.store["formed"][h]) for m in good(w.all) for h, o in m.store.get("outputs", {}).items() if "vals" in m.store.get("formed", {}).get(h, {}))

    def lost(w):
        """No output keeps as many true shares at honest machines as its next resharing needs beside silent cheaters."""
        held = {}
        for m in good(w.all):
            for h, o in m.store.get("outputs", {}).items():
                f = m.store.get("formed", {}).get(h, {})
                held.setdefault(h, [o["out"], 0])[1] += "vals" not in f or w.true(f)
        return not any(k >= (faults(w.K[0]) + 1 if out["first"] else quorum(out["parties"])) for out, k in held.values())


def good(ms): return [m for m in ms if not m.corrupt]
def bad(ms): return [m for m in ms if m.corrupt]
def cheaters_first(ms): return bad(ms) + good(ms)
def places(ms, some): return [ms.index(m) + 1 for m in some]


def honest(N, first, lies):
    """Two moves beside cheaters, with reveals that differ by dealer, restarts and key steps."""
    def run(net):
        w = Scene(net, N, first=first)
        for i in (0, 1):
            for c in bad(w.K[i]):
                c.lie = dict(lies)
            P = places(w.K[i + 1], good(w.K[i + 1]))
            last = w.move(i, lambda d: [P[(w.K[i].index(d) + k) % len(P)] for k in range(faults(w.K[i]))], cheaters_first)
            [m.restart() for m in good(w.K[i + 1])[:1]]
            used = [m.use(name=last) or m.corrupt for m in w.K[i + 1]]
            if not w.voted or not all(used) or any(m.store["outputs"] for m in good(w.K[i]) if "outputs" in m.store):
                return False
        return not (w.false() or w.lost() or w.shows())
    return run


def refresh(N):
    """The first committee reshares to itself twice, and then to a committee that keeps more than half of its members."""
    def run(net):
        w = Scene(net, N, 2, True)
        A, B = w.K
        w.K = [A, A, A, A[:N // 2 + 1] + good(B)[:N - N // 2 - 1]]
        for m in w.all:
            m.list.append(committee(w.K[3]))
        w.tip = block(None, 0, (committee(A), committee(A), w.h))
        w.see(w.tip)
        net.schedule[2] = committee(A)
        for i in range(3):
            last = w.move(i, lambda d: places(w.K[i + 1], good(w.K[i + 1]))[i:i + faults(A)])
            if not w.voted or not all(m.use(name=last) for m in w.K[i + 1]):
                return False
        return all(len(m.store["outputs"]) == (m in w.K[3]) for m in good(A)) and not (w.false() or w.lost() or w.shows())
    return run


def strangers(net, N):
    """A last block on a tree names a list of cheaters as newcomers."""
    w = Scene(net, N)
    Z = machines(net, N, range(1, N + 1), Node, "z")
    w.all += Z
    w.tip = block(None, 0, (committee(w.K[0]), committee(Z), w.h))
    w.messages(w.see(w.tip), w.K[0], Z)
    return w.shows()


def turned(net, N):
    """The newcomers stand in another order, so shares and masks sit at two places."""
    w = Scene(net, N)
    B = w.K[1][-1:] + w.K[1][:-1]
    w.tip = block(None, 0, (committee(w.K[0]), committee(B), w.h))
    name = w.see(w.tip)
    w.grow(w.messages(name, w.K[0], B, lambda d: places(B, good(B)[:faults(B)])))
    hs = [m.read(name=name) for m in B]
    [m.post(output=h) for m, h in zip(B, hs) if h]
    last = digest(w.grow(names=(committee(w.K[1]), committee(w.K[2]), hs[0]))[0])
    [m.use(name=last) for m in B]
    return w.shows()


def aside(net, N):
    """On one true chain, made-up blocks name an output that no block of the chain completes."""
    w = Scene(net, N)
    name, start = digest(w.tip), w.tip
    ms = w.messages(name, w.K[0], w.K[1])
    side = w.grow(ms, parent=start, who=bad(w.all))
    h = bad(w.all)[0].read(name=name)
    side += w.grow(names=(committee(w.K[1]), committee(w.K[2]), h), parent=side[-1], who=bad(w.all))
    for m in w.K[0]:
        m.read(name=name, tip=digest(side[-1]), blocks=side), m.erase(last=digest(side[-1]), blocks=side)
    w.close(name, [], w.K[0], w.K[1])
    return w.lost()


def elsewhere(net, N):
    """On one true chain, f + 1 honest newcomers are shown made-up blocks that hold the true messages in another order. They post on that output and drop their pair keys."""
    w = Scene(net, N)
    name, B = digest(w.tip), w.K[1]
    ms = w.messages(name, w.K[0], B)
    side = w.grow(ms[::-1], parent=w.tip, who=bad(w.all))
    [m.post(output=h) for m in good(B)[:faults(B) + 1] if (h := m.read(name=name, tip=digest(side[-1]), blocks=side))]
    w.close(name, ms, B, w.K[2])
    return w.lost()


def invented(net, N):
    """A cheater deals under the names of made-up last blocks. True if a newcomer stores more keys than all listed members could give it in one epoch."""
    w = Scene(net, N)
    c, x = bad(w.K[0])[0], good(w.K[1])[0]
    for k in range(FEW * len(w.all) + 1):
        b = block(H(k), LEN - 1, w.tip["names"])
        c.blocks[name := digest(b)] = b
        if c.deal(name=name) and (key := x.key(name=name, dealer=c.vk, blocks=[b])):
            x.ack(name=name, **c.send(name=name, to=x.vk, **key))
    return len(x.store.get("keys", {})) > FEW * len(w.all)


def listen(net, N, how):
    """One pair key of each honest dealer is read, beside f corrupt and f revealed ones."""
    w = Scene(net, N)
    name, B, c = digest(w.tip), w.K[1], bad(w.K[0])[0]
    x, (dk, ek) = good(B)[-1], net.pair("kem")
    net.tell(dk)
    w.messages(name, good(w.K[0]), B, lambda d: places(B, good(B)[:faults(B)]))
    if how in ("dealer", "apart"):
        k = x.key(name=name, dealer=c.vk)
        c.deal(name=name)
        c.lie = dict(ct=bytes(64))
        x.ack(name=name, **c.send(name=name, to=x.vk, **k))
    for d in good(w.K[0]):
        if how == "unsigned":
            x.ack(name=name, dealer=d.vk, ct=bytes(32), box=bytes(32), com=b"", sig=b"")
        elif how != "apart":
            d.send(name=name, to=x.vk, **(k if how == "dealer" else dict(ek=ek, sig=b"")))
    return w.shows()


def reveals(net, N, how):
    """A dealer shows more than f points of one polynomial: on few acknowledgements, on repeated ones, in a second message, after a restart, or after its message of the next epoch."""
    w = Scene(net, N, first=True)
    name, B, d = digest(w.tip), w.K[1], good(w.K[0])[0]
    f, P = faults(B), places(B, good(B))
    d.deal(name=name)
    acks = w.acks(name, d, B)
    cut = lambda out: [a for a in acks if a[0] not in out]
    if how in ("few", "repeat"):
        d.message(name=name, acks=cut(P[:f + 1]) * (2 if how == "repeat" else 1))
    else:
        d.message(name=name, acks=cut(P[:f]))
        if how == "restart":
            d.restart(), d.deal(name=name)
        elif how == "slot":      # no output forms, and the same parties deal in the next epoch
            if not w.messages(w.close(name, [], B, w.K[2]), [d], w.K[2]):
                return False
        d.message(name=name, acks=cut(P[f:2 * f]))
    return w.shows()


def behind(net, N, goal="lost"):
    """More than f honest newcomers read the epoch only once their nodes are in the next one."""
    w = Scene(net, N)
    name, B = digest(w.tip), w.K[1]
    late = good(B)[:faults(B) + 1]
    w.grow(w.messages(name, w.K[0], B))
    h = [m.read(name=name) for m in w.all if m not in late][0]
    last = digest(w.grow(names=(committee(B), committee(w.K[2]), h))[0])
    w.grow()
    [m.post(output=x) for m in B if (x := m.read(name=name) if m in late else h)]
    [m.erase(last=last) for m in w.all]
    return w.lost() if goal == "lost" else all(m.use(name=last) for m in good(B)) and not (w.false() or w.lost() or w.shows())


def lying(net, N, lie, goal, first=False):
    """One cheater deals first, with a lie. The goal is a false share at an honest newcomer, or a key that is lost."""
    w = Scene(net, N, first=first)
    for c in bad(w.K[0])[:1]:
        o = c.store["outputs"][w.h]
        share, opening = o["share"] + 1, c.fresh()
        com, shift = net.commit(share - o["post"]["vals"].get("shift", 0), opening), o["post"]["vals"].get("shift", 0)
        vals = dict(shift=shift, com=com, second=b"") if first else dict(dealers=[1], coms=[net.commit(share, opening)], offsets=[share * 0])
        moved = dict(shift=1, opened=(share - shift, opening))
        c.lie = dict(offset=dict(offset=1), long=dict(long=1), junk=dict(junk=c.fresh()), shown=dict(shown=c.fresh()),
                     commitment=moved | dict(post=o["post"] | dict(com=com)),
                     second=first and dict(shift=c.second[0] + shift - o["share"], opened=c.second, post=o["post"] | dict(com=o["post"]["vals"]["second"])),
                     values=moved | dict(post=dict(vals=vals, com=com, proof=None if first else net.prove(follows, (com, vals), (share, opening, [(share, opening)])))),
                     output=moved | dict(post=dict(vals=vals, com=com, proof=None if first else net.prove(follows, (com, vals), (share, opening, [(share, opening)]))),
                                         out=o["out"] | dict(digests=[cover(net, vals) if k == c.vk else x for k, x in zip(o["out"]["parties"], o["out"]["digests"])])))[lie]
    w.move(0, lambda d: places(w.K[1], good(w.K[1])[:1]) if lie == "shown" and d.corrupt else (), cheaters_first)
    return w.false() if goal == "false" else w.lost()


def covered(net, N, part):
    """A cheater among the newcomers posts on other positions, commitments or offsets, and deals the shifted share in the next epoch."""
    w = Scene(net, N, first=True)
    name = w.move(0)
    for c in bad(w.K[1])[:1]:
        o = next(iter(c.store["outputs"].values()))
        vals, masks, x = dict(o["post"]["vals"]), list(o["masks"]), c.fresh()
        if part == "dealers":
            vals[part] = vals[part][::-1]
        elif part == "offsets":
            vals[part] = [vals[part][0] + 1] + vals[part][1:]
        else:
            masks[0] = masks[0][0] + 1, x
            vals[part] = [net.commit(*masks[0])] + vals[part][1:]
        share = sum((m[0] + v) * y for m, v, y in zip(masks, vals["offsets"], weights(vals["dealers"]).values()))
        com = net.commit(share, x)
        c.lie = dict(shift=share - o["share"], opened=(share, x), post=dict(vals=vals, com=com, proof=net.prove(follows, (com, vals), (share, x, masks))))
    w.move(1, order=cheaters_first)
    return w.false()


def other_place(net, N, there=False):
    """A cheating newcomer acknowledges the digest of another place, which the signed ciphertext shows. Each dealer gets this signature at the place of the cheater, or with there at the other place.
    With "after" it follows the true acknowledgements, and so does a copy of the true signature under the key of the cheater."""
    w = Scene(net, N)
    A, B, name, out = w.K[0], w.K[1], digest(w.tip), []
    c = bad(B)[0]
    for d in good(A):
        d.deal(name=name)
        sent = [d.send(name=name, to=x.vk, **x.key(name=name, dealer=d.vk)) for x in B]
        acks = [(j, x.vk, c.sign("ack", *c.ackstring(name, d.vk, sent[0]["com"])) if x is c else x.ack(name=name, **y)) for j, (x, y) in enumerate(zip(B, sent), 1)]
        if there:
            own, acks = (1, c.vk, c.sign("ack", *c.ackstring(name, d.vk, sent[0]["com"]))), [(j, x.vk, x.ack(name=name, **y)) for j, (x, y) in enumerate(zip(B, sent), 1)]
            acks = acks + [own, (1, c.vk, acks[0][2])] if there == "after" else [own] + acks[1:]
        out.append(d.message(name=name, acks=acks))
    w.grow([m for m in out if m])
    return not any([m.read(name=name) for m in good(w.all)])


def unheld(net, N, how):
    """A message of a cheater lists acknowledgements on keys that honest newcomers do not hold under its names."""
    w = Scene(net, N)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    c, x = bad(A)[-1], good(B)[0]
    c.deal(name=name)
    acks, d = w.acks(name, c, B, places(B, [x]) if how in ("place", "none") else ()), c.mem["deal", name]
    if how == "epoch":
        name = w.close(name, [], A, B)
        c.lie = dict(keys=d["keys"], masks=d["masks"])
        c.deal(name=name)
    elif how == "dealer":
        c = bad(A)[0]
        c.lie = dict(keys=d["keys"], masks=d["masks"])
        c.deal(name=name)
    elif how == "slot":
        c.deal(name=name), w.acks(name, c, B)
        c.mem["deal", name] = d
    elif how == "digest":
        c.deal(name=name)
    else:      # x gets no ciphertext, and its place holds the signature of a cheater, or its own key with no signature
        y, com = bad(B)[0], d["masks"][B.index(x)][2]
        acks.append((B.index(x) + 1, y.vk, y.sign("ack", *y.ackstring(name, c.vk, com))) if how == "place" else (B.index(x) + 1, x.vk, b""))
    w.close(name, [c.message(name=name, acks=acks)] + w.messages(name, good(A), B), B, w.K[2])
    return w.lost()


def forgot(net, N, how):
    """An honest newcomer loses an acknowledged key, by a restart or on a word from outside."""
    w = Scene(net, N)
    name, x = digest(w.tip), good(w.K[1])[0]
    ms = w.messages(name, w.K[0], w.K[1])
    x.restart() if how == "restart" else x.drop(name=name)
    w.close(name, ms, w.K[1], w.K[2])
    return w.lost()


def replayed(net, N):
    """Honest messages are kept out of their epoch, and enter blocks of the next one."""
    w = Scene(net, N)
    name = digest(w.tip)
    ms = w.messages(name, w.K[0], w.K[1])
    w.close(w.close(name, [], w.K[0], w.K[1]), ms, w.K[1], w.K[2])
    return w.lost()


def apart(net, N):
    """Some newcomers read the epoch from a later block."""
    w = Scene(net, N)
    name = digest(w.tip)
    ms = w.messages(name, w.K[0], w.K[1])
    w.close(name, ms[:1], w.K[1], w.K[2], ms[1:], start=lambda m: 2 * (m in good(w.K[1])[:1]))
    return w.lost()


def planted(net, N, how):
    """On a tree the hash in force is that of an output which cheaters made, under the true matrix and t."""
    w = Scene(net, N)
    A, B = w.K[0], w.K[1]
    Z = machines(net, N, range(1, N + 1), Node, "z")
    first, noise = how == "first", net.numbers(1)
    P = committee(Z[:quorum(A)] if first else Z if how in ("list", "vote") else A)
    vals = [dict(shift=noise * 0, com=net.commit(noise, b"o"), second=b"") if first else dict(dealers=[1], coms=[net.commit(noise, b"o")], offsets=[noise * 0]) for _ in P]
    out = dict(first=first, rho=A[0].store["outputs"][w.h]["out"]["rho"], t=A[0].store["outputs"][w.h]["out"]["t"], parties=P, digests=[cover(net, v) for v in vals])
    com = net.commit(noise, b"o")
    w.all += Z
    [z.list.extend(A[0].list) for z in Z]
    w.tip = block(None, 0, (committee(A), committee(B), H("output", out)))
    name, ms = w.see(w.tip), []
    for j, z in enumerate(Z[:len(P)], 1):
        post = dict(vals=vals[j - 1], com=com, proof=None if first else net.prove(follows, (com, vals[j - 1]), (noise, b"o", [(noise, b"o")])))
        z.store["outputs"], z.lie = {H("output", out): dict(out=out, number=1, share=noise, opening=b"o", post=post)}, dict(place=j)
        signer = P[j - 1] if how == "unsigned" else z.vk
        z.deal(name=name)
        d = z.mem["deal", name]
        d["masks"] = [mask(net, k, name, signer, vk) for k, vk in zip(d["keys"], d["new"])]
        ms.append(z.message(name=name, acks=[]) | dict(signer=signer))
    if how == "vote":      # the rule of the false chain gives the cheaters' list, voters form the output, and a last block names it
        net.schedule.update({0: P, 3: committee(w.K[2])})
        w.grow(ms)
        Z[0].list.append(P)
        names = committee(B), committee(w.K[2]), Z[0].read(name=name)
        w.votes(A, names)
        last = digest(w.grow(names=names)[0])
        [m.erase(last=last) for m in A]
        return w.lost()
    w.close(name, ms, B, w.K[2])
    return w.false()


def short(net, N, how):
    """The messages that count come from cheaters only, by a count from outside or by repeats."""
    w = Scene(net, N)
    name = digest(w.tip)
    ms = w.messages(name, bad(w.K[0]), w.K[1])
    w.close(name, ms * (N if how == "repeat" else 1), w.K[1], w.K[2], **(dict(count=lambda m: len(ms)) if how == "count" else {}))
    return w.false()


def inside(net, N):
    """A listed committee of seven is the set of the key generation among ten. Without the word first nobody can read its messages."""
    net.M = b""
    w = Scene.__new__(Scene)
    ten = machines(net, 10, {2, 3, 4}, Node, "a")
    S = [ten[i] for i in (0, 2, 3, 4, 5, 6, 8)]
    w.net, w.K = net, [ten, machines(net, 4, {2}, Node, "b"), S]
    w.all = ten + w.K[1]
    for m in w.all:
        m.list = [committee(K) for K in w.K]
    w.h, w.key = w.launch(S)
    w.tip = block(None, 0, (committee(ten), committee(w.K[1]), w.h))
    name = w.see(w.tip)
    w.close(name, w.messages(name, S, w.K[1]), w.K[1], S)
    return w.false() or not any(m.store.get("outputs") for m in w.K[1])


def twice(net, N):
    """A newcomer stops after its post and posts again, beside f revealed shares."""
    w = Scene(net, N)
    name, B = digest(w.tip), w.K[1]
    x = good(B)[-1]
    w.grow(w.messages(name, w.K[0], B, lambda d: places(B, good(B)[:faults(B)])))
    hs = [m.read(name=name) for m in B]
    x.post(output=hs[0], pause=True), x.restart(), x.post(output=hs[0])
    [m.post(output=hs[0]) for m in bad(B)]
    return w.shows()


def erased(net, N, how):
    """A last block on a tree names a hash of nothing, or an output that the holders had formed before their own, in a committee that reshares to itself."""
    w = Scene(net, N)
    if how == "older":
        w.K = w.K[:1] * 3
        w.tip = block(None, 0, (committee(w.K[0]), committee(w.K[0]), w.h))
        w.see(w.tip), net.schedule.update({2: committee(w.K[0])})
    name = w.move(0)
    old = w.tip["names"][2]
    if how == "older":
        w.move(1)
    w.grow()
    last = digest(w.grow(names=(committee(w.K[2]), committee(w.K[0]), old if how == "older" else b"nothing"))[0])
    [m.erase(last=last) for m in w.all]
    return w.lost()


def passed(net, N, goal="read"):
    """On one true chain the message that completes an output stands in the last block, so the next epoch moves the key from the output before. Its holders only vote there.
    One of them is read after the move, beside f revealed shares."""
    w = Scene(net, N)
    (A, B, C), name, cut = w.K, digest(w.tip), quorum(w.K[0]) - 1
    net.schedule.update({3: committee(C), 4: committee(A)})
    ms = w.messages(name, A, B, lambda d: places(B, good(B)[:faults(B)]))
    w.grow(ms[:cut])
    if not w.votes(A, (committee(B), committee(C), w.h), ms[cut:]):
        return False
    last = digest(w.grow(ms[cut:], (committee(B), committee(C), w.h))[0])
    h = next(x for x in [m.read(name=name) for m in w.all] if x)
    posts = [m.post(output=h) for m in B]
    [m.erase(last=last) for m in w.all]
    last = w.close(last, w.messages(last, A, C), C, A)
    if goal == "read":
        return all(posts) and w.voted and w.shows(good(B)[-1])
    return all(posts) and w.voted and all(m.use(name=last) for m in C) and not any(m.store["outputs"] for m in good(A + B)) and not (w.false() or w.lost() or w.shows())


def cut(net, N, epochs, goal="read", restart=False):
    """An honest newcomer acknowledges all pair keys and is cut off for this many epochs, whose messages nodes prune. It follows the next epoch, may restart before its last block, and is read after it beside f revealed shares."""
    w = Scene(net, N, 4)
    B, name = w.K[1], digest(w.tip)
    y = good(B)[-1]
    ms = w.messages(name, w.K[0], B, lambda d: places(B, good(B)[:faults(B)]))
    w.all.remove(y)
    w.close(name, ms, B, w.K[2])
    [w.move(i, order=lambda K: [m for m in K if m is not y]) for i in range(1, epochs)]
    y.see(*[w.all[0].blocks[d] for d in reversed(w.all[0].path(w.all[0].tip))])
    w.all.append(y)
    last = w.move(epochs, pause=[y] * restart)
    return w.voted and (w.shows(y) if goal == "read" else all(m.use(name=last) for m in w.K[epochs + 1]) and not (w.false() or w.lost() or w.shows()))


def missed(net, N, first, epochs=1, more=False, how="path"):
    """An honest newcomer is cut off with no key for this many epochs, whose messages nodes prune, and follows the next one. Then a dealer of its epoch, which was cut off too, deals to it, posts and erases.
    The newcomer is read at once, or with more after one more move. With "name" it starts at the name of the next epoch and gets older headers later. With "empty" its epoch leaves no output, and the old committee deals again."""
    w = Scene(net, N, 4, first=first, revealed=0 if first else (N - 1) // 3)
    w.K.append(w.K[0])
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    held = [m for m in A if m.store.get("outputs")]
    d, y = good(held)[-1], good(B)[-1]
    d.deal(name=name)
    acks = w.acks(name, d, B, places(B, good(B)[:faults(B)] + [y]))
    w.all.remove(y), w.all.remove(d)
    rest = [m for m in held if m is not d]
    w.close(name, w.messages(name, rest, B, lambda _: places(B, [y])) if how != "empty" else [], B, w.K[2])
    [w.move(i, order=lambda K: [m for m in K if m is not y]) for i in range(1, epochs)]
    sync = lambda m: (m.see(*[w.all[0].blocks[x] for x in reversed(w.all[0].path(w.all[0].tip))]), w.all.append(m))
    sync(y) if how != "name" else (y.see(w.tip), w.all.append(y))
    last = w.move(epochs) if how != "empty" else w.close(digest(w.tip), w.messages(digest(w.tip), rest, w.K[2]), w.K[2], w.K[3])
    y.blocks.update(w.all[0].blocks)
    if k := y.key(name=name, dealer=d.vk):
        acks.append((B.index(y) + 1, y.vk, y.ack(name=name, **d.send(name=name, to=y.vk, **k))))
    d.message(name=name, acks=acks)
    sync(d), [d.read(name=x) for x in reversed(d.path(d.tip)) if d.blocks[x]["names"] and x != last], d.erase(last=last)
    more and w.move(epochs + 1)
    return w.voted and not w.shows(d) and w.shows(y)


def late(net, N, old=False):
    """One honest machine is read after it has erased its share, beside f revealed shares. With old, f shares of the output before were revealed too."""
    w = Scene(net, N, revealed=(N - 1) // 3 * old)
    B = w.K[1]
    w.move(0, lambda d: places(B, good(B)[:faults(B)])), w.move(1)
    return w.shows(good(B)[-1])


def returned(net, N):
    """As in late, but the committee gets the key a second time before one of its machines is read."""
    w = Scene(net, N)
    B = w.K[1]
    w.K.append(B)
    w.move(0, lambda d: places(B, good(B)[:faults(B)])), w.move(1), w.move(2)
    return w.shows(good(B)[-1])


def tardy(net, N, first, restart=False):
    """One honest dealer is delayed until all posts are stored. One honest newcomer is read in the next epoch, where its own share shows nothing."""
    w = Scene(net, N, first=first, revealed=0 if first else (N - 1) // 3)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    held = [m for m in A if m.store.get("outputs")]
    d = good(held)[-1]
    w.grow(w.messages(name, [m for m in held if m is not d], B))
    h = next(x for x in [m.read(name=name) for m in w.all] if x)
    [m.post(output=h) for m in B]
    [m.restart() for m in good(B) if restart]
    w.messages(name, [d], B, lambda _: places(B, good(B)[:faults(B)]))
    last = digest(w.grow(names=(committee(B), committee(w.K[2]), h))[0])
    [m.erase(last=last) for m in w.all]
    return w.shows(good(B)[-1])


def rekeyed(net, N, first):
    """The message of one honest dealer comes after those that count. A newcomer is asked for a new encryption key after its post, and is read in the next epoch."""
    w = Scene(net, N, first=first, revealed=0 if first else (N - 1) // 3)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    held = [m for m in A if m.store.get("outputs")]
    d, x = good(held)[-1], good(B)[-1]
    d.deal(name=name)
    own = d.message(name=name, acks=w.acks(name, d, B, places(B, good(B)[:faults(B)])))
    w.grow(w.messages(name, [m for m in held if m is not d], B) + [own])
    h = next(v for v in [m.read(name=name) for m in w.all] if v)
    [m.post(output=h) for m in B]
    if k := x.key(name=name, dealer=d.vk):
        d.send(name=name, to=x.vk, **k)
    last = digest(w.grow(names=(committee(B), committee(w.K[2]), h))[0])
    [m.erase(last=last) for m in w.all]
    return w.shows(x)


def serving(net, N, first, how):
    """An honest dealer reveals f keys, and another newcomer is read while it serves. With "coins" the message of this dealer counts, so the post of the newcomer reads its mask.
    With "key" it comes too late, the committee reshares to itself, and the dealer gets the key that the newcomer has signed for this next epoch."""
    w = Scene(net, N, first=first, revealed=0 if first else (N - 1) // 3)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    held = [m for m in A if m.store.get("outputs")]
    d, x = good(held)[-1], good(B)[-1]
    d.deal(name=name)
    own = d.message(name=name, acks=w.acks(name, d, B, places(B, good(B)[:faults(B)])))
    rest = w.messages(name, [m for m in held if m is not d], B)
    w.grow([own] + rest if how == "coins" else rest + [own])
    h = next(v for v in [m.read(name=name) for m in w.all] if v)
    [m.post(output=h) for m in B]
    net.schedule[3] = committee(w.K[2] if how == "coins" else B)
    names = committee(B), net.schedule[3], h
    if not w.votes(A, names):
        return False
    last = digest(w.grow(names=names)[0])
    if how == "key" and (k := x.key(name=last, dealer=d.vk)):
        d.send(name=name, to=x.vk, **k)
    [m.erase(last=last) for m in w.all]
    return w.shows(x)


def again(net, N, how):
    """One honest newcomer restarts after it has signed its key, or after it has stored the pair key, beside silent cheaters. It gives True if the move ends well."""
    w = Scene(net, N)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    x, d = good(B)[0], good(A)[0]
    d.deal(name=name)
    k = x.key(name=name, dealer=d.vk)
    if how == "key":
        x.restart()
    x.ack(name=name, **d.send(name=name, to=x.vk, **k))      # this acknowledgement is refused, or lost with the process
    x.restart()
    ms = [d.message(name=name, acks=w.acks(name, d, B, places(B, bad(B))))] + w.messages(name, good(A)[1:], B, lambda _: places(B, bad(B)))
    last = w.close(name, [m for m in ms if m], B, w.K[2])
    return w.voted and all(m.use(name=last) for m in good(B)) and not (w.false() or w.lost() or w.shows())


def stuck(net, N, how): return not again(net, N, how)


def resent(net, N):
    """A dealer is asked twice on one encryption key."""
    w = Scene(net, N)
    name, B = digest(w.tip), w.K[1]
    for d in good(w.K[0]):
        d.deal(name=name), w.acks(name, d, B)
    w.close(name, [m for d in good(w.K[0]) if (m := d.message(name=name, acks=w.acks(name, d, B)))], B, w.K[2])
    return w.false() or w.lost() or w.shows()


def misnamed(net, N, how):
    """On one true chain a cheating leader proposes the last block. It is final on T votes, and else the block of an honest leader is."""
    w = Scene(net, N)
    A, B, C = w.K
    name = digest(w.tip)
    w.grow(w.messages(name, A, B))
    h = next(x for x in [m.read(name=name) for m in w.all] if x)
    [m.post(output=h) for m in B]
    true = committee(B), committee(C), h
    false = dict(committee=(committee(C), committee(C), h), newcomers=(committee(B), committee(machines(net, N, (), Node, "z")), h), output=(committee(B), committee(C), w.h))[how]
    net.schedule[3] = committee(C)
    last = digest(w.grow(names=false if w.votes(A, false) else true)[0])
    return not any(m.use(name=last) for m in good(w.all))


def retired(net, N):
    """On one true chain a cheating leader names the listed committee that leaves as newcomers. Its honest members have stopped."""
    w = Scene(net, N)
    A, B, C = w.K
    name = digest(w.tip)
    w.grow(w.messages(name, A, B))
    h = next(x for x in [m.read(name=name) for m in w.all] if x)
    [m.post(output=h) for m in B]
    net.schedule[3] = committee(C)
    new = A if w.votes(A, (committee(B), committee(A), h)) else C
    name = digest(w.grow(names=(committee(B), committee(new), h))[0])
    [m.erase(last=name) for m in w.all]
    last = w.close(name, w.messages(name, B, new, lambda d: places(A, good(A)) if new is A else ()), new, C if new is A else A)
    return not any(m.use(name=last) for m in good(w.all))


def unlisted(net, N):
    """One honest operator has not yet listed the next newcomers, beside silent cheaters. The true last block lacks T votes."""
    w = Scene(net, N)
    A, B, C = w.K
    good(A)[0].list, name, net.schedule[3] = [committee(A), committee(B)], digest(w.tip), committee(C)
    w.grow(w.messages(name, good(A), B))
    h = next(x for x in [m.read(name=name) for m in w.all] if x)
    return not w.votes(A, (committee(B), committee(C), h), who=good(A))


def piled(net, N, how):
    """A committee reshares to itself four times, and cheating leaders name the oldest output where voters let them. With last, the message that completes an output stands in the last block."""
    w = Scene(net, N, 2)
    A = w.K[0]
    K, done = committee(A), [w.h]
    net.schedule.update({e: K for e in range(1, 8)})
    w.tip = block(None, 0, (K, K, w.h))
    name = w.see(w.tip)
    for _ in range(4):
        ms = w.messages(name, A, A)
        cut = quorum(A) - 1 if how == "last" else N
        w.grow(ms[:cut])
        done += [x for x in [A[0].read(name=name)] if x]
        last = digest(w.grow(ms[cut:], (K, K, w.h if w.votes(A, (K, K, w.h), ms[cut:]) else done[-1]))[0])
        h = next(x for x in [m.read(name=name) for m in A] if x)
        done.append(h), [m.post(output=h) for m in A], [m.erase(last=last) for m in A]
        name = last
    return len(good(A)[0].store["outputs"]) > 2


def empty(net, N, first):
    """An epoch completes no output, its last block is as voters ask, and the next epoch moves the key."""
    w = Scene(net, N, first=first)
    A, B, C = w.K
    name = w.close(digest(w.tip), [], B, C)
    ok = w.voted
    last = w.close(name, w.messages(name, A, C), C, A)
    return ok and w.voted and all(m.use(name=last) for m in C) and not (w.false() or w.lost() or w.shows())


def once(net, N, how):
    """An honest dealer restarts after it has sent, or a signed key comes before it has dealt, beside silent cheaters. It gives True if the move ends well."""
    w = Scene(net, N)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    d, x, skip = good(A)[0], good(B)[0], places(B, bad(B))
    if how == "restart":
        d.deal(name=name), w.acks(name, d, B, skip), d.restart()
    else:
        d.send(name=name, to=x.vk, **x.key(name=name, dealer=d.vk))
    last = w.close(name, w.messages(name, good(A), B, lambda _: skip), B, w.K[2])
    return w.voted and all(m.use(name=last) for m in good(B)) and not (w.false() or w.lost() or w.shows())


def unsent(net, N, how): return not once(net, N, how)


def paused(net, N, first):
    """A newcomer stops right after its post, with a key of a dealer outside the combined ones. It is read in the next epoch."""
    w = Scene(net, N, first=first, revealed=0 if first else (N - 1) // 3)
    A, B, name = w.K[0], w.K[1], digest(w.tip)
    held = [m for m in A if m.store.get("outputs")]
    d, x = good(held)[-1], good(B)[-1]
    d.deal(name=name)
    acks = w.acks(name, d, B, places(B, good(B)[:faults(B)]))
    w.grow(w.messages(name, [m for m in held if m is not d], B))
    h = next(v for v in [m.read(name=name) for m in w.all] if v)
    [m.post(output=h, pause=m is x) for m in B]
    x.restart(), d.message(name=name, acks=acks)
    last = digest(w.grow(names=(committee(B), committee(w.K[2]), h))[0])
    [m.erase(last=last) for m in w.all]
    return w.shows(x)


def flood(net, N):
    """A cheater has one newcomer store a key for each of many dealings."""
    w = Scene(net, N)
    name, c, x = digest(w.tip), bad(w.K[0])[0], good(w.K[1])[0]
    for _ in range(FEW + 2):
        c.deal(name=name), w.acks(name, c, w.K[1])
    return len(x.store["keys"]) > FEW


def crowd(net, N):
    """Strangers deal, one after another. True if a newcomer stores more keys than all listed members could give it."""
    w = Scene(net, N)
    name, B = digest(w.tip), w.K[1]
    x, cap = good(B)[0], FEW * len(w.all)
    for z in machines(net, cap + 1, range(1, cap + 2), Node, "z"):
        z.blocks, z.store["outputs"] = dict(bad(w.K[1])[0].blocks), bad(w.K[0])[0].store["outputs"]
        z.deal(name=name), w.acks(name, z, B, places(B, [m for m in B if m is not x]))
    return len(x.store.get("keys", {})) > cap


def newer(net, N):
    """A committee reshares to itself, and the message that completes the output stands in the last block. So members store the output in force and a newer one.
    Dealers are asked on the newer one, beside silent cheaters. True if no output forms, also after a restart."""
    w = Scene(net, N, 2)
    A = w.K[0]
    K, cut, skip = committee(A), quorum(A) - 1, places(A, bad(A))
    net.schedule.update({e: K for e in range(1, 8)})
    w.tip = block(None, 0, (K, K, w.h))
    name = w.see(w.tip)
    ms = w.messages(name, A, A)
    w.grow(ms[:cut])
    if not w.votes(A, (K, K, w.h), ms[cut:]):
        return False
    last = digest(w.grow(ms[cut:], (K, K, w.h))[0])
    h = next(x for x in [m.read(name=name) for m in A] if x)
    [m.post(output=h) for m in A], [m.erase(last=last) for m in A]
    ms = [d.deal(name=last, output=h) and d.message(name=last, acks=w.acks(last, d, A, skip)) for d in good(A)]
    [d.restart() for d in good(A)]
    ms += [d.deal(name=last) for d in good(A)]      # the stored message comes again
    w.grow([m for m in ms if isinstance(m, dict)])
    return not any([m.read(name=last) for m in good(A)])


def shared(net, N):
    """A move for which we expect nothing: a pair key is used for two newcomers."""
    w = Scene(net, N)
    name, B, c = digest(w.tip), w.K[1], bad(w.K[0])[0]
    ms = w.messages(name, w.K[0], B, lambda d: places(B, good(B)[:faults(B)]))
    c.lie = dict(keys=[c.fresh()] * N)
    w.close(name, w.messages(name, [c], B) + ms, B, w.K[2])
    return w.false() or w.lost() or w.shows()


def both(play, *a, **k): return [lambda net, N=N: play(net, N, *a, **k) for N in (4, 7)]
def seven(play, *a): return [lambda net: play(net, 7, *a)]


TABLE = (
    ("listed", "newcomers stand on the list: the key goes to strangers", both(strangers)),
    ("order", "lists in their order: the key step shows the key", both(turned)),
    ("own messages", "messages are read in blocks of the own node: the key is lost", both(elsewhere)),
    ("own blocks, own messages", "these blocks, names and last blocks come from the own node: the same", both(aside)),
    ("own blocks", "names come from the own node: the store grows", both(invented)),
    ("key signed", "the newcomer signs its encryption key: the key shows", both(listen, "swap")),
    ("key dealer", "this signature names the dealer: the same", both(listen, "dealer")),
    ("key apart", "one encryption key for each dealer: the same", both(listen, "apart")),
    ("box signed", "the signature of the dealer before a decryption: the same", both(listen, "unsigned")),
    ("acks", "T' acknowledgements before the message: the same", both(reveals, "few")),
    ("distinct acks", "of distinct newcomers: the same", both(reveals, "repeat")),
    ("one message, polynomial once", "no stored message for the epoch, and one message for a polynomial: the same", both(reveals, "second")),
    ("each epoch, polynomial once", "a stored message for each epoch, and one message for a polynomial: the same", both(reveals, "slot")),
    ("store message, fresh dealing", "a stored message and a polynomial in one process: the same, after a restart", both(reveals, "restart")),
    ("key gives", "a pair key gives the commitment: the key is lost", both(lying, "junk", "lost")),
    ("key shown", "a revealed key gives the commitment: the same", both(lying, "shown", "lost")),
    ("ack epoch", "an acknowledgement names the epoch: the same", both(unheld, "epoch")),
    ("ack dealer", "it names the dealer: the same", seven(unheld, "dealer")),
    ("ack digest", "it names the commitment: the same", both(unheld, "digest")),
    ("ack place", "it is signed at its place: the same", both(unheld, "place")),
    ("ack own digest", "a dealer counts it on the digest for this place: no output forms", both(other_place)),
    ("ack own place", "and from the newcomer at this place: the same", both(other_place, True) + both(other_place, "after")),
    ("ack signed", "it is signed: the key is lost", both(unheld, "none")),
    ("keep each", "each acknowledged key is kept: the same", both(unheld, "slot")),
    ("store key", "a key is stored before its acknowledgement: the same", both(forgot, "restart")),
    ("drop keys", "pair keys go on no word from outside: the same", both(forgot, "word")),
    ("send again", "a dealer sends on each new key: no output forms after one restart", both(stuck, "key")),
    ("ack again", "a stored digest is acknowledged again: the same", both(stuck, "stored")),
    ("key again", "a signed encryption key goes again: the same, also by a delay alone", both(unsent, "restart") + both(unsent, "early")),
    ("key in memory", "the key pair lives in one process, and a new process draws another: the same, after one restart", both(stuck, "stored")),
    ("deal in force", "a dealer deals the output in force: no output forms in this epoch, also after a restart", both(newer)),
    ("few", "a few keys for a dealer and epoch: the store grows", both(flood)),
    ("dealer listed", "a dealer is listed: the same", both(crowd)),
    ("message epoch", "a message counts in its epoch: the key is lost", both(replayed)),
    ("first block", "all read from the first block: the same", both(apart)),
    ("force of the name", "the hash in force comes from the name of the message's epoch: the same", both(behind)),
    ("in force", "the output gives the hash in force: a false share is stored", both(lying, "output", "false")),
    ("parties listed", "its parties are a listed committee: the same", both(planted, "list")),
    ("first set", "or T members of the first one: the same", both(planted, "first")),
    ("signer party", "the signer is a party of the output: the same", both(planted, "outsider")),
    ("message signed", "the message is signed: the same", both(planted, "unsigned")),
    ("says first", "an output says whether it is the first: no output forms", [lambda net: inside(net, 10)]),
    ("count", "the count of messages is formed: a false share is stored", both(short, "count")),
    ("distinct dealers", "of distinct dealers: the same", both(short, "repeat")),
    ("post digest", "values give the digest: the same", both(lying, "values", "false") + both(lying, "values", "false", True)),
    ("post proof", "the commitment follows from the values: the same", both(lying, "commitment", "false") + both(lying, "commitment", "false", True)),
    ("first commitment", "in the first output it is the first of the two: the same", both(lying, "second", "false", True)),
    ("first digest", "the first digest covers shift and commitments: the same", both(lying, "values", "false", True)),
    ("dealing proof", "the proof of the dealer: the same", both(lying, "offset", "false")),
    ("degree", "its degree is formed: the same", both(lying, "long", "false")),
    ("digest positions", "the digest covers the positions of dealers: the same", both(covered, "dealers")),
    ("digest commitments", "it covers the commitments: the same", both(covered, "coms")),
    ("digest offsets", "it covers the offsets: the same", both(covered, "offsets")),
    ("one post, fresh coins, statement in coins, drop with post", "one post, fresh coins for its proof, the statement in coins from a seed and the drop in the same act: the key shows", both(twice)),
    ("erase formed", "erasure on an output that the party formed: the key is lost", both(erased, "nothing")),
    ("erase later", "from an epoch of a higher number: the same", both(erased, "older")),
    ("holders read", "each party that stores a share reads: one late read gives the key, from an output that was passed over", both(passed)),
    ("holders of keys read", "so does each party that stores a pair key: the same, from keys for an epoch that it missed", both(cut, 2)),
    ("drop on a later output", "pair keys go once a later output is named: the same", both(cut, 1) + both(cut, 2)),
    ("drop with no key", "this drop is also stored for an epoch of which it holds no key: the same, from a delayed dealer", both(missed, True) + both(missed, False) + both(missed, True, how="name") + both(missed, False, how="name")),
    ("formed in store", "a reader stores the output that it formed, also with no share: the same, after a restart", both(cut, 1, "read", True) + both(cut, 2, "read", True)),
    ("keys go", "pair keys go at the drop: one late read gives the key", both(late, True)),
    ("decryption keys go", "decryption keys go with them: the same", both(late, True)),
    ("keys go, keys erased", "pair keys go at the drop, and with the share: the same, with no old share revealed", both(late)),
    ("decryption keys go, decryption keys erased", "decryption keys go at the drop, and with the share: the same", both(late)),
    ("fresh coins, seed erased", "a post takes fresh coins, and the seed for proofs goes with the share: the same", both(late)),
    ("key after drop", "no key after a drop: the same", both(rekeyed, True) + both(rekeyed, False)),
    ("key after drop, ack after drop", "no key and no acknowledgement after a drop: the same, from a dealer that has no message yet", both(tardy, True) + both(tardy, False)),
    ("store drop", "the drop is stored: the same, after a restart", both(tardy, True, True) + both(tardy, False, True)),
    ("drop with post", "post and drop are one act: the same", both(paused, True) + both(paused, False)),
    ("fresh coins", "a post takes fresh coins: the same, from a read of a member that serves", both(serving, True, "coins") + both(serving, False, "coins")),
    ("key epoch", "the signature on an encryption key names the epoch: the same", both(serving, True, "key") + both(serving, False, "key")),
    ("vote committee", "voters test the committee of a last block: no key step for an epoch", both(misnamed, "committee")),
    ("vote newcomers", "they take its newcomers from the rule of the chain: the same", both(retired) + both(misnamed, "newcomers")),
    ("vote output", "they test its output: the same; stored outputs pile up", both(misnamed, "output") + both(piled, "named")),
    ("vote older epochs", "it is the newest of all blocks below: stored outputs pile up", both(piled, "last")),
    ("vote reads no list", "a vote reads no list: the true last block lacks T votes", both(unlisted)),
    ("vote apart", "what a voter forms counts for no other step: the key is lost", both(planted, "vote")),
)
IDLE = (
    ("keys erased", "the erasure of pair keys with the share", both(late) + both(late, True)), ("decryption keys erased", "the erasure of decryption keys with the share", both(late) + both(late, True)),
    ("fresh coins", "fresh coins alone, on a second post or a read after the erasure", both(late) + both(twice) + both(returned)), ("seed erased", "the erasure of the seed alone", both(late)),
    ("labels", "names in the labels of a pair key", both(shared) + both(unheld, "epoch") + seven(unheld, "dealer")),
    ("one post, statement in coins, drop with post", "one post, the statement in coins and one act, beside fresh coins", both(twice)),
    ("one post, fresh coins, drop with post", "one post, fresh coins and one act, beside the statement in coins", both(twice)), ("key once", "one ciphertext for an encryption key", both(resent)),
    ("ack after drop", "the bar on acknowledgements after a drop alone", both(tardy, True) + both(rekeyed, True)),
    ("store message", "the stored message alone", both(reveals, "restart")), ("fresh dealing", "the fresh polynomial alone", both(reveals, "restart")),
    ("one message", "the test for a stored message alone", both(reveals, "second")), ("each epoch", "a stored message for each epoch alone", both(reveals, "slot")),
    ("polynomial once", "one message for a polynomial alone", both(reveals, "second") + both(reveals, "slot")),
    ("contexts", "contexts in a resharing, whose strings differ in length", both(unheld, "digest") + both(listen, "swap")),
)
HONEST = [honest(N, first, lies) for N in (4, 7) for first in (True, False) for lies in ({}, dict(offset=1), dict(long=1), dict(shift=1), dict(junk=bytes(32)), dict(ct=bytes(64)))] + [refresh(4), refresh(7)] + both(again, "key") + both(again, "stored") + both(once, "restart") + both(once, "early") + both(empty, True) + both(empty, False) + both(behind, "end") + both(passed, "end") + both(cut, 1, "end") + both(cut, 2, "end", True)

if __name__ == "__main__":
    for a, want, text in (((2,), 4, "one read of a newcomer that missed two epochs gives the key under all rules"), ((1, False, "empty"), 4, "the same after one epoch that left no output"), ((2, True), 0, "the first read after one more move")):
        got = sum(bool(p(Coins(i))) for i, p in enumerate(both(missed, True, *a) + both(missed, False, *a)))
        print("Limit: %s: %d of 4" % (text, got))
        assert got == want
    main([("Table C", TABLE, IDLE, HONEST)], Coins)
