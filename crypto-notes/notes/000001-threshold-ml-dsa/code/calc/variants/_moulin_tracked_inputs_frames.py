"""Plays on stores, links and numbers of frames (Tables A and B of specs/moulin-tracked.md)."""
from _moulin_tracked_inputs_more import *


def lost(net, N, T, C, how):
    """True if a verifier takes a key that no honest party can load from its store and from what the verifier hands out, if planted data bar a read back,
    or if a party that lost its store loads from no honest peer."""
    K = Group(net, N, T, C)
    K.generate()
    V, name = Verifier(net, H(K.desc)), K.data["name"]
    if how == "planted":      # false data under the true name come first
        [Signer(K.hosts[j]).write(data=dict(K.data, cts=[(bytes(48), bytes(32), bytes(32))] * N), index=j) for j in K.good]
        return not K.acknowledge()
    if how == "peers":      # each party gets its own true ciphertext beside false ones, and then one party loses its store
        a, none = K.good[0], (bytes(48), bytes(32), bytes(32))
        [Signer(K.hosts[j]).write(data=dict(K.data, cts=[x if i == j else none for i, x in enumerate(K.data["cts"], 1)]), index=j) for j in K.good]
        K.acknowledge(), K.hosts[a].store.clear()
        return V.take(data=K.data, acks=K.acks) and not any(Signer(K.hosts[a]).load(data=K.hosts[j].store[name]["data"], acks=K.acks, index=a) for j in K.good[1:])
    if how == "served":      # the coordinator serves the data for the read back only, and drops them afterwards
        K.acks = [Signer(h).back(name=name, data=K.data, index=j) for j, h in K.hosts.items()]
        K.name(name)
    if how != "served" or not all(K.acks):
        K.acknowledge()
    took, acks = V.take(data=K.data, acks=K.acks), V.hand(name=name)      # only the verifier has been given all acknowledgements
    if how == "alone":
        K.applied(acks or [])
    if how == "again":      # each party has loaded once, and then the verifier is gone
        [Signer(K.hosts[j]).load(data=K.data, acks=K.acks, index=j) for j in K.good]
        acks = None
    if how == "second":      # a second key of the same description is written
        K.generate(), K.acknowledge(), K.name(name)
    def loads(j):
        x = K.hosts[j].store.get(name)
        return x and Signer(K.hosts[j]).load(data=x["data"], acks=acks or x.get("acks", []), index=j)
    return took and not any(loads(j) for j in K.good)


def frames(net, N, T, C, how):
    """The network holds, repeats or echoes frames of reply 2 of a key generation beside an honest coordinator. No party cheats."""
    K, seen = Group(net, N, T), {}
    l = K.lead(False)
    l.stop, l.retry = 4, how in ("again", "late")
    l.down = lambda j, f: seen.setdefault("down", f) if j == 1 and f["n"] == 2 else f
    def up(j, f):
        if j != 1 or "down" not in seen or "done" in seen:
            return f
        if how in ("again", "late") and "held" not in seen:      # the answer is held until the coordinator has sent the reply again
            seen["held"] = f
            return None
        seen["done"] = True
        d = seen["down"]
        return dict(again=lambda: f or seen["held"], late=lambda: f or seen["held"], copy=lambda: l.who[1].take(**d) or f, echo=lambda: d)[how]()
    l.up = up
    K.generate(lambda: l, tries=1)
    return 1 in l.silent if how == "late" else K.framed(l)


def links(net, N, T, C, how):
    """A link key is looked up by the index in another group, a second process gets a link, or a process stops for a reason of its own."""
    K = Group(net, N, T, C)
    l, a, c = K.lead(False), K.good[0], min(C)
    l.stop = 4
    if how == "elsewhere":
        l.links = {j: K.hosts[{a: c, c: a}.get(j, j)].link for j in K.hosts}
    if how in ("second", "exit"):      # the second process exits, on another open seed
        l.second = (a, Signer(K.hosts[a]))
    if how == "halt":
        K.hosts[a].halt = 2
    K.generate(lambda: l, starts=2, tries=1, who=lambda: {j: Signer(K.hosts[c if how == "elsewhere" and j == a else j]) for j in K.hosts})
    return a in l.silent if how == "second" else K.framed(l)


def exits(net, N, T, C, how):
    """A batch of all parties ends beside an honest coordinator. One frame to an honest party is dropped, or its exit comes after the request to exit."""
    K = Group(net, N, T, C).born()
    l, b, held = K.lead(False), K.good[1], []
    if how == "gap":
        l.down = lambda j, f: None if j == b and f["n"] == 3 else f
    else:      # one lie fails the private check on tags at each honest party
        K.lie(tag_rows=lambda x, s: {i: bump(y) if i in K.good else y for i, y in x.items()})
        def up(j, f):
            if j == b and f and "exit" in f["body"]:
                return held.append(f)
            return held[0] if j == b and held else f
        l.up = up
    return not K.batch(l, tuple(K.hosts)) and b in (l.withheld if how == "gap" else l.silent)


def quiet(net, N, T, C, how):
    """A cheater sends a key of a false form under a true digest, or a key that misses its digest, and then nothing. True if it is not identified."""
    K, c = Group(net, N, T, C), max(C)
    K.lie(c, **dict(form=dict(message_2=lambda m, s: dict(m, peer={j: x + b"x" for j, x in m["peer"].items()})), digest={})[how])
    l = K.lead(False)
    def up(j, f):
        if j == c and l.count[j] == 1 and how == "digest":
            b = dict(f["body"], peer={i: bytes(32) for i in f["body"]["peer"]})
            return dict(f, body=b, tag=H(l.link[j], "up", 1, b))
        return None if j == c and l.count[j] > 1 else f
    l.up = up
    return not K.generate(lambda: l, tries=1) and c not in l.named
