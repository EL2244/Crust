"""The network and the judge of second_nunatak_inputs.py. The judge reads the log and counts as Theorem 10.2 does."""
import _nunatak_refresh_net as base
import _nunatak_refresh_plays as refresh
from _nunatak_refresh_net import batch, only, shifted, sign, signs
from _second_nunatak import *


class Key(base.Key):
    """A generation or an import. pairs(i, list) changes the list that place i is told. copy makes a false sharing under the public key of another key.
    late holds numbers whose last delivery waits. relay maps a corrupt number to a machine and place on another list, which runs in its stead. at names places that exist."""

    def __init__(k, net, hosts, job="generation", pairs=None, copy=None, late=(), relay=None, at=None):
        k.net, k.hosts, k.order, k.job, K = net, list(hosts), 0, job, [net.rng.bytes(32) for _ in range(3)]
        k.key = tuple(Lin(7) for _ in range(C)) if copy else tuple(net.secret(C))
        k.pk, k.t0 = (copy.pk, copy.t0) if copy else (net.rng.bytes(32), net.rng.bytes(32))
        k.tr, s = H("tr", k.pk), [tuple(net.stream(K[J], C, "piece")) for J in range(3)]
        net.tell(k.pk, k.t0, *(K if copy else ()))
        if not copy and job == "generation":
            k.open = net.show([x - y - w + u for x, y, w, u in zip(k.key, *s)])
        copy or net.keys.append(k)
        s[2] = tuple(x - y - w for x, y, w in zip(k.key, *s[:2]))
        salt = [net.F(K[J], "salt") for J in range(3)]
        k.parts = [dict(num=i, pk=k.pk, t0=k.t0, hash=seal(salt[i], s[i]), **{f: {J: x[J] for J in others(i)} for f, x in (("K", K), ("salt", salt), ("s", s))}) for i in range(3)]
        if not at:
            born = [h.born(job=job)[0] for h in hosts]
            at, true = [b["vk"] for b in born], [(b["vk"], b["gvk"]) for b in born]
            [h.lists(at=a, pairs=pairs(i, true) if pairs else true) for i, (h, a) in enumerate(zip(hosts, at))]
        k.first, k.at, k.runs = list(at), list(at), [(relay or {}).get(i) or (hosts[i], at[i]) for i in range(3)]
        k.descs = [h.disk["places"][a]["desc"] for h, a in zip(hosts, at)]
        k.desc, said = k.descs[0], [h.hello(at=a, job=job) for h, a in k.runs]
        k.ok = all(said) and all(k.descs)
        if k.ok:
            k.dh, k.strings = dsc(k.desc), tuple(x[0]["x"] for x in said)
            k.sid = H("sid", job == "generation", k.strings)
            k.sigs = [h.bind(at=a, strings=k.strings)[0]["sig"] for h, a in k.runs]
            k.ok = all([k.deliver(i) for i in range(3) if i not in late])

    def deliver(k, i):
        """The last delivery. A corrupt line signs the digest that the receiver formed."""
        h, a = k.runs[i]
        if a not in h.disk["places"]:
            return False
        d, sigs = h.disk["places"][a]["desc"], list(k.sigs)
        for j in others(i):
            sk = k.net.sks[links(d)[j]]
            if sk in k.net.close():
                sigs[j] = k.net.sign(sk, "bound", j, h.digest(d, k.job, k.strings))
        out = h.finish(at=a, strings=k.strings, sigs=sigs, share=k.parts[i])
        if out:
            k.at[i] = out[0]["at"]
        return bool(out)

    # The judge.
    def lines(k, dh, opened=False):
        d, n = k.net.descs[dh], k.net
        return {i for i, a in enumerate(links(d)) if i >= len(gates(d)) or n.drawn.get(a) != gates(d)[i] or (n.seen.get(a) if opened else a in n.seen)}

    def tree(k, first):
        """The committees of the key, each with its source, and the targets that a holder approved."""
        n, up, held, asked, more = k.net, {first: None}, {(first, k.sid)}, set(), True
        while more:
            more = False
            for D, sid in list(held):
                ks = links(n.descs[D])
                for dh in {h for a, x, h in n.approved if x == sid and a in ks}:
                    asked.add(dh)
                    if dh not in up and len({ks.index(a) for a, x, h in n.approved if (x, h) == (sid, dh) and a in ks} | k.lines(D)) >= 2:
                        up[dh], more = D, True
            new = {(dh, sid) for _, dh, sid in n.stores if up.get(dh)} - held
            held, more = held | new, more or bool(new)
        return up, asked

    def fit(k):
        """The trees in which the budget holds, from lists on which a place that is not exposed kept the key."""
        n, out = k.net, []
        for first in {dh for a, dh, sid in n.stores if sid == k.sid and links(n.descs[dh]).index(a) not in k.lines(dh)}:
            up, asked = k.tree(first)
            if all(len(k.lines(D).union(*[k.lines(x, True) for x in up if up[x] == D])) <= 1 for D in up):
                out.append((up, asked))
        return out

    def agreed(k, dh): return hasattr(k, "sid") and any(dh in up for up, _ in k.fit())

    def early(k):
        """A clean place joined a run on a committee of the key before the move was agreed."""
        n = k.net
        return any(not was[n.keys.index(k)] and (dh in asked or n.descs[dh]["source"] in up) for up, asked in k.fit() for dh, was in n.joins if len(was) > n.keys.index(k))

    def forged(k, msg):
        """No clean machine gave a word on this message for a committee of the key."""
        return any(not any(m == msg and dh in up and (sid == k.sid or up[dh]) for m, dh, sid, _ in k.net.words) for up, _ in k.fit())

    def win(k, worked):
        k.net.outside = bool(worked) and not k.fit()
        return bool(worked) and bool(k.fit())


class Move(base.Move):
    def __init__(m, src, order, v=None, hosts=None, keys=None, told=None, skip=(), gate=None, source=None, **data):
        """gate changes the list of gate keys, and source is the description whose hash the target holds."""
        m.K = src.K if isinstance(src, Move) else src
        m.net, m.hosts, m.order, m.v, m.sid, m.q, m.from_ = src.net, list(hosts or src.hosts), order, v, None, [], source or src.desc
        m.data = dict(tr=m.K.tr, src=src.sid, srcorder=src.order, v=v, machines=tuple(h.name for h in m.hosts), deadline=100, cap=3, order=order) | data
        born = [h.birth(**m.data) for h in m.hosts]
        m.ok = all(born)
        if m.ok:
            m.at, g = [b[0]["vk"] for b in born], [b[0]["gvk"] for b in born]
            m.desc = m.data | dict(kind="move", keys=tuple(keys(m.at) if keys else m.at), gates=tuple(gate(g) if gate else g), source=dsc(m.from_)) | (told or {})
            m.dh = dsc(m.desc)
            m.ok = None not in [m.take(i) for i in range(3) if i not in skip]

    def take(m, i): return m.hosts[i].take(at=m.at[i], desc=m.desc)
    def said(m): return {x["frm"]: x["sig"] for x in m.net.box if x["kind"] == "approval" and x["dh"] == m.dh}

    def begin(m, no, who=None):
        """m.forge(i) gives the fields of the gate that the adversary sends to number i."""
        m.who, m.q = [(who or {}).get(i) or (m.hosts[i], m.at[i]) for i in range(3)], []
        [h.give(at=a) for h, a in m.who]
        got = m.said()
        for i, (h, a) in enumerate(m.who):
            sigs = [(j, got[j]) for j in others(i) if j in got and j != m.v]
            f = dict(sigs=sigs, src=m.from_) if i == m.v else dict(sigs=sigs[:1])
            m.q += h.start(at=a, run=no, **f | (getattr(m, "forge", None) or (lambda i: {}))(i)) or []


count = iter(range(10 ** 9))
def host(net, corrupt=False): return Gate(net, "H%d" % next(count), corrupt)
def scene(net, bad=(), **k):
    hosts = [Gate(net, "M%d" % i, i in bad) for i in range(3)]
    return Key(net, hosts, **k), hosts


def fresh(net, K, v, corrupt=False): return [host(net, corrupt) if i == v else h for i, h in enumerate(K.hosts)]


def pose(src, j, known=None):
    """A machine of the adversary that claims number j of a sharing. known holds copies of shares that it has read."""
    K, x = getattr(src, "K", src), host(src.net, True)
    f = lambda name, J, d: next((y[name][J] for y in known or () if J in y[name]), d)
    share = dict(num=j, pk=K.pk, t0=K.t0, hash=next((y["hash"] for y in known or () if y["num"] == j), (H(0), H(1))), s={J: f("s", J, (Lin(0),) * C) for J in others(j)}, K={J: f("K", J, H(2)) for J in others(j)}, salt={J: f("salt", J, H(3)) for J in others(j)})
    x.disk["places"][src.sid] = dict(x.draw(), at=src.sid, tr=K.tr, order=src.order, srcorder=-1, num=j, share=share, sid=src.sid, ack=True, deadline=None, desc=src.desc, dh=dsc(src.desc))
    return x


def rogue(src, order, i, v=None, forge=None, known=None, **k):
    """A target in which number i alone is the machine of a holder."""
    hosts = [src.hosts[j] if j == i else host(src.net, True) if j == v else pose(src, j, known) for j in range(3)]
    m = Move(src, order, v, hosts, **k)
    m.forge = lambda j: forge(m, next(x for x in others(i) if x != v) if v is not None else getattr(m, "peer", others(i)[0])) if forge and j == i else {}
    return m


def signed(m, gk, j): return dict(sigs=[(j, m.net.sign(gk, *m.hosts[0].said(m.dh, j)))])
def usable(net, gvk): return net.sks[gvk] if net.sks.get(gvk) in net.close() else H("unknown")


for mod in (base, refresh):      # the plays of the refresh toy run on these machines
    mod.Host, mod.Key, mod.Move, mod.scene, mod.fresh = Gate, Key, Move, scene, fresh
