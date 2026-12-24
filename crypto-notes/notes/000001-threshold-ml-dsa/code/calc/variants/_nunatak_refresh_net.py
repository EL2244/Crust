"""The network of nunatak_refresh_inputs.py: it carries messages, reads machines and judges the end of a play."""
from _nunatak_refresh import *


class Key:
    """An ideal key generation. As in the real one, pair keys give the first pieces."""

    open = ()

    def __init__(k, net, hosts):
        k.net, k.key, K = net, tuple(net.secret(C)), [net.rng.bytes(32) for _ in range(3)]
        k.pk, k.t0, k.sid, k.hosts, k.order = net.rng.bytes(32), net.rng.bytes(32), net.rng.bytes(32), list(hosts), 0
        k.tr, s = H("tr", k.pk), [tuple(net.stream(K[J], C, "piece")) for J in range(3)]
        k.open = net.show([x - y - w + u for x, y, w, u in zip(k.key, *s)])
        net.tell(k.pk, k.t0)
        s[2] = tuple(x - y - w for x, y, w in zip(k.key, *s[:2]))
        salt = [net.F(K[J], "salt") for J in range(3)]
        for i, h in enumerate(hosts):
            h.first(sid=k.sid, share=dict(num=i, pk=k.pk, t0=k.t0, hash=seal(salt[i], s[i]), **{f: {J: x[J] for J in others(i)} for f, x in (("K", K), ("salt", salt), ("s", s))}))
        k.at = [k.sid] * 3

    def shares(k, hosts):
        out = {}
        for h in hosts:
            for p in h.disk["places"].values():
                if p.get("share") and (p["share"]["pk"] == k.pk or p["tr"] == k.tr):
                    out.setdefault(p["sid"], []).append(p["share"])
        return out

    def sound(k, ss):
        """These shares fit one sharing of the key."""
        s = {}
        for f in ("s", "K", "salt"):
            if any(s.setdefault((f, J), x) != x for sh in ss for J, x in sh[f].items()):
                return False
        whole = all(("s", J) in s for J in range(3))
        return (all((sh["pk"], sh["t0"]) == (k.pk, k.t0) for sh in ss) and all(sh["hash"] == seal(s["salt", sh["num"]], s["s", sh["num"]]) for sh in ss if ("s", sh["num"]) in s)
                and (not whole or tuple(x + y + w for x, y, w in zip(s["s", 0], s["s", 1], s["s", 2])) == k.key))

    def false(k, hosts): return any(not k.sound(ss) for ss in k.shares(hosts).values())
    def held(k, hosts): return any(len({sh["num"] for sh in ss}) > 1 and k.sound([dict(sh, t0=k.t0) for sh in ss]) for ss in k.shares(hosts).values())

    def lost(k, hosts):
        """Only these machines are left, and their runs time out. No two of them hold one sharing, and their disks, memories and lasting secrets, with all messages that were ever sent, fix no value of this key."""
        [h.stop(at=a) for h in hosts for a in list(h.mem) if a in h.disk["places"]]
        tree = {k.sid}
        for c, d in k.net.targets:
            tree |= {c} if k.net.names.get(d["src"]) in tree else set()
        k.net.gone |= ({h.name for h in k.hosts} | {x for c, d in k.net.targets if c in tree for x in d["machines"]}) - {h.name for h in hosts}
        v, mine = copy.copy(k.net), {x for y in k.key for x in y.c}
        v.known, v.forms, v.keyvars = set(), list(k.open), sorted(mine)
        v.var = k.net.var | {("another key", "", x): x for x in set(k.net.keyvars) - mine}
        v.show([k.net.box] + [[h.id, h.disk, h.mem] for h in hosts])
        return not k.held(hosts) and not v.fixes()

    def moved(k, hosts):
        """These machines store all three pieces of one sharing, agree on each, and the sum is not the key."""
        for ss in k.shares(hosts).values():
            s = {J: {sh["s"][J] for sh in ss if J in sh["s"]} for J in range(3)}
            if all(len(x) == 1 for x in s.values()) and tuple(x + y + w for x, y, w in zip(*(next(iter(s[J])) for J in range(3)))) != k.key:
                return True
        return False

    def other(k, hosts, field): return any(p["share"][field] != getattr(k, field) for h in hosts for p in h.disk["places"].values() if p.get("share"))


class Move:
    def __init__(m, src, order, v=None, hosts=None, keys=None, told=None, skip=(), **data):
        """Births and descriptions. keys changes the list of link keys, and told the data in the description."""
        m.K = src.K if isinstance(src, Move) else src
        m.net, m.hosts, m.order, m.v, m.sid, m.q = src.net, list(hosts or src.hosts), order, v, None, []
        m.data = dict(tr=m.K.tr, src=src.sid, srcorder=src.order, v=v, machines=tuple(h.name for h in m.hosts), deadline=100, cap=3, order=order) | data
        born = [h.birth(**m.data) for h in m.hosts]
        m.ok = all(born)
        if m.ok:
            m.at = [b[0]["vk"] for b in born]
            m.desc = m.data | dict(keys=tuple(keys(m.at) if keys else m.at)) | (told or {})
            m.dh = H("description", m.desc)
            m.ok = None not in [h.take(at=a, desc=m.desc) for i, (h, a) in enumerate(zip(m.hosts, m.at)) if i not in skip]

    def begin(m, no, who=None):
        m.who = [(who or {}).get(i) or (m.hosts[i], m.at[i]) for i in range(3)]
        m.q = [x for h, a in m.who for x in h.start(at=a, run=no) or []]

    def give(m, x):
        h, a = m.who[x["to"]]
        out = h.hear(at=a, **x)
        m.q += out or []
        return out

    def rounds(m, lo, hi, edit=None):
        for k in range(lo, hi + 1):
            now, m.q = [x for x in m.q if x["kind"] == k], [x for x in m.q if x["kind"] != k]
            now = edit(k, now) if edit else now
            for x in sorted(now, key=lambda x: m.who[x["frm"]][0].corrupt):
                m.give(x)
        got = m.acks()
        m.sid = next(iter(got.values()))["sid"] if got else m.sid
        return m

    def run(m, no=1, hi=3, edit=None, who=None):
        if m.ok:
            m.begin(no, who)
            m.rounds(0, hi, edit)
        return m

    def stop(m, *at): [m.hosts[i].stop(at=m.at[i]) for i in at or range(3)]
    def acks(m): return {x["frm"]: x for x in m.net.box if x["kind"] == "ack" and x["dh"] == m.dh} if m.ok else {}

    def end(m, *at, **more):
        """Acknowledgements go to these numbers."""
        got = m.acks()
        for i in at or range(3):
            if set(others(i)) <= got.keys():
                m.hosts[i].acks(at=m.at[i], acks=[(j, got[j]["sig"]) for j in others(i)], **more)
        return m

    def shows(m, i): return bool(m.sid) and any(t[2] == m.sid for t in m.hosts[i].disk["trig"])
    def done(m): return all(m.shows(i) for i in range(3))
    def late(m, i): return m.shows(i) and m.hosts[i].read()


def only(to, kind=3): return lambda k, ms: [x for x in ms if k != kind or x["to"] in to]


def scene(net, bad=()):
    hosts = [Host(net, "M%d" % i, i in bad) for i in range(3)]
    return Key(net, hosts), hosts


def fresh(net, K, v, corrupt=False):
    """The list of machines of a repair of number v."""
    return [Host(net, "N%d" % len(net.box), corrupt) if i == v else h for i, h in enumerate(K.hosts)]


def batch(K, roles, who=None):
    """K is a key or a move. Gives the name of the batch, or None."""
    h = lambda e: ((who or {}).get(roles[e]) or K.hosts[roles[e]], K.at[roles[e]])
    do = lambda e, f, **m: getattr(h(e)[0], f)(at=h(e)[1], roles=roles, **m)
    ns = [do(e, "begin", role=e) for e in (1, 2)]
    if not all(ns):
        return
    ns = tuple(x[0]["x"] for x in ns)
    t = [do(e, "tags", role=e, strings=ns)[0] for e in (1, 2)]
    d = do(0, "deal", strings=ns, tags=(t[0]["dealer"], t[1]["dealer"]))
    if d and None not in [do(e, "keep", role=e, strings=ns, mac=d[0]["macs"][e - 1], close=t[2 - e]["peer"]) for e in (1, 2)]:
        return H("request", roles, ns)


def sign(K, roles, name, msg, who=None, half=False):
    """True if a signature under the key comes out."""
    h, key, k = lambda e: (who or {}).get(roles[e]) or K.hosts[roles[e]], getattr(K, "K", K).key, len(K.net.sigs)
    x = name and h(1).sign(at=K.at[roles[1]], name=name, msg=msg, role=1)
    if x and not half:
        h(2).sign(at=K.at[roles[2]], name=name, msg=msg, role=2, psi=x[0]["psi"], mac=x[0]["mac"])
    return any(m == msg and tuple(z) == tuple(y * c for y in key) for m, c, z in K.net.sigs[k:])


def signs(K, roles=(0, 1, 2), msg="m"):
    name = batch(K, roles)
    [K.hosts[i].consent(sid=K.sid, msg=msg) for i in roles[1:]]
    return sign(K, roles, name, msg)


def shifted(h, at, J, field="s"):
    """A cheater changes a piece or a salt in its own store."""
    sh = h.disk["places"][at]["share"]
    sh[field][J] = tuple(x + 1 for x in sh[field][J]) if field == "s" else H(sh[field][J])
