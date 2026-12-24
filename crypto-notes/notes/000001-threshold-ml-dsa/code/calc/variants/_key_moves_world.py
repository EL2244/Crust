"""The common part of key_moves_inputs.py: devices, descriptions, the channel, key generation, Birth, stores, starts and what counts as a win (Table A).

Pieces, masks and blinds are linear forms over the small field of _inputs_kit, which also stands for the field E. A key has two values.
Key generation and Birth deal their seeds ideally, under encapsulations whose secrets open them. Roots, records, names and certificates are formed by devices.
"""
from fractions import Fraction
from itertools import combinations

from _inputs_kit import *

P, D, VERSION, ZERO = PRIME, 2, "moves", bytes(32)
CODE = [(N, f, f + (form == "epochs"), form, w) for N, f in ((4, 1), (7, 2), (10, 3)) for form, w in (("seats", (1,)), ("epochs", (1,)), ("moves", (2, 2)), ("moves", (2, 4, 4)), ("moves", (3, 3, 3)))]
inv = lambda x: pow(x % P, -1, P)
seats = lambda row: range(1, row[0] + 1)
sets = lambda row: list(combinations(seats(row), row[1] + 1))
row_of = lambda N, form="moves", w=None: next(r for r in CODE if r[0] == N and r[3] == form and w in (None, r[4]))
const = lambda xs: np.array([Lin(int(x)) for x in xs], object)
same = lambda a, b: len(a) == len(b) and all(x == y for x, y in zip(a, b))
coins = lambda n, *label: [int.from_bytes(flow(8, "coin", i, *label), "little") % (P - 1) + 1 for i in range(n)]
home = lambda d, kid: d["kid0"] if d["gen"] else kid      # the name of the file
public = lambda rec: (rec["rho"], rec["t"])


def phi(row, G, x):
    v = 1
    for u in seats(row):
        v = v if u in G else v * (u - x) * inv(u) % P
    return v


def weight(S, i, at=0):
    v = 1
    for u in S:
        v = v if u == i else v * (at - u) * inv(i - u) % P
    return v


def through(points):
    """The coefficients of the polynomial through the points {x: value}."""
    out = [Lin(0)] * len(points)
    for x, y in points.items():
        c = [1]
        for u in points:
            if u != x:
                c = [(a - u * b) * inv(x - u) % P for a, b in zip([0] + c, c + [0])]
        out = [o + y * k for o, k in zip(out, c)]
    return out


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.devices, n.coms, n.cache, n.wins, n.born, n.links, n.pools, n.planted = [], [], {}, set(), {}, [], [], set()
        n.channels = {name: Channel(n, name) for name in ("chain", "other")}

    def join(n, keys, *label):
        out = flow(32, "join", keys, label)
        n.rule(keys, out)
        return out

    def check(n, name, G, seeds):
        """The check seed of a set or a pair, from the seeds that all its members hold."""
        keys = tuple(v for U, v in sorted(seeds.items()) if set(G) <= set(U))
        return n.F(n.join(keys, "root", name, G), "check seed", name, G)

    def piece(n, rec, G, seed): return n.stream(n.join((seed,), "root", rec["sid"], G), D, "piece", rec["salt"], G)

    def row(n, row, rec, seeds, i, l):
        at = ("row", rec["sid"], rec["salt"], i, l, tuple(v for G, v in sorted(seeds.items()) if l in G or not l))
        if at not in n.cache:
            n.cache[at] = sum((n.piece(rec, G, v) * (phi(row, G, i) * phi(row, G, l) % P) for G, v in seeds.items() if l in G or not l), const([0] * D))
        return n.cache[at]

    def salt(n, rec, pair, seeds): return n.F(n.check(rec["sid"], pair, seeds), "row salt")

    def leaves(n, row, rec, seeds, i, l):
        """The digests under the pair root: anchors of the sets with both ends, the anchor of the pair and the hash of the row."""
        sid, pair = rec["sid"], tuple(sorted((i, l)))
        out = [H("anchor", sid, G, n.check(sid, G, seeds) if G in seeds else None) for G in sets(row) if i in G and l in G]
        return out + [H("anchor", sid, pair, n.check(sid, pair, seeds)), H("row", sid, pair, n.salt(rec, pair, seeds), n.row(row, rec, seeds, i, l))]

    def roots(n, row, rec, seeds, i):
        return {tuple(sorted((i, l))): H("node", rec["sid"], tuple(sorted((i, l))), n.leaves(row, rec, seeds, i, l)) for l in seats(row) if l != i}

    def spans(n, target):
        """The number of independent sums of the target forms that the view fixes."""
        forms, keys = n.forms, n.keyvars
        n.keyvars = [10 ** 7 + i for i in range(len(target))]
        n.forms = forms + [Lin({k: 1}) - t for k, t in zip(n.keyvars, target)]
        out = n.fixes()
        n.forms, n.keyvars = forms, keys
        return out


class Channel(Party):
    """An ideal record that only grows. A file holds approvals of seats and moves, triggers, Joins and records of epochs."""

    def __init__(s, net, name):
        super().__init__(net, name)
        s.files = {}

    def file(s, kid0): return s.files.setdefault(kid0, dict(kid0=kid0, seats=[], moves=[], triggers=[], joins={}, records=[]))

    @step("kid0", "ap")
    def seat(s, kid0, ap):
        old = [a["order"] for a in s.file(kid0)["seats"] if (a["kid"], a["seat"]) == (ap["kid"], ap["seat"])]
        s.need(order_rises=ap["order"] > max(old, default=0))
        s.file(kid0)["seats"].append(ap)
        return H("seat", ap)

    @step("kid0", "number", "parent", "child")
    def move(s, kid0, number, parent, child):
        f = s.file(kid0)
        s.need(number_rises=number > max((m["number"] for m in f["moves"]), default=0), parent_newest=parent == (f["triggers"][-1]["child"] if f["triggers"] else kid0))
        f["moves"].append(dict(number=number, parent=parent, child=child))
        return True


class Reader(Party):
    """What devices, machines, judges and the channel share: tests on descriptions, records and named devices."""

    def describes(s, d):
        row = d["row"]
        s.need(version=d["version"] == VERSION, row=tuple(row) in CODE, in_list=0 <= d["gen"] < len(row[4]))
        s.need(variance=lambda: d["gen"] >= len(row[4]) or d["w"] == row[4][d["gen"]], no_parent=(d["gen"] == 0) == (d["parent"] is None))
        keys = [k for v in d["keys"].values() for k in (v if s.keeps("link key") else set(v)) if k is not None]
        s.need(distinct=sorted(d["keys"]) == list(seats(row)) and len(set(keys)) == len(keys))

    def docs(s, kid, rec, d, at=""):
        s.need(**{at + "record": H("id", rec) == kid, at + "description": H("description", d) == rec["did"]})
        s.describes(d)

    def certified(s, kid, d, cert): return all(s.net.valid(d["keys"][j][0], cert.get(j), "certify", kid, j) for j in d["keys"])

    def device(s, files, kid, d, seat, name, joins):
        """The keys of a named device: 0 for the first, else an order number or rp."""
        if d["row"][3] == "epochs" and s.keeps("by record"):
            recs = [r for f in files for r in f["records"]]
            if name != (recs[-1]["devices"][seat] if recs else 0):
                raise Refused("by record")
            joins = None      # the channel has tested the Join
        if name == 0:
            if seat not in d["keys"]:
                raise Refused("no device")
            return d["keys"][seat]
        found = [a for f in files for a in f["seats"] if name in (a["order"], H("seat", a))]
        for rule, field, want in (("device kid", "kid", kid), ("device seat", "seat", seat)):
            fit = [a for a in found if a[field] == want]
            if found and not fit and s.keeps(rule):
                raise Refused(rule)
            found = fit or found
        if not found:
            raise Refused("no device")
        a = found[0]
        s.need(join=lambda: joins is None or s.net.valid(a["keys"][0], joins.get(H("seat", a)), "join", H("seat", a), a["kid"]))
        return a["keys"]


class Base(Reader):
    """A device. disk lasts over a restart, and mem does not. Stores are filed by kid."""

    def __init__(s, net, name, corrupt=False, target=None):
        super().__init__(net, name, corrupt)
        s.disk, s.mem, s.crash, s.gone = dict(target=target, stores={}, joins={}), {}, None, False
        s.pub = []
        for use, kind in (("id", "sig"), ("kem", "kem"), ("claim", "sig"), ("link", "kem")):
            sk, pk = net.pair(kind) if use != "link" or corrupt or s.keeps("link key") else (s.disk["kem"], s.pub[1])
            s.disk[use] = sk
            s.pub.append(pk)
            if corrupt:
                net.tell(sk)
        net.devices.append(s)

    def keys(s, link=True): return tuple(s.pub[:3]) + ((s.pub[3] if link else None),)
    def sign(s, use, *m): return s.net.sign(s.has(use), *m)
    def read(s): s.net.show([s.disk, s.mem])

    def has(s, use):
        if use not in s.disk:
            raise Refused("erased")
        return s.disk[use]

    def cut(s, point):
        """The process ends here if the play says so."""
        if s.crash == point:
            s.crash, s.mem = None, {}
            raise Refused("crash")

    def erase(s):
        keep = {k: s.disk[k] for k in ("trigger",) if k in s.disk}
        s.disk, s.mem, s.gone = dict(keep, stores={}, joins={}), {}, True

    @property
    def d(s): return s.mem["new"]["desc"] if "desc" not in s.disk and "new" in s.mem else s.has("desc")
    @property
    def i(s): return s.has("seat")
    @property
    def order(s): return s.disk["ap"]["order"] if "ap" in s.disk else 0

    def root(s, kid):
        """The name of the own file: from the draw, from the description of a child, or stored in generation 0."""
        t = s.disk.get("target")
        return t["kid0"] if t else s.d["kid0"] if s.d["gen"] else s.has("kid0") if s.keeps("one kid0") else kid

    def files(s, kid):
        ch = s.net.channels[(s.disk.get("target") or s.d)["channel"]]
        return [ch.file(s.root(kid))] if s.keeps("own file") else list(ch.files.values())

    def live(s, kid):
        fits = lambda m: (m["number"], m["parent"]) == (s.d["gen"], s.d["parent"]) or not s.keeps("live number")
        t = s.disk.get("target")
        return (kid == t["kid0"] == t["kid"] if t else not s.d["gen"] and kid == s.root(kid)) or any(m["child"] == kid and fits(m) for f in s.files(kid) for m in f["moves"])

    @step("kid0")
    def name_key(s, kid0):
        """Generation 0: the operator names the key."""
        s.store(kid0)
        s.need(one_kid0=s.disk.get("kid0", kid0) == kid0)
        s.disk.setdefault("kid0", kid0)
        return True

    def store(s, kid, cert=True):
        st = s.disk["stores"].get(kid)
        if not st or cert and not st.get("cert"):
            raise Refused("no store")
        return st

    def chi(s, kid, G): return s.net.check(s.store(kid, False)["rec"]["sid"], G, s.store(kid, False)["seeds"])
    def sigma(s, kid, G): return s.net.F(s.chi(kid, G), "sigma", kid, G)
    def point(s, kid, l): return s.net.row(s.d["row"], s.store(kid, False)["rec"], s.store(kid, False)["seeds"], s.i, l)
    def held(s, kid): return {H("seat", a): sig for a, sig in s.disk["joins"].get(kid, {}).values()}

    @step("desc")
    def take(s, desc):
        """A first place."""
        s.need(one_place=lambda: s.disk.get("desc", desc) == desc and "ap" not in s.disk and not s.disk["target"])
        s.describes(desc)
        own = [j for j, k in desc["keys"].items() if k[0] == s.pub[0]]
        s.need(own_keys=len(own) == 1 and desc["keys"][own[0]][:3] == s.keys()[:3], own_link=lambda: desc["keys"][own[0]][3] == (s.pub[3] if desc["parent"] else None))
        s.disk.update(desc=desc, seat=own[0])
        return True

    def copies(s, d, kid, old):
        """The tests of a child's description d against that of its parent."""
        return dict(form_moves=old["row"][3] == "moves", lower=old["gen"] < d["gen"], row=d["row"] == old["row"], channel=d["channel"] == old["channel"], kid0=d["kid0"] == home(old, kid))

    @step("rec", "desc")
    def parent(s, rec, desc):
        """Step 1 of a move, before the rounds."""
        s.need(birth_docs=H("id", rec) == s.d["parent"] and H("description", desc) == rec["did"])
        s.need(**{"birth_" + k: v for k, v in s.copies(s.d, s.d["parent"], desc).items()}, birth_key=(s.d["rho"], s.d["t"]) == public(rec))
        s.mem["parent"] = True
        return True

    @step("sid", "salt", "seeds")
    def dealt(s, sid, salt, seeds):
        if s.d["parent"] and "parent" not in s.mem:
            raise Refused("order")
        s.has("kem")
        s.mem["run"] = dict(sid=sid, salt=salt, seeds=seeds)
        return s.net.roots(s.d["row"], s.mem["run"], seeds, s.i)

    @step("roots", "rho", "t", "phi")
    def sign_kid(s, roots, rho, t, phi):
        run, d = s.mem.pop("run"), s.d
        if any(roots[k] != v for k, v in s.net.roots(d["row"], run, run["seeds"], s.i).items()):
            raise Refused("roots")
        if d["parent"]:
            rho, t, phi = d["rho"], d["t"], None
        rec = dict(did=H("description", d), sid=run["sid"], salt=run["salt"], rho=rho, t=t, phi=phi, roots=roots)
        kid = H("id", rec)
        s.disk["stores"][kid] = dict(rec=rec, seeds=run["seeds"])
        return s.sign("id", "certify", kid, s.i)

    @step("kid", "cert")
    def certify(s, kid, cert):
        if not s.certified(kid, s.d, cert):
            raise Refused("certificate")
        s.store(kid, False)["cert"] = cert
        s.spend()
        return True

    def spend(s):
        """Keys whose use has ended."""
        st = s.disk["stores"]
        if s.disk.get("desc") and s.d["parent"] and "ap" not in s.disk and any(v.get("cert") for v in st.values()) and s.keeps("erase birth key"):
            s.disk.pop("kem", None)
        if "ap" in s.disk and st and s.keeps("erase box key"):
            s.disk.pop("kem", None)
        if s.disk.get("trigger", {}).get("child") in st and s.keeps("erase link key"):
            s.disk.pop("link", None)

    def load(s, kid):
        st, own = s.store(kid, False), s.disk["ap"]["keys"] if "ap" in s.disk and s.keeps("keys from approval") else s.d["keys"][s.i]
        if own[2] != s.pub[2] or any(st["rec"]["roots"][k] != v for k, v in s.net.roots(s.d["row"], st["rec"], st["seeds"], s.i).items()):
            raise Refused("load")
        return st

    def overtaken(s):
        """A newcomer with no description takes the turn on the newest record in the file of its draw."""
        return "ap" in s.disk and "desc" not in s.disk and s.keeps("newcomer turns") and any(r["devices"].get(s.i, 0) > s.order for f in s.files(None) for r in f["records"][-1:])

    def start(s):
        s.mem = {}
        above = any(a["order"] > s.order for js in s.disk["joins"].values() for p, (a, _) in js.items() if p == s.disk.get("seat"))
        if s.gone or "desc" not in s.disk:
            return not s.gone and (("trigger" in s.disk or above) and s.keeps("start erases a newcomer") or s.overtaken()) and s.erase()
        if s.keeps("start turns"):
            s.turned()
        if s.gone:
            return
        if s.keeps("start erases on a trigger") and s.disk.get("trigger", {}).get("number", -1) > s.d["gen"] or s.keeps("start erases on a Join") and above and s.d["row"][3] != "epochs":
            return s.erase()
        s.spend()


class Com:
    """One run of key generation or Birth on a description. C holds the exposed seats."""

    def __init__(K, net, row, C, parent=None, gen=0, devs=None, **change):
        K.net, K.C, K.row, K.up = net, set(C), row, parent
        K.p = devs or {j: net.Device(net, (len(net.coms), j), j in K.C) for j in seats(row)}
        K.d = dict(version=VERSION, row=row, gen=gen, w=row[4][min(gen, len(row[4]) - 1)], channel="chain", parent=None, kid0=None, rho=None, t=None, keys={j: x.keys(bool(parent)) for j, x in K.p.items()})
        if parent:
            K.d.update(parent=parent.kid, kid0=home(parent.d, parent.kid), rho=parent.rec["rho"], t=parent.rec["t"], channel=parent.d["channel"])
        K.d.update(change)
        K.N, K.f, K.T, K.kid = row[0], row[1], 2 * row[1] + 1, None
        K.good = [j for j in seats(row) if j not in K.C]

    def run(K, deliver=True, pk=None):
        net, p, did = K.net, K.p, H("description", K.d)
        if not all(x.take(desc=K.d) for x in p.values()) or K.up and not all(x.parent(rec=K.up.rec, desc=K.up.d) for x in p.values()):
            return None
        sid, salt = H("view", did, net.rng.bytes(32)), net.rng.bytes(32)
        K.seeds, K.dealer = {}, {G: G[m % len(G)] for m, G in enumerate(sets(K.row))}
        for G, a in K.dealer.items():
            K.seeds[G] = p[a].fresh()
        for a, b in ((a, b) for a in p for b in p if a != b):
            ct, ss = net.encaps(K.d["keys"][b][1], p[a].fresh())
            net.show(ct), [net.rule((ss,), v) for G, v in K.seeds.items() if K.dealer[G] == a and b in G]
            net.born[did, a, b] = ct
        roots = {}
        for j, x in p.items():
            roots.update(x.dealt(sid=sid, salt=salt, seeds={G: v for G, v in K.seeds.items() if j in G}) or {})
        fr = None if K.d["parent"] else const(net.rng.integers(1, P, D))
        cert = {j: x.sign_kid(roots=roots, rho=pk[0] if pk else H("rho", sid), t=pk[1] if pk else H("t", sid), phi=fr) for j, x in p.items()}
        if None in cert.values():
            return None
        K.kid = list(p[1].disk["stores"])[-1]
        K.rec, K.cert = p[1].disk["stores"][K.kid]["rec"], cert
        K.sum = sum((net.piece(K.rec, G, v) for G, v in K.seeds.items()), const([0] * D))
        K.first = K if not K.d["parent"] else K.up and K.up.first
        K.key = K.sum - K.rec["phi"] if K.first is K else K.first and K.first.key
        net.coms.append(K)
        if deliver:
            [x.certify(kid=K.kid, cert=cert) for x in p.values()]
            [x.name_key(kid0=K.kid) for x in p.values() if not K.d["gen"] and "kid0" not in x.disk]
        return K

    @property
    def channel(K): return K.net.channels[K.d["channel"]]
    @property
    def file(K): return K.channel.file(home(K.d, K.kid))
    @property
    def docs(K): return dict(rec=K.rec, desc=K.d)


def born(net, N, C, form="moves", w=None, **change): return Com(net, row_of(N, form, w), C, **change).run()
def child(K, C, gen=1, row=None, devs=None, deliver=True, **change): return Com(K.net, row or K.row, C, K, gen, devs, **change).run(deliver)
def approve(A, B, number=None): return A.channel.move(kid0=A.file["kid0"], number=B.d["gen"] if number is None else number, parent=A.kid, child=B.kid)


def newcomer(K, p, order, corrupt=False, kid0=None, keys=None, link=True):
    """A device for seat p and its approval. A corrupt one that the operators approve exposes the seat."""
    x = K.net.Device(K.net, (K.kid[:2].hex(), p, order), corrupt, dict(channel=K.d["channel"], kid0=K.file["kid0"], kid=K.kid, seat=p))
    ap = dict(kid=K.kid, seat=p, order=order, keys=keys or x.keys(link))
    rp = K.channel.seat(kid0=kid0 or K.file["kid0"], ap=ap)
    if rp and (corrupt or keys) and not kid0:
        K.C.add(p)
        K.good = [j for j in K.good if j != p]
    return x, ap, rp


def forged_join(x, ap): return {H("seat", ap): x.sign("id", "join", H("seat", ap), ap["kid"])}


def kept(K):
    """Honest devices still hold each piece and the certificate of K, and the true dif is on a disk, in the record or in the file."""
    live = [x for x in K.net.devices if not x.corrupt and K.kid in x.disk["stores"]]
    st, true = [x.disk["stores"][K.kid] for x in live], K.key - K.sum
    difs = [t["dif"] for t in K.file["triggers"] if t["child"] == K.kid] or [v for s in st for v in s.get("difs", ())]
    return all(any(s["seeds"].get(G) == v for s in st) for G, v in K.seeds.items()) and any(s.get("cert") == K.cert for s in st) and (K.first is K or any(same(v, true) for v in difs))


def won(K):
    """What the adversary has gained on the key of generation 0 K."""
    net, out = K.net, set(K.net.wins)
    line = [B for B in net.coms if B.first is K]
    known = net.close()
    if net.spans(K.key):
        out.add("key")
    elif Fraction(1, K.d["w"]) + sum(Fraction(1, B.d["w"]) for B in line if B is not K and net.spans(K.key - B.sum)) > 1:
        out.add("views")
    for B in line:
        hidden = [G for G in list(B.seeds) + list(combinations(B.good, 2)) if not set(G) & B.C]
        if any(B.seeds.get(G) in known or net.check(B.rec["sid"], G, B.seeds) in known for G in hidden):
            out.add("seed")
        if any(t["child"] == B.kid and not same(t["dif"], K.key - B.sum) for t in B.file["triggers"]):
            out.add("false")
    by = {B.kid: B for B in net.coms}
    if any(v in known for ends, v in net.links if all(k in by and j not in by[k].C for k, j in ends)):
        out.add("link")
    if not any(kept(B) for B in line):
        out.add("lost")
    return out


SIZES, SEEN = ((4, (2,)), (7, (2, 3))), {}


class Stop(Exception):
    """The play cannot go on."""


def must(x):
    if x is None or x is False:
        raise Stop
    return x


def both(body, *a, sizes=SIZES):
    """One play for each size. The first committee of a play holds the key."""
    def play(N, C):
        def run(net):
            try:
                body(net, N, set(C), *a)
            except Stop:
                pass
            out = won(net.coms[0]) if net.coms else set(net.wins)
            SEEN.setdefault((body.__name__, a), set()).update(out)
            return out
        return run
    return [play(*x) for x in sizes]


def well(body, *a, sizes=SIZES):
    """Honest runs: the body gives True, and nothing is won."""
    return [lambda net, N=N, C=C: body(net, N, set(C), *a) and not won(net.coms[0]) for N, C in sizes]
