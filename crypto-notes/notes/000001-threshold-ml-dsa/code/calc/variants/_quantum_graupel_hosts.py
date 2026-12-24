"""Parties of the toy on the two options of proofs/graupel-quantum.md (Tables B and C): hosts, and their runs of key generation and resharing.

The opening key has 16 coefficients modulo Q = 17 (2^61 - 1). A resharing takes 2 vectors of weights in the base form and 6 in the wide form, for 40 and 44.
Tests of the base are always made (must), but for two rules on the binding of a place. These and the rules of the tables can be dropped by name (rule, need), and net.how says which other reading a build then takes.
The engine of key generation, its checks, signing, hashes, the PRF and the KEM are ideal, and each key generation gives the one key of the net.
"""
from _inputs_kit import *

D, SMALL, BIG = 16, 17, 2 ** 61 - 1
Q, BASE, WIDE, BLIND, CAP, NEW = SMALL * BIG, 2, 6, 2 ** 33, 2 ** 40, 128
add = lambda a, b: [(x + y) % Q for x, y in zip(a, b, strict=True)]
sub = lambda a, b: [(x - y) % Q for x, y in zip(a, b, strict=True)]
centred = lambda x, m=Q: (x + m // 2) % m - m // 2
cat = lambda rows: [x for r in rows for x in r]


def mul(a, b):
    out = [0] * D
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % D] += x * y if i + j < D else -x * y
    return [x % Q for x in out]


def values(key, count, *label):
    b = flow(16 * count, "values", key, label)
    return [int.from_bytes(b[16 * i:16 * i + 16], "little") % Q for i in range(count)]


def lagrange(xs, x, at):
    num = den = 1
    for y in xs:
        if y != x:
            num, den = num * (at - y), den * (x - y)
    return num * pow(den, -1, Q) % Q


def through(points, at):
    """The value at this place of the polynomial through the points, on the values that all of them hold."""
    w = {x: lagrange(points, x, at) for x in points}
    return [sum(w[x] * v[k] for x, v in points.items()) % Q for k in range(min(map(len, points.values())))]


class Wire(Net):
    """The net, with the table, the keys that honest code formed (for the closure alone) and the ideal signer."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.how, n.formed, n.masks = None, {}, {}
        n.ok = [int(x) for x in n.rng.integers(0, 2, D) - n.rng.integers(0, 2, D)]
        half = [values(b"table", D, seed, z) for z in range(3)]
        n.table = dict(ct1=half, ct0=[sub([int(e) % Q for e in n.rng.integers(-3, 4, D)], mul(c, n.ok)) for c in half])
        n.sk, n.pk = n.pair("sig")

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def public(n, dk):
        ek = flow(32, "kem", dk)
        n.sks[ek] = dk
        return ek

    def expand(n, seed, kind, *more):
        """Both secrets of a place from its seed."""
        out = n.F(seed, "identity", *more, size=128)
        dk, at = out[:64], 64 if n.on("parts apart") else 0
        hk = out[at:at + (64 if kind == "make" else 32)]
        n.rule((out,), dk), n.rule((out,), hk)
        if not at:
            n.rule((dk,), hk)
        return dk, hk

    def weights(n, rid, fresh, count):
        label = "weights" if count == BASE or n.on("one stream") else "weights, wide"
        w = np.frombuffer(flow(count * 3 * D, label, rid, fresh), np.uint8).astype(np.int64).reshape(count, 3 * D) - 128
        return w if count == BASE or n.on("new vectors") else w[np.arange(count) % BASE]


def name(c): return H("committee", c["T"], c["order"], c["keys"])
def key_of(group): return tuple(group[3:])
def sealed(rec): return rec | dict(check=H("stored", rec))
def phases(table, share): return cat(add(a, mul(b, share)) for a, b in zip(table["ct0"], table["ct1"]))
def inner(w, x): return [sum(int(a) * b for a, b in zip(row, x)) % Q for row in w]


class Host(Party):
    """A machine with a disk. A place has a binding (kind, order and key), a record of its secrets, and later a share. A leave to run lies in memory. form is "seed" or "keys" (what the disk holds), or "apart" (the base)."""

    def __init__(s, net, name, corrupt=False, form="seed"):
        super().__init__(net, name, corrupt)
        s.form, s.runs, s.leave, s.disk = form, [], {}, dict(bind={}, secret={}, beside={}, public={}, tie={}, note={}, share={}, mark={}, file=None, lasting=None)

    def must(s, **tests):
        for what, t in tests.items():
            if not s.corrupt and not (t() if callable(t) else t):
                raise Refused("base: " + what.replace("_", " "))

    def bound(s, place, *keys, order=None):
        """The base's test of the binding, at a telling (with the order), a start and a write."""
        b = s.disk["bind"].get(place)
        s.need(binding=lambda: b["key"] in keys and order in (None, b["order"]))

    def note(s, place, c, run=None):
        """The base's note before an upload. A start tests it. An upload tests it, writes it and ends each other run that it covers.
        It stands under the name of the place, since Table B reads the name as the place in each test of the base. The other reading keeps one note for each committee."""
        whole = s.net.on("note by name")
        s.must(note=(place, whole or c) not in s.disk["note"])
        if run:
            s.disk["note"][place, whole or c] = True
            [r.close() for r in s.runs if r.place == place and r is not run and (whole or r.m.get("ctx") == c)]

    @step("place", "kind", "order", "key?", "seed?")
    def draw(s, place, kind, order, key=None, seed=None):
        n, d = s.net, s.disk
        s.need(new_name=place not in d["public"])
        s.must(order_above_file=key is None or not d["file"] or order >= d["file"]["order"])
        d["bind"][place] = dict(kind=kind, order=order, key=key if s.keeps("bound at draw") else None)
        if s.form == "apart":
            return s.keep(place, kind, dict(zip(("dk", "hk"), (s.fresh(64), s.fresh(64 if kind == "make" else 32)))))
        if seed is None or s.keeps("own source"):
            seed = s.fresh(64 if n.on("length") else 2)
        more = ()
        if not n.on("one place"):
            d["lasting"] = seed = d["lasting"] or seed
            more = (place,) if n.how == "named" else ()
        dk, hk = n.expand(seed, kind, *more)
        if s.form == "keys" and not n.on("nothing beside"):
            d["beside"][place] = (seed, kind)
        return s.keep(place, kind, dict(seed=seed, more=more) if s.form == "seed" else dict(dk=dk, hk=hk), dk)

    def keep(s, place, kind, secret, dk=None):
        """One record: name, kind and secrets under a checksum. The public key lies beside it and outlasts the erasure."""
        s.disk["secret"][place], s.disk["public"][place] = sealed(secret | dict(place=place, kind=kind)), s.net.public(dk or secret["dk"])
        return {}

    def load(s, place):
        rec = dict(s.disk["secret"].get(place) or {})
        s.must(keys_stand=bool(rec) and not rec.get("gone"))
        check = rec.pop("check")
        if "seed" not in rec:
            s.must(checksum=check == H("stored", rec))
            return rec["dk"], rec["hk"], None
        s.need(checksum=check == H("stored", rec))
        return *s.net.expand(rec["seed"], rec["kind"], *rec["more"]), rec["seed"]

    @step("place")
    def show(s, place):
        s.need(binding_at_show=place in s.disk["bind"])
        s.disk["public"][place] = s.net.public(s.load(place)[0])
        return dict(ek=s.disk["public"][place])

    @step("place", "what")
    def tell(s, place, what):
        """The operator's word: a committee for key generation, or a request with both committees, the group key and the count."""
        new = "new" in what and s.disk["public"].get(place) in what["new"]["keys"]
        com = what.get("make") or what["new" if new else "old"]
        c = name(com)
        s.need(tie=s.disk["tie"].get(place, c) == c, kind=lambda: s.disk["secret"].get(place, {}).get("kind") == ("move" if new else "make") or not (new or "make" in what))
        if new and not s.corrupt and not s.keeps("bound at draw"):
            s.disk["bind"][place]["key"] = s.disk["bind"][place]["key"] or key_of(what["group"])  # the build binds the place when it is told
        if new or "make" in what:
            s.bound(place, key_of(what["group"]) if new else None, order=com["order"])
        s.disk["tie"][place], s.leave[place] = c, what
        return {}

    def admit(s, place, c, index):
        dk, hk, seed = s.load(place)
        s.must(form=2 <= c["T"] <= len(c["keys"]) and len(set(c["keys"])) == len(c["keys"]), own_key=1 <= index <= len(c["keys"]) and s.net.public(dk) == c["keys"][index - 1],
               key_of_one_place=lambda: all(ek != c["keys"][index - 1] for p, ek in s.disk["public"].items() if p != place),
               order_above_file=not s.disk["file"] or c["order"] >= s.disk["file"]["order"])
        fresh = s.fresh(48) if seed is None or s.net.on("read once") else seed[:48]
        s.net.rule((seed,), fresh) if seed and fresh == seed[:48] else None
        others = [] if s.net.on("public keys of others") else [s.load(p) for p in s.disk["secret"] if p != place]
        return dk, hk, fresh, others

    def write(s, place, rec):
        s.load(place)
        s.must(no_share=place not in s.disk["share"], order_above_file=not s.disk["file"] or rec["order"] >= s.disk["file"]["order"])
        s.bound(place, None, key_of(rec["group"]))
        b = s.disk["bind"].setdefault(place, dict(order=rec["order"], key=None))
        b["key"] = b["key"] or key_of(rec["group"])
        s.disk["share"][place] = rec
        s.end(place)

    def end(s, place):
        s.leave.pop(place, None)
        for r in s.runs:
            if r.place == place:
                r.close()

    def restart(s):
        [r.close() for r in s.runs]
        s.leave = {}
        if not s.net.on("telling durable"):
            s.disk["tie"] = {}

    def erase(s, place, rule):
        s.end(place)
        rec = s.disk["secret"].get(place)
        if rec and not s.net.on("no load at erasure") and rec != sealed({k: v for k, v in rec.items() if k != "check"}):
            return  # the build loads a record to erase it, and passes over one that fails its checksum
        if rec and "seed" in rec and not s.net.on(rule):
            rec["gone"] = True  # the build erases the two secrets that the base names, and the seed stays on the disk
        else:
            s.disk["secret"].pop(place, None)

    @step("place", "tags")
    def finish(s, place, tags):
        rec = s.disk["share"].get(place)
        s.must(share=rec is not None, tags=lambda: tags == rec["due"])
        s.disk["mark"][place] = True
        return {}

    @step("order", "report", "sig")
    def take_file(s, order, report, sig):
        d = s.disk
        s.must(signature=s.net.valid(s.net.pk, sig, order, report), higher=not d["file"] or d["file"]["order"] < order)
        d["file"] = dict(order=order, report=report, sig=sig)
        for p, b in d["bind"].items():
            if b["key"] == key_of(report[1]) and b["order"] < order:  # told or not
                s.erase(p, "erase at key file")
                d["share"].pop(p, None), d["mark"].pop(p, None)
        return {}

    @step("place")
    def give_up(s, place):
        s.must(no_share=place not in s.disk["share"])
        s.erase(place, "erase at giving up")
        return {}
