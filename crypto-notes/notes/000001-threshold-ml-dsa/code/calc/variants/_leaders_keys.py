"""Seeds, Echoes, key generation, set runs, resharing and reports for leaders_inputs_toy.py (Table A of proofs/leaders-joined.md, Table 2 of proofs/nunatak-wider.md)."""
from functools import wraps
from itertools import combinations

from _inputs_kit import Party, Refused, rising, step, xor
from _leaders_ring import *


class Seeds:
    """Wires from the keys of sets, at the point j. At the point 0 they are values."""

    def __init__(w, net, j, su):
        w.net, w.j, w.su, w.keys = net, j, su, su["keys"] if j else net.seeds[su["name"]]
        w.sets = list(combinations(sorted(su["list"]), su["f"]))

    def of(w, U, x, shape): return np.zeros(shape, np.int64) if w.j in U else weight(w.j, 0, (0,) + U) * x() % Q
    def drawn(w, shape, label, sets=None, owner=0): return sum((w.of(U, lambda: w.net.draw(w.keys[owner, U], shape, Q, label, U), shape) for U in (w.sets if sets is None else sets)), np.zeros(shape, np.int64)) % Q
    def known(w, shape, label, sets, owner=0): return sum((w.net.draw(w.keys[owner, U], shape, Q, label, U) for U in sets), np.zeros(shape, np.int64)) % Q
    def without(w, p): return [U for U in w.sets if p not in U]
    def bits(w, shape, mod, label, p): return w.net.draw(w.net.joint(*[w.keys[0, U] for U in w.without(p)]), shape, mod, label)

    def small(w, shape, mod, label, p):
        """The point of a value under mod that p knows. An ideal step holds its bits as one residue."""
        at, zero = (w.su["name"], repr(label), p), Seeds(w.net, 0, w.su)
        if at not in w.net.lifts:
            w.net.lifts[at] = w.net.show((zero.bits(shape, mod, label, p) - zero.drawn(shape, ("lift", label))) % Q)
        return (w.drawn(shape, ("lift", label)) + w.net.lifts[at]) % Q


def true_key(net, su, name, owners):
    """The ideal part of key generation: squares, cubes, their check and the kept key tags."""
    if name not in net.keys:
        z, zero, k = net.z, Seeds(net, 0, su), Box()
        k.s1, k.s2 = (net.rng.integers(-4, 5, (r, z.n)) for r in (z.l, z.k))
        k.rho = H(net.ev(zero.drawn(4, ("rho", name))))
        k.t = np.asarray((mat(net.matrix(k.rho), k.s1) + k.s2) % Q, np.int64)
        f1 = net.secret(k.s1.size).reshape(k.s1.shape) if net.sym else k.s1 % Q
        net.val.update({next(iter(y.c)): int(v) % Q for y, v in zip(f1.flat, k.s1.flat)} if net.sym else {})
        k.f1, k.f2 = f1, (k.t - mat(net.matrix(k.rho), f1)) % Q
        k.e1, k.e2 = net.show((k.f1 - zero.drawn(k.s1.shape, ("s1", name))) % Q), net.show((k.f2 - zero.drawn(k.s2.shape, ("s2", name))) % Q)
        k.es = {v: net.show((key_tag(net, zero, k, name, v) - zero.drawn((z.n, net.m), ("sigma", name, v))) % Q) for v in owners}
        net.keys[name] = k
    return net.keys[name]


def tag_keys(w, name, v): return (w.known(shape, (use, name, v), w.without(v)) for use, shape in (("K", (w.net.z.n, w.net.m)), ("kappa", (-(-w.net.z.k * w.net.z.n // w.net.m), w.net.m))))
def key_tag(net, zero, k, name, v): return net.product(next(tag_keys(zero, name, v)), slots(8 * k.f1, -16 * k.f2), [zero.keys[0, U] for U in zero.without(v)], "sigma", name, v)
def sound(p, N): return N >= 2 * p["f"] + 1 and p["f"] < p["T"] <= N and all(0 < p[w] <= top and p[w] % 9 == 0 for w, top in (("W", 342), ("W2", 36)))


STEPS = {"set-up": ("compare", "keyed", "list_rho", "take_rho", "list_t", "take_t", "last"), "set run": ("compare", "keyed"), "reshare": ("compare", "keyed", "entered", "syndromes", "tested", "last")}


def turn(f):
    """A later step of a run for keys. It comes once and in order, and it counts as taken when it has passed. A set-up of the joined form ends at its Echo."""
    @wraps(f)
    def run(s, **msg):
        r = s.mem.get("run")
        order = r and STEPS[r["kind"]][:None if r["p"]["form"] == "first" else 2]
        s.base(r and f.__name__ in order)
        done = set(r["done"])
        s.need(key_steps_once=f.__name__ not in done, key_steps_in_order=lambda: done - {f.__name__} == set(order[:order.index(f.__name__)]))
        out = f(s, **msg)
        r["done"].append(f.__name__)
        return out
    return run


class Keeper(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.sk, s.id = net.pair("sig")
        s.disk, s.mem = dict(setups={}, keys={}, admit=set()), {}
        if corrupt:
            net.own.add(s.id), net.tell(s.sk)

    def restart(s): s.mem = {}
    def call(s, **word): s.mem["word"] = word
    def admit(s, kid, name): s.disk["admit"].add((kid, name))

    def base(s, holds):
        """A test of the base, which is never dropped here."""
        if not s.corrupt and not holds:
            raise Refused("base")

    def mac(s, r, i, j, stage, extra=()):
        both = [k for (o, U), k in sorted(r["keys"].items()) if {i, j} <= {o, *r["list"]} - set(U)] if stage == 1 and "kind" in r and s.net_keeps("keys in echo") else ()
        return s.net.F(r["pair"][i + j - r["j"]], "echo", r["name"], (i, j) if s.net_keeps("echo names") else sorted((i, j)), stage if s.net_keeps("echo stage") else 0, r["dg"] if s.net_keeps("echo digest") else 0, both, extra)

    def mac_as(s, peer, c):
        """A cheater's MAC on the digest that its peer holds, which the coordinator knows from the messages that it gave."""
        r = peer.mem.get("run") or list(peer.mem["batch"].values())[-1]
        return s.mac(r, c, r["j"], r["stage"])

    def net_keeps(s, rule):
        """For rules on how both ends form a value. Cheaters follow them too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def echo(s, r, stage, own=True):
        """The step gives the number of its Echo."""
        s.need(own_entry=own)
        r["stage"] = stage
        return {l: s.mac(r, r["j"], l, stage) for l in r["peers"]}

    def heard(s, r, stage, macs):
        s.need(echo=lambda: all(macs.get(l) == s.mac(r, l, r["j"], stage) for l in (r["peers"] if s.keeps("echo all") else macs)))

    def listed(s, r, points, own, f, who):
        """Takes a list of bare points into the digest. Gives its value and whether the own entry stands."""
        s.base(sorted(points) == sorted(who))
        s.need(degree=lambda: fits(points, f))
        r["dg"] = H(r["dg"], points)
        return read(dict(list(points.items())[:f + 1])), own is None or (points[r["j"]] == own).all()

    def salt(s, *what):
        s.mem["salt"] = (s.fresh(64), what)
        return s.mem["salt"][0]

    def spend(s, salts, j, *what):
        s.need(salt=s.mem.get("salt") == (salts.get(j), what))
        s.mem.pop("salt", None)

    @step("kind", "salts", "list?", "kid?", "members?", "old?", "ids?", "f?", "t?")
    def begin(s, kind, salts, list=None, kid=None, members=None, old=(), ids=None, f=None, t=None):
        """The first step of a set-up, of key generation in the form of Part A, of a set run or of a resharing. Enterers take the numbers 100 + j."""
        word, key, extra, pair, origin = s.mem.get("word", {}), s.disk["keys"].get(kid), None, None, "run"
        if kind == "set run":
            s.base(key and key["p"]["form"] == "first" and "top" not in key and key["j"] in members and key["p"]["T"] <= 2 * key["p"]["f"] + 1)
            s.need(members=rising(members) and len(members) == 2 * key["p"]["f"] + 1 and set(members) <= set(key["list"]))
            j, p, extra = key["j"], dict(key["p"], T=2 * key["p"]["f"] + 1), kid
            list, pair = ({l: key["list"].get(l) for l in members}, key["pair"]) if s.net_keeps("members' keys") else (list, None)
        elif kind == "reshare" and key:
            s.need(no_resharing_from_a_set_run="top" not in key, committee=word.get("kid") == kid and word.get("list") == list, enterers=rising(old) and len(old) == 2 * key["p"]["f"] + 1 and key["j"] in old)
            j, p, ids = 100 + key["j"], key["p"] if s.net_keeps("f of a resharing") else dict(key["p"], f=f), {l: key["list"][l] for l in old} if s.net_keeps("enterers' keys") else ids
            extra, origin = (key["rho"], key["t"]), ("resharing", key["list"], key["origin"])
        else:
            s.base(word and sound(word["p"], len(word["list"])))
            list, p = word["list"], word["p"] if kind != "reshare" or s.net_keeps("f of a resharing") else dict(word["p"], f=f)
            j = [l for l in list if list[l] == s.id][0]
            if kind == "reshare":
                s.need(enterers=rising(old) and len(old) == 2 * word["p"]["f"] + 1)
                ids, extra = {l: word["old"][l] for l in old} if s.net_keeps("enterers' keys") else ids, (word["rho"], word["t"])
                origin = "resharing", word["old"], word["origin"]
        s.spend(salts, j, kind)
        who = list | {100 + l: ids[l] for l in old}
        origin = origin if s.net_keeps("origin of a resharing") else "run"
        name = H(kind, who, p, salts, origin if s.net_keeps("old parties in the name") or origin == "run" else origin[2], kid if kind == "reshare" and s.net_keeps("old kid in the name") else None, extra if kind != "reshare" or s.net_keeps("t in the name") else None)
        r = s.mem["run"] = dict(kind=kind, name=name, j=j, list=list, f=p["f"], p=p, old=tuple(old), peers=[l for l in who if l != j], keys={}, dg=name, stage=0, done=[], extra=extra, kid=kid, origin=origin,
                                pair=pair or {l: s.net.pairkey(name, s.id, who[l]) for l in who if l != j})
        out = {}
        for U in combinations(sorted(list), p["f"]):
            to = [l for l in list if l not in U]
            for o in ([j] if j > 100 else [0] if to[0] == j else []):
                r["keys"][o, U] = k = s.fresh()
                out |= {(l, o, U): s.pad(r, l, j, l, o, U, k) for l in to if l != j}
        return out

    def pad(s, r, peer, a, b, o, U, x):
        pad = s.net.F(r["pair"][peer], "send", r["name"], a, b, o, U)
        y = xor(pad, x)
        s.net.rule((pad, y), x), s.net.rule((pad, x), y)
        return y

    @step("parts")
    @turn
    def compare(s, parts):
        r = s.mem["run"]
        for U in combinations(sorted(r["list"]), r["f"]) if r["j"] < 100 else ():
            first = [l for l in r["list"] if l not in U][0]
            for o in [0] + [100 + l for l in r["old"]]:
                if r["j"] not in U and r["j"] != (o or first):
                    r["keys"][o, U] = s.pad(r, o or first, o or first, r["j"], o, U, parts[r["j"], o, U])
        return s.echo(r, 1)

    @step("macs")
    @turn
    def keyed(s, macs):
        """The first Echo. A set-up and a set run end here. In the other runs a list follows."""
        r, n = s.mem["run"], s.net
        s.heard(r, 1, macs)
        known = n.seeds.setdefault(r["name"], {})
        known.update({a: k for a, k in r["keys"].items() if not s.corrupt or a not in known})
        if r["j"] < 100:
            s.hold(r)
        if r["kind"] == "set run":
            old = s.disk["keys"][r["kid"]]
            return s.store(r, H(r["kid"], r["name"]), old["rho"], old["t"], old["s1"], top=r["kid"])
        if r["kind"] == "reshare" and r["j"] > 100:
            w = Seeds(n, r["j"], r)
            r["own"] = (s.disk["keys"][r["kid"]]["s1"] - w.known((n.z.l, n.z.n), ("enter", r["name"]), w.sets, r["j"])) % Q
            return r["own"]
        return r["name"]

    def hold(s, r): s.disk["setups"][r["name"]] = {a: r[a] for a in ("name", "j", "list", "f", "keys", "pair", "origin")}

    def store(s, r, kid, rho, t, s1, **more):
        s.disk["keys"][kid] = dict(kid=kid, j=r["j"], list=r["list"], p=r["p"], rho=rho, t=t, s1=s1, pair=r["pair"], su=r["name"], origin=r["origin"], own=s.fresh(), **more)
        s.admit(kid, r["name"])
        return kid

    @step()
    @turn
    def list_rho(s):
        r = s.mem["run"]
        r["own"] = s.net.ev(Seeds(s.net, r["j"], r).drawn(4, ("rho", r["name"])))
        return r["own"]

    @step("points")
    @turn
    def take_rho(s, points):
        r = s.mem["run"]
        rho, own = s.listed(r, points, r["own"], r["f"], r["list"])
        r["rho"] = H(rho)
        return s.echo(r, 2, own)

    @step("macs")
    @turn
    def list_t(s, macs):
        r, n = s.mem["run"], s.net
        s.heard(r, 2, macs)
        w, k = Seeds(n, r["j"], r), true_key(n, r, r["name"], ())
        r["s1"] = (w.drawn(k.s1.shape, ("s1", r["name"])) + k.e1) % Q
        out = (mat(n.matrix(r["rho"]), r["s1"]) + w.drawn(k.s2.shape, ("s2", r["name"])) + k.e2) % Q
        r["own"] = n.ev(out)
        return out

    @step("points")
    @turn
    def take_t(s, points):
        r = s.mem["run"]
        r["t"], own = s.listed(r, points, r["own"], r["f"], r["list"])
        return s.echo(r, 3, own)

    @step("lists")
    @turn
    def entered(s, lists):
        r = s.mem["run"]
        s.base(sorted(lists) == [100 + l for l in r["old"]])
        r["lists"], r["dg"] = lists, H(r["dg"], {l: s.net.ev(x) for l, x in lists.items()})
        return s.echo(r, 2, r["j"] < 100 or (s.net.ev(lists[r["j"]]) == s.net.ev(r["own"])).all())

    @step("macs")
    @turn
    def syndromes(s, macs):
        r, n = s.mem["run"], s.net
        if not s.keeps("enterers echo"):
            r["peers"] = [l for l in r["peers"] if l < 100]
        s.heard(r, 2, macs)
        if r["j"] > 100:
            return ()
        w, f = Seeds(n, r["j"], r), r["p"]["f"]
        wire = {l: (w.drawn((n.z.l, n.z.n), ("enter", r["name"]), None, 100 + l) + r["lists"][100 + l]) % Q for l in r["old"]}
        head = {l: wire[l] for l in r["old"][:f + 1]}
        r["s1"], coin = read(head), n.ev(n.draw(b"", (len(wire),) + r["lists"][100 + r["old"][0]].shape, Q, "coin", r["dg"]))
        out = np.array([sum(((wire[l] - read(head, l)) * c % Q).sum() for l, c in zip(wire, coin)) % Q], object if n.sym else np.int64)
        r["own"] = n.ev(out)
        return out

    @step("points")
    @turn
    def tested(s, points):
        r = s.mem["run"]
        value, own = s.listed(r, points, r["own"] if r["j"] < 100 else None, r["f"], r["list"])
        s.need(zero=not value.any())
        return s.echo(r, 3, own)

    @step("macs")
    @turn
    def last(s, macs):
        r = s.mem["run"]
        s.heard(r, 3, macs)
        del s.mem["run"]
        if r["j"] > 100:
            return ()
        s.hold(r)
        rho, t = r["extra"] or (r["rho"], r["t"])
        return s.store(r, H(r["list"], r["p"], rho, t, r["name"]), rho, t, r["s1"])

    @step("su", "salts")
    def generate(s, su, salts):
        """Key generation on the engine, whose batch is ideal."""
        word, r = s.mem.get("word", {}), s.disk["setups"].get(su)
        s.base(r and sound(word["p"], len(word["list"])) and ("key", su) in s.disk["admit"] and (r["list"], r["f"]) == (word["list"], word["p"]["f"]))
        s.spend(salts, r["j"], "key", su)
        name = H("key", word["p"], su, salts)
        s.mem["key"] = dict(r, p=word["p"], run=name)
        s.net.runs.setdefault(name, set()).add(s.id)
        return name

    @step("ok")
    def passed(s, ok):
        r, n = s.mem.pop("key"), s.net
        s.base(ok and set(r["list"].values()) - n.own <= n.runs[r["run"]])
        owners = sorted({v for S in r["p"]["sets"] for v in S}) if r["p"]["lasting"] else []
        w, k, name = Seeds(n, r["j"], r), true_key(n, r, r["run"], owners), r["run"]
        tags = dict(zip(("K", "kappa"), tag_keys(w, name, r["j"]))) if r["j"] in owners else {}
        return s.store(r, H("keyname", name), k.rho, k.t, (w.drawn(k.s1.shape, ("s1", name)) + k.e1) % Q, run=name, kg=r["name"],
                       sigma={v: (w.drawn((n.z.n, n.m), ("sigma", name, v)) + k.es[v]) % Q for v in owners}, **tags)

    @step("kid")
    def report(s, kid):
        k = s.disk["keys"].get(kid)
        s.base(k)
        s.need(no_report_of_a_set_run="top" not in k)
        body = (kid, H(s.net.public(k["rho"], k["t"])), k["p"], k["list"], k["origin"])
        return body, s.net.sign(s.sk, "report", body)


class Outsider(Party):
    def __init__(s, net, p, list, origin="run"):
        super().__init__(net, "outsider")
        s.p, s.list, s.origin = p, list, origin

    @step("reports", "pk")
    def publish(s, reports, pk):
        good = {j: b for j, (b, sig) in reports.items() if s.net.valid(s.list.get(j), sig, "report", b)}
        one = next(iter(good.values()), None)
        s.need(all_report=good.keys() == s.list.keys() and all(b[:2] == one[:2] for b in good.values()), reported_profile=all(b[2:4] == (s.p, s.list) for b in good.values()),
               reported_origin=all(b[4] == s.origin for b in good.values()), public_key=bool(one) and one[1] == H(pk))
        return pk
