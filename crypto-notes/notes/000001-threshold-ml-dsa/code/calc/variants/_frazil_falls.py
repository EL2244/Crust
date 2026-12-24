"""Parties for frazil_falls_inputs.py (Table A of proofs/frazil-adaptive.md), on the parties of frazil_forms_inputs.py.

The tests of the main file stay and have no name here, but for the one on the kid of listed items. A profile names the theorem that it serves: 1 (falls), 2 (quantum queries) or 0 (the static one only).
A seed carries its set-up, its set and the form of its streams. A fall shows the present state of a holder and all that a dealer on its host has drawn.
A rule on how a value is formed holds for all parties at once. A machine has one caller, which keeps its counts and caps, the one profile and list, and the hosts of dealers.
The caller fixes profile, list and caps at its first run. Rows A4 and A8 apply if this profile or the one that comes in names Theorem 2.
"""
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

import _frazil_forms_batch as batch
import _frazil_forms_plays as plays
import _frazil_forms_sign as sign
import _moulin_tables_points as points
from _frazil_forms_plays import *

RULES = {"options", "one profile", "one list", "form of streams", "terms as joined", "form at admission", "dealer of a key", "dealer of a set-up", "dealer at admission", "cap on set-ups", "cap on keys", "cap at a dealer", "failed runs count", "counts over restarts", "salt as it is", "no turn",
         "own garblers", "garblers read no S", "name in a stream", "whole name", "name unhashed", "no page key", "index in a stream", "value in a stream", "owner in a stream", "holder of a blind", "prime in the input", "garbler in a cover", "owner in a cover",
         "origins on record", "options on record", "set-up of the key", "form on record", "kid of the items"}
NOW, RES, KVAL, COVER = [None], points.res, points.kval, points.cover
fits = lambda thm, form: form in {0: ("F", "pages", "AES"), 1: ("F", "pages"), 2: ("F",)}[thm]


class Ours(Net):
    """A net that lists only the rules of this table."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met = type("Met", (set,), dict(add=lambda m, r: r in RULES and set.add(m, r)))()


def parts(label):
    """Item, value and owner of a label under a seed."""
    head = label[0]
    if head == "coin":
        item, value, owner = parts(label[1])
        return item, ("toss", value), owner
    if head[1] in ("K", "D"):
        return head[0] if head[1] == "K" else (head[0], "batch", 0), (head[1], label[2]), label[1]
    return (head, label[1], None) if len(label) == 2 else (head, (label[1],) + label[3:], label[2])


def place(key, label):
    """Key and label of a stream. In the form F the rules of row A12 apply. Pages and AES lie under a key that F gives on a hash of the name."""
    _, k, su, U, form = key
    if label[0][0] == "view":      # option (5)
        return (k, su, U), label
    keep = NOW[0].forms if form == "F" else lambda rule: rule not in ("name unhashed", "no page key")
    (rid, kind, index), value, owner = parts(label)
    rid = rid if keep("name unhashed") else H("pieces", rid)
    rid = (rid if keep("whole name") else rid[:2]) if keep("name in a stream") else b""
    at = kind, index * keep("index in a stream"), value if keep("value in a stream") else 0, owner if keep("holder of a blind" if value in (("c", 1), ("c", 2), ("b",)) else "owner in a stream") else owner is None
    return ((k, su, U), (rid, at)) if keep("no page key") else (flow(64, k, su, U, rid), at)


@lru_cache(4000)
def aes(key, at, n): return Cipher(algorithms.AES(key[:32]), modes.CTR(flow(12, at) + bytes(4))).encryptor().update(bytes(n))


def res(key, label, count, m):
    if type(key) is not tuple:
        return RES(key, label, count, m)
    k, at = place(key, label)
    return RES(k, at, count, m) if key[4] != "AES" else (np.frombuffer(aes(k, at, 8 * count), np.uint64) % np.uint64(m)).astype(np.int64)


def seeded(*a):
    if type(a[0]) is not tuple or a[0][0] != "seed":
        return KVAL(*a)
    return KVAL(*place(*a)) if a[0][4] != "AES" else int.from_bytes(aes(*place(*a), 32), "little")


def prime(p): return p * NOW[0].forms("prime in the input")
def cover(a, g, p, x, label, last): return COVER(a, g, prime(p), x, label, last)


def garblers(W, pro, rec, index, size):
    """The garblers of an attempt, or the panel for its rows."""
    two = pro["thm"] == 2
    if two and size == W.f + 1 and rec.get("told") and not W.forms("own garblers"):
        return rec["told"]
    return roles(pro, rec["prep"], None if two and W.forms("garblers read no S") else rec.get("S"), index + pro["first"] + rec.get("turn", 0), size, size == W.f + 1)


class Dealer(Base):
    def __init__(s, W): super().__init__(W.net, "dealer"); s.W, s.count, s.one = W, 0, None

    @step()
    def start(s):
        s.one = s.one or s.W.pro
        if 2 in (s.one["thm"], s.W.pro["thm"]):
            s.need(cap_at_a_dealer=s.count < s.one["caps"][1])
        s.count += 1
        return True


class Place(Member):
    """A holder."""

    def __init__(s, W, j, corrupt):
        super().__init__(W, j, corrupt)
        s.caller = W.callers.setdefault(W.pro["names"][j - 1], dict(count=s.count, hosts=dict(W.hosts)))
        s.count = s.caller["count"]

    def restart(s):
        super().restart()
        s.joined, s.how = {}, {}
        if not s.keeps("counts over restarts"):
            s.count["set-ups"] = s.count["keys"] = 0

    def fixed(s):
        """The profile that the caller fixed first, and whether both this one and the one that comes in lie outside Theorem 2."""
        one = s.caller.setdefault("one", s.profile)
        return one, 2 not in (one["thm"], s.profile["thm"])

    def same(s):
        one, free = s.fixed()
        return {"one profile": free or dict(s.profile, names=0) == dict(one, names=0), "one list": free or s.profile["names"] == one["names"]}

    def left(s, kind):
        one, free = s.fixed()
        return free or s.count[kind] < one["caps"][kind == "keys"]

    def apart(s, kind): return s.profile["thm"] != 1 or s.caller["hosts"][kind] not in s.profile["holders"]

    @step("su", "hs", "form")
    def join_setup(s, su, hs, form):
        pro = s.profile
        s.need(**{**s.same(), "form of streams": fits(pro["thm"], form), "dealer of a set-up": s.apart("set-up"), "cap on set-ups": s.left("set-ups")})
        s.count["set-ups"] += s.keeps("failed runs count")
        s.joined[su] = dict(hs=pro["holders"] if "4" not in pro["opts"] else hs, f=pro["f"], form=form)
        return True

    @step("su", "terms", "seeds", "pair")
    def store_setup(s, su, terms, seeds, pair):
        s.must(su in s.joined and terms["hs"] == s.joined[su]["hs"] and terms["f"] == s.joined[su]["f"])
        s.need(terms_as_joined=terms["form"] == s.joined[su]["form"])
        s.count["set-ups"] += not s.keeps("failed runs count")
        del s.joined[su]
        s.setups[su] = dict(terms, seeds={U: ("seed", k, su, U, terms["form"]) for U, k in seeds.items()}, pair=pair)
        return True

    @step("salt", "pk", "lanes", "gam", "ring", "su", "pro")
    def dealt(s, **msg):
        pro = s.profile
        s.need(**{"options": not pro["thm"] or set(pro["opts"]) <= set("13"), **s.same(), "dealer of a key": s.apart("key"), "cap on keys": s.left("keys")})
        s.must(msg["su"] is None or msg["su"] in s.setups)
        s.need(form_at_admission=msg["su"] is None or fits(pro["thm"], s.setups[msg["su"]]["form"]), dealer_at_admission=msg["su"] is None or s.apart("set-up"))
        s.count["keys"] += 1
        kid = super().dealt(**msg)
        if kid:
            s.keys[kid]["origins"] = tuple(s.caller["hosts"].values())
        return kid

    @step("kid", "su?")
    def salt(s, **msg):
        if super().salt(**msg) is not None:
            if s.keys[msg["kid"]]["pro"]["thm"] != 2 or not s.keeps("salt as it is"):
                s.newest = s.newest[:2] + (H("salt", s.newest, s.j),)
            return s.newest[2]

    @step("kid", "su", "prep", "out", "counts", "circuit", "spread", "salts", "turn", "S?", "carry?", "told?")
    def join(s, turn, told=None, **msg):
        s.must(msg["kid"] in s.keys and under(turn, len(msg["prep"]) if s.W.C.form == 2 else 1))
        s.need(no_turn=s.keys[msg["kid"]]["pro"]["thm"] != 2 or turn == 0)
        first = super().join(**msg)
        if first is not None:
            rid = H("turn", first, turn)
            s.nonces.update({x: dict(n, mark=("locked", rid)) for x, n in s.nonces.items() if n["mark"] == ("locked", first)})
            s.runs[rid], s.how[H("last", rid)] = dict(s.runs.pop(first), rid=rid), dict(turn=turn, told=told)
            return rid

    @closing
    @step("kid", "S", "message", "coin", "pos")
    def start(s, **msg):
        """List, with a name for the test on kid. With the test dropped the items keep their own kid in all later steps."""
        other = [(s.items[x], s.items[x]["kid"]) for p in [[msg["coin"]], *msg["pos"]] for x in p if s.held(x) and s.items[x]["kid"] != msg["kid"]]
        s.need(kid_of_the_items=not other)
        [it.update(kid=msg["kid"]) for it, _ in other]
        out = super().start(**msg)
        [it.update(kid=kid) for it, kid in other]
        return out

    def garblers(s, it, a, size=None): return garblers(s.W, s.keys[it["kid"]]["pro"], dict(it, **s.how[a[0]]), a[2], size or s.W.f + 1)

    def garble(s, it, a, rng):
        W, out, mine = s.W, {}, None
        C, Gs, P_ = W.C, s.garblers(it, a), s.garblers(it, a, 2 * W.f + 1)
        if s.j in Gs:
            hold = lambda: rng.integers(0, C.last, ceil(256 / log2(C.last)))
            beta, inc, mine = [hold() for _ in C.primes], hold(), [int.from_bytes(rng.bytes(32), "little") for _ in range(C.G)]
            KD = [[s.vec(it, (lab, s.j, p), ceil(256 / log2(p)), p, s.j, True) for lab in ((it["lab"], "K"), (it["lab"][0], "D"))] for p in C.primes]
            keys = [[(KD[i][0] + x * KD[i][1]) % p for x in range(p)] for i, p in enumerate(C.primes)]
            [W.inputs[a, s.j, prime(p), x].add(tuple(ints(keys[i][x]))) for i, p in enumerate(C.primes) for x in range(p)]      # for the judge
            out["first"] = [[((beta[i] + C.share(i, x) * inc + cover(a, s.j, p, x, keys[i][x], C.last)) % C.last).astype(np.int64) for x in range(p)] for i, p in enumerate(C.primes)]
            out["last"] = [mine[W.arc(d)] ^ kval("end", a, s.j, d, ((sum(beta) + d * inc) % C.last).tolist()) for d in range(C.last)]
            out["bundles"] = [{l: s.rho(it, a, s.j, l, b) ^ kval("bundle", a, s.j, l, b, s.rho(it, a, s.j, s.j, b)) for l in it["prep"] if l != s.j} for b in (0, 1)]
            [W.covers[W.named(a, s.j, i, g)].add(mine[i]) for i in range(C.G) for g in Gs]
        if s.j in P_:
            L, out["rows"] = s.lag(it, P_, 0), {}
            for g in Gs:
                x, y = (s.kk(it, (it["lab"], "s", g, b), g) for b in (0, 1))
                for i in range(C.G):
                    out["rows"][i, g] = kmul(L, x ^ kmul(it["bits"][i], y)) ^ s.pad(it, P_, ("row", a, i, g)) ^ (W.cover(a, s.j, i, g, mine[i]) if mine else 0)
        return out

    @step("kid")
    def report(s, kid):
        s.must(kid in s.keys)
        key = s.keys[kid]
        return dict(kid=kid, pk=key["pub"].pk, opts=key["pro"]["opts"], su=key["su"], origins=key["origins"])

    @step("su")
    def report_setup(s, su):
        s.must(su in s.setups)
        return dict(su=su, form=s.setups[su]["form"])


class Outsider(Base):
    """It relies on Theorem 1. It asks each holder on an authentic link, and the coordinator may name the set-up for the second question."""

    def __init__(s, W): super().__init__(W.net, "outsider"); s.W = W

    @step("kid", "pk", "su?")
    def rely(s, kid, pk, su=None):
        keys = [p.report(kid=kid) for p in s.W.p.values()]
        if None in keys or any(r != keys[0] for r in keys) or keys[0]["pk"] != pk:
            raise Refused("base")
        sus = [p.report_setup(su=keys[0]["su"] if su is None or s.keeps("set-up of the key") else su) for p in s.W.p.values()]
        if None in sus or any(r != sus[0] for r in sus):
            raise Refused("base")
        s.need(origins_on_record=not set(keys[0]["origins"]) & set(s.W.all), options_on_record=set(keys[0]["opts"]) <= set("13"), form_on_record=fits(1, sus[0]["form"]))
        return True


class Land(World):
    """The holders, a dealer of keys and a dealer of set-ups, each on a host."""

    def __init__(W, net, make, thm=2, form=None, hosts=(), fall=None, callers=None, **more):
        NOW[0], W.net, W.form, W.fall = W, net, form or ("F" if thm == 2 else "pages"), fall
        W.hosts, W.drawn, W.inputs, W.pros, W.dealer = dict({"key": "apart", "set-up": "apart"}, **dict(hosts)), defaultdict(dict), defaultdict(set), {}, Dealer(W)
        W.callers, W.covers = {} if callers is None else callers, defaultdict(set)
        super().__init__(net, make, **dict(dict(thm=thm, first=0, caps=(9, 9), names=tuple(range(1, more.get("N", 5) + 1))), **more))

    def named(W, a, by, i, g): return a, by * W.forms("garbler in a cover"), i, g * W.forms("owner in a cover")
    def cover(W, a, by, i, g, key): return super().cover(*W.named(a, by, i, g), key)

    def falls(W, j):
        assert len(W.bad) < W.f
        W.p[j].corrupt, W.bad = True, W.bad + (j,)
        return W.drawn[j]

    def setup(W, hs, f=None, admit=False, form=None, fail=False):
        su, f, form = W.rng.bytes(16), f or W.f, form or W.form
        told, form = form if type(form) is tuple else (form, form)      # the form that callers give, and the form that comes with the keys
        if None in [W.p[j].join_setup(su=su, hs=hs, form=told) for j in hs] or fail:
            return None
        x = dict(hs=hs, f=f, form=form, seeds={U: ("seed", W.rng.bytes(32), su, U, form) for U in combinations(hs, f)}, pair={p: W.rng.bytes(32) for p in combinations(W.all, 2)})
        W.setups[su], W.drawn[W.hosts["set-up"]]["seeds"] = x, x["seeds"]
        for j in hs:
            W.p[j].store_setup(su=su, terms=dict(hs=hs, f=f, form=form), seeds={U: k[1] for U, k in x["seeds"].items() if j not in U}, pair={l: x["pair"][min(j, l), max(j, l)] for l in W.all if l != j})
            W.p[j].admitted |= {su} if admit else set()
        return su

    def key(W, deliver=True):
        if W.first is None or W.dealer.start() is None:
            return None
        pro, K, C, salt = W.pro, W.K, W.C, W.rng.bytes(64)
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.all})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(W.f)])
        lanes, gam = [deal(K.s[:1280] % Q, at, Q) for at in pro["lanes"]], deal((C.g * K.gam % PP).astype(object), 0, PP)
        ring = [gdeal(W.rng, K.s % 2 ** C.n, np.full(2816, a), W.f, {j: j for j in W.all}, C.n) for a in pro["slots"]] if len(pro["slots"]) > 1 else []
        W.drawn[W.hosts["key"]]["lane"] = lanes[0]
        if not deliver:
            return True
        W.kids = got = {j: p.dealt(salt=salt, pk=K.pk, lanes=[x[j] for x in lanes], gam=gam[j], ring=[x[j] for x in ring], su=None if W.four else W.first, pro=pro) for j, p in W.p.items()}
        W.pros[got[W.all[-1]]] = pro
        return got[W.all[-1]] if None not in got.values() else None


class Table(Desk):
    """The coordinator. Under Theorem 1 it names turns in rotation."""

    asked = 0

    def ask(c, counts, su=None, mend=None, tell=None, **more):
        W = c.W
        c.asked += 1
        if W.fall and c.asked == W.fall[0]:
            W.falls(W.fall[1])
        su = su or W.su
        prep = W.setups[su]["hs"] if W.four else W.pro["prep"]
        salts = {j: W.p[j].salt(kid=W.kids[j], **(dict(su=su) if W.four else {})) for j in prep}
        turn = c.asked % len(prep) if W.pro["thm"] != 2 and W.C.form == 2 else 0
        req = dict(dict(kid=W.kids[prep[-1]], su=su, prep=prep, out=(), counts=counts, circuit=W.pro["circuit"], spread=False, salts=salts, turn=turn), **more)
        mend and mend(req)
        rids = None not in salts.values() and {W.p[j].join(**req) for j in prep}
        return dict(req, rid=rids.pop()) if rids and len(rids) == 1 and None not in rids else None

    def garblers(c, a): return garblers(c.W, c.W.pros[c.rec[a]["kid"]], c.rec[a], a[2], c.W.f + 1)


points.res, points.kval, batch.res, sign.cover = res, seeded, res, cover
plays.World, plays.Member, plays.Desk = Land, Place, Table
