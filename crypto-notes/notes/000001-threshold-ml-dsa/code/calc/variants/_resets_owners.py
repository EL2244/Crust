"""A process of resets_owners_inputs.py: Serac and Frazil under links (Table B). Runs of links and the rounds of a batch are those of resets_links_inputs.py."""
from _resets_links_plays import *

MINE = {"pool lid", "nonce lid", "block lid", "kit lid", "serac lid", "step pads", "step tags", "release pads", "hand link",
        "list attempts", "list kits", "list lid", "list pads", "list tags", "commit link", "erase lists"}
PARTS = []      # runs in which some sums on the key showed, and not all


class Owners(World):
    """Keys that open once the view fixes a form, ideal verdicts, and the budget of a free set."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.gates, n.reject, n.desk, n.masks, n.hidden, n.answers, n.room = {}, set(), {}, [], [], [], 1

    def shut(n, forms, keys, *label):
        out = H("shut", forms, keys, label)
        n.gates.setdefault(out, (forms, keys))
        return out

    def can(n, form):
        more = True
        while more:
            known = n.close()
            new = [k for k, (forms, keys) in n.gates.items() if k not in known and all(x in known for x in keys) and all(World.can(n, x) for x in forms)]
            n.tell(*new)
            more = bool(new)
        return World.can(n, form)

    def bit(n, attempt): return int(attempt not in n.reject)
    def noise(n, kid, who, *label): return sum(n.one(n.F(n.stores[j][0]["kept"], "own", j, kid), "noise", *label) for j in who)      # for judges

    def sums_on_key(n):
        """The number of independent sums on the coefficients of the key that the view fixes."""
        n.can(n.key)
        pivots = {}
        for x in n.keys:
            r = n.rest(x, n.basis()[0], {**n.basis()[1], **pivots})
            if r:
                pivots[max(r)] = {k: v * pow(r[max(r)], -1, PRIME) % PRIME for k, v in r.items()}
        return len(n.keys) - len(pivots)

    def won(n, f):
        """All coefficients in the lanes of Frazil. In Serac those in all blocks, or that in the response, since t gives one part of the key from the other."""
        got = n.sums_on_key()
        PARTS.extend([got] * (n.covered(f) and 0 < got < len(n.keys)))
        return n.covered(f) and (got == len(n.keys) or n.key not in n.keys and n.can(n.key))

    def covered(n, f):
        names = [r for r, (prep, _) in n.names.items() if all(n.holds.get((j, r)) for j in prep if j not in n.fallen)]
        return len(n.fallen) <= f and all(sum(n.safe(j, r) for j in n.names[r][1]) >= (n.room if r != n.born else 1) for r in names)


def openers(pro, S): return [S] if pro["kind"] == "serac1" else [sorted(S[(b + t) % len(S)] for t in range(len(S) // 2 + 1)) for b in range(len(S))]
def panel(pro, prep, a): return sorted(prep[(a + t) % len(prep)] for t in range(pro["f"] + 1))
def mask(c, u, gam, r): return c * u + c * c * gam + r
def lanes(pro): return range(pro["T"] - pro["f"] if pro["kind"] == "frazil" else 0)
def blocks(pro): return range(dict(frazil=0, serac1=1, serac2=pro["T"])[pro["kind"]])
def lane_label(t): return (t,) * (t > 0)      # the label of the coefficient of the key in lane t


def unit(xs, x, at):
    """The value at the point at of the polynomial that is 1 at x and 0 at the other points of xs."""
    out = 1
    for y in xs:
        if y != x:
            out = out * (at - y) * pow(x - y, -1, PRIME) % PRIME
    return out


def ends_attempt(f):
    """A refusal in a step of Serac closes the attempts that have left the state ready."""
    @functools.wraps(f)
    def run(s, **msg):
        try:
            return f(s, **msg)
        except Refused:
            s.mem["items"] = {k: x for k, x in s.mem["items"].items() if x["kind"] != "attempt" or x["state"] == "ready"}
            raise
    return run


class Holder(Proc):
    def empty(s): return dict(super().empty(), lists={})
    def keeps(s, rule): return super().keeps(rule) if rule in MINE else not s.corrupt      # rules of the other toy are never dropped here
    def forms(s, rule): return super().forms(rule) if rule in MINE else True

    def erase(s):
        super().erase()
        if s.keeps("erase lists"):
            s.mem["lists"] = {}

    def names(s):
        m = s.mem
        held = list(m["items"].values()) + [x["kit"] for x in m["items"].values() if "kit" in x] + [x for L in m["lists"].values() for x in [L["coin"], *sum(L["held"], ())]]
        return {x["rid"] for x in held} | ({m["batch"]["rid"], *m["batch"].get("from", ())} if m["batch"] else set())

    def mine(s, l, *label): return sum(phi(U, s.name) * s.net.one(k, U, *label) for U, k in s.store["seeds"].items() if l not in U)   # a point of a value known to l
    def told(s, *label): return sum(s.net.one(k, U, *label) for U, k in s.store["seeds"].items())                                       # the value, at its owner
    def lane(s, t, *label): return sum(unit([-t - 1, *(u + 1 for u in U)], -t - 1, s.name + 1) * s.net.one(k, U, *label) for U, k in s.store["seeds"].items())   # a point of a value that lies at -t - 1
    def own(s, kid, *label): return s.net.one(s.net.F(s.store["kept"], "own", s.name, kid), *label)
    def lay(s, rule, lid, kid, l): return s.layer(lid, kid, l) if s.forms(rule) else s.net.F(s.lasting(l), "layer", s.ends(None, l), kid)
    def pads(s, rule, lid, kid, among, *label): return sum((1 if s.name < l else -1) * s.net.one(s.lay(rule, lid, kid, l), kid, lid, *label) for l in among if l != s.name)
    def hand(s, lid, kid, h, l, *place): return s.net.one(s.lay("hand link", lid, kid, l if h == s.name else h), "hand", kid, lid, h, l, place)
    def held(s, name, kind, kid, S=None):
        x = s.mem["items"].get(name)
        s.base(x and x["kind"] == kind and x["kid"] == kid and s.same(x) and (S is None or x["guards"] == S))
        return x

    @step("kid", "lid", "prep", "guards", "prog", "carried", "salts")
    def join(s, kid, lid, prep, guards, prog, carried, salts):
        if prog == "key":
            return Proc.join(s, kid=kid, lid=lid, prep=prep, guards=guards, prog=prog, carried=carried, salts=salts)
        a, pro, items = s.mem["salt"], s.pro, s.mem["items"]
        s.base(a and not s.mem["batch"] and salts.get(s.name) == a["salt"] and (kid, lid) == (a["kid"], a["lid"]) and s.same(a) and set(salts) == set(prep) and s.share(kid))
        s.base(prep == list(range(s.store["size"])) and rising(guards) and set(guards) <= set(prep) and (len(guards) == pro["T"] if pro["named"] else guards == prep))
        s.base(prog == "stock" if pro["kind"] == "frazil" else prog in ("pool", "nonce", "attempt"))
        s.listed(lid, prep)
        want = {"nonce": ["pool"] * (pro["kind"] == "serac1"), "attempt": ["nonce", "block"][:len(carried)] or ["nonce"]}.get(prog, [])
        s.base(len(carried) == len(want))
        got = {kind: s.held(name, kind, kid, guards) for name, kind in zip(carried, want) if kind != "nonce" or s.name in guards}   # a helper holds no nonce
        s.need(**{kind + "_lid": x["lid"] == lid for kind, x in got.items()})
        rid = H("name", s.store["name"], kid, lid, prep, guards, prog, carried, salts)
        macs = {v: s.mac("join", lid, v, rid, s.name, v) for v in prep if v != s.name}
        if prog == "attempt":
            s.mem["items"] = {k: x for k, x in items.items() if k not in carried and x.get("nonce") not in carried and x.get("block") not in carried}
        s.mem.update(salt=None, batch=dict(rid=rid, kid=kid, lid=lid, prep=prep, guards=guards, prog=prog, g=rid, r=0, got=[], mark=a["mark"], xi=None, born=None, carried=carried, items=got))
        s.mem["batch"]["from"] = [x["rid"] for x in got.values()]
        s.net.names[rid] = prep, set(guards)
        s.net.hold(s, rid)
        if s.mem["links"].get(lid, {}).get("secret"):
            s.net.formed[s.name, s.pid, rid] = s.pid, lid
        return dict(macs=macs, note=None)

    @step("total")
    @closes("batch")
    def verdict(s, total):
        b, m = s.mem["batch"], s.mem
        s.base(b and "own" in b and s.same(b) and total + b["own"] == 0)
        g, rid, kid, lid, S, sent = b["g"], b["rid"], b["kid"], b["lid"], b["guards"], {}
        m["batch"] = None
        if b["prog"] == "key":
            s.store["shares"][H("keyname", g)] = dict(s=s.src("s", rid), lanes=[s.lane(t, "s", rid, *lane_label(t)) for t in lanes(s.pro)], low=[s.src("s2", rid, x) for x in blocks(s.pro)], gam=s.src("gam", rid), rid=rid, pro=s.pro)
            return g
        keep = lambda kind, **more: {**{k: b[k] for k in ("kid", "lid", "prep", "guards", "mark", "rid")}, "kind": kind, **more}
        signer, first, L = s.name in S, s.pro["kind"] == "serac1", lagrange(b["prep"], s.name)
        deposit = lambda x, *place: sent.update({place: L * x + sum(s.hand(lid, kid, s.name, l, g, *place) for l in S)})
        if b["prog"] == "pool":
            if first:
                m["items"][g, "pool"] = keep("pool")
            for i in range(2):
                if signer:
                    m["items"][g, "kit", i] = keep("kit", i=i, pool=(g, "pool"))
                elif first:
                    deposit(s.net.times(s.src("lam", rid), s.src("r", rid, i)), "r", i)
                    for v in S:
                        deposit(s.net.times(s.src("f", rid, i, v), s.src("a", rid, i)), "fa", i, v)
            if first and not signer:
                deposit(s.src("lam", rid), "lam")
                deposit(s.net.times(s.src("lam", rid), s.share(kid)["gam"]), "gam")
        elif b["prog"] == "nonce":
            if signer:
                m["items"][g, "nonce"] = keep("nonce", pool=b["carried"][0] if first else None)
            elif first:
                deposit(s.net.times(s.src("lam", b["items"]["pool"]["rid"]), s.src("u", rid)), "u")
        elif b["prog"] == "attempt":
            block = b["carried"][1] if len(b["carried"]) > 1 else (g, "block")
            m["items"][block] = b["items"].get("block") or keep("block")
            if signer:
                m["items"][b["carried"][0]] = b["items"]["nonce"]
                m["items"][g, "attempt"] = keep("attempt", nonce=b["carried"][0], block=block, state="ready")
        else:
            for a in range(2):
                who = panel(s.pro, b["prep"], a)
                for t in lanes(s.pro) if s.name in who else ():
                    sent["e", a, t] = s.own(kid, "noise", rid, a, t) - lagrange(who, s.name) * s.src("mu", rid, a, t) + s.pads("commit link", lid, kid, who, "commit", g, a, t)
                if signer:
                    m["items"].update({(g, "attempt", a): keep("attempt", i=a, state="committed"), (g, "kit", a): keep("kit", i=a, state="free"), (g, "coin", a): keep("coin", i=a, state="free")})
        return dict(g=g, sent=sent)

    # Serac after the message
    def flight(s, attempt, state):
        at = s.mem["items"].get(attempt)
        s.base(at and at.get("state") == state and s.same(at))
        return at, at["use"], at["kid"], at["guards"]

    def closed(s, at, terms, i):
        """The message of a step, under its seal in the second kind."""
        if s.pro["kind"] == "serac1":
            return dict(terms=terms, tags={})
        tag = lambda a, b: s.net.F(s.lay("step tags", at["use"], at["kid"], b if a == s.name else a), "seal-tag", at["kid"], at["use"], at["d"], i, a, b)
        key = seal_key(s.net, False, at["guards"], s.name, [tag(l, s.name) for l in at["guards"] if l != s.name], i, at["d"])
        return dict(terms={k: x + s.net.one(key, k) for k, x in terms.items()}, tags={l: tag(s.name, l) for l in at["guards"] if l != s.name})

    @step("attempt", "message", "lid?")
    @ends_attempt
    def begin(s, attempt, message, lid=None):
        at = s.mem["items"].get(attempt)
        s.base(at and at.get("state") == "ready" and s.same(at) and (at["kid"], message) in s.mem["approved"] and s.pro["kind"] != "frazil")
        at.update(state="top", message=message, use=at["lid"] if lid is None or s.keeps("serac lid") else lid, d=H("view", attempt, message))
        s.listed(at["use"], at["prep"])
        return s.closed(at, {b: lagrange(O, s.name) * s.src("W", at["rid"], b) + s.pads("step pads", at["use"], at["kid"], O, "top", at["d"], b) for b, O in enumerate(openers(s.pro, at["guards"])) if s.name in O}, 0)

    @step("attempt", "tops", "kit")
    @ends_attempt
    def stage(s, attempt, tops, kit):
        at, lid, kid, S = s.flight(attempt, "top")
        k, nonce, block = s.held(kit, "kit", kid, S), s.held(at["nonce"], "nonce", kid), s.held(at["block"], "block", kid)
        s.base(len(tops) == len(openers(s.pro, S)) and (s.pro["kind"] != "serac1" or k["pool"] == nonce["pool"]))
        s.need(kit_lid=k["lid"] == at["lid"])
        c, share = number("c", at["message"], tops), s.share(kid)
        del s.mem["items"][kit], s.mem["items"][at["block"]]
        at.update(state="mask", kit=k, c=c, tops=tops, low=block["rid"], d=H("kit", H("reply", at["d"], tops), kit))
        terms = {b: lagrange(O, s.name) * (s.src("x", block["rid"], b) - c * share["low"][b]) + s.pads("step pads", lid, kid, O, "stage", at["d"], b) for b, O in enumerate(openers(s.pro, S)) if s.name in O}
        terms["D"] = lagrange(S, s.name) * mask(c, s.src("u", nonce["rid"]), share["gam"], s.src("r", k["rid"], k["i"])) + s.pads("step pads", lid, kid, S, "mask", at["d"])
        return s.closed(at, terms, 1)

    def response(s, at, d, key):
        z = lagrange(at["guards"], s.name) * (s.src("y", at["y"]) + at["c"] * s.share(at["kid"])["s"]) + s.own(at["kid"], "noise", at["rid"]) + s.pads("release pads", at["use"], at["kid"], at["guards"], "response", d)
        return z if key is None else z + s.net.one(s.net.shut([key], [], "lock", d, s.name))

    @step("attempt", "lows", "D")
    @ends_attempt
    def release(s, attempt, lows, D):
        at, lid, kid, S = s.flight(attempt, "mask")
        nonce, k, c, share, n = s.held(at["nonce"], "nonce", kid), at["kit"], at["c"], s.share(kid), s.net
        s.base(len(lows) == len(at["tops"]))
        del s.mem["items"][at["nonce"]]
        vw = H("reply", at["d"], lows, D)
        at.update(state="answer", d=vw, y=nonce["rid"])
        public = number("w", vw) * (1 - n.bit(attempt)) - D
        gap = mask(c, s.src("u", nonce["rid"]), share["gam"], s.src("r", k["rid"], k["i"])) + public
        if s.pro["kind"] == "serac1":
            s.held(k["pool"], "pool", kid, S)
            hand = lambda g, *place: sum((s.hand(lid, kid, h, s.name, g, *place) for h in at["prep"] if h not in S), Lin())
            gp = k["pool"][0]
            back = c * hand(at["nonce"][0], "u") + c * c * hand(gp, "gam") + hand(gp, "r", k["i"]) + n.times(hand(gp, "lam"), public)
            return lagrange(at["prep"], s.name) * n.times(s.src("lam", k["rid"]), gap) - lagrange(S, s.name) * s.src("a", k["rid"], k["i"]) - back + s.pads("release pads", lid, kid, S, "open", vw)
        for b in range(len(lows)):
            gap += number("w", vw, b, 0) * (s.src("W", at["rid"], b) - at["tops"][b]) + number("w", vw, b, 1) * (s.src("x", at["low"], b) - c * share["low"][b] - lows[b])
        keepers = S[:s.pro["f"] + 1]
        del s.mem["items"][attempt]
        return dict(keys={i: lagrange(S, s.name) * (s.mine(i, "key", vw, i) + n.times(s.src("blind", vw, i), gap)) + s.pads("release pads", lid, kid, S, "release", vw, i) for i in keepers},
                    z=s.response(at, vw, s.told("key", vw, s.name) if s.name in keepers else None))

    @step("attempt", "e")
    @ends_attempt
    def answer(s, attempt, e):
        at, lid, kid, S = s.flight(attempt, "answer")
        k, n, d = at["kit"], s.net, H("opened", at["d"], e)
        del s.mem["items"][attempt]
        key, a = s.own(kid, "key", d), s.src("a", k["rid"], k["i"])
        term = lambda i: n.times(s.src("f", k["rid"], k["i"], i), lagrange(S, s.name) * e + lagrange(at["prep"], s.name) * a) - sum(s.hand(lid, kid, h, s.name, k["pool"][0], "fa", k["i"], i) for h in at["prep"] if h not in S)
        return dict(keys={i: term(i) + (key if i == s.name else 0) + s.pads("release pads", lid, kid, S, "answer", d, i) for i in S}, z=s.response(at, d, key))

    # Frazil in three rounds
    @step("attempt", "w")
    def take(s, attempt, w):
        at = s.mem["items"].get(attempt)
        s.base(at and at.get("state") == "committed" and s.same(at) and len(w) == 32)
        at.update(state="free", w=w)
        return True

    @step("kid", "signers", "mu", "coin", "places", "lid?")
    def open_list(s, kid, signers, mu, coin, places, lid=None):
        m, S = s.mem, signers
        m["lists"].pop(coin, None)
        s.base(s.pro["kind"] == "frazil" and rising(S) and len(S) == s.pro["T"] and s.name in S and (kid, mu) in m["approved"] and 1 <= len(places) <= 16 and len(set(sum(places, ()))) == 2 * len(places))
        named = S if s.pro["named"] else None
        k, got = s.held(coin, "coin", kid, named), [(s.held(a, "attempt", kid, named), s.held(x, "kit", kid, named)) for a, x in places]
        s.base(all(x["state"] == "free" for x in sum(got, ())))
        s.need(list_attempts=all(a["lid"] == k["lid"] for a, _ in got), list_kits=all(x["lid"] == k["lid"] for _, x in got))
        use = k["lid"] if lid is None or s.keeps("list lid") else lid
        s.listed(use, S)
        d = H("list", kid, S, mu, coin, [(a, x["w"], b) for (a, b), (x, _) in zip(places, got)])
        out = lagrange(S, s.name) * s.src("coin", k["rid"], k["i"]) + s.pads("list pads", use, kid, S, d, "coin")
        for x in [coin, *sum(places, ())]:
            del m["items"][x]
        m["lists"][coin] = dict(kid=kid, S=S, mu=mu, use=use, d=d, d1=d, coin=k, places=places, held=got, told=None, cs=[], done=0, ch=None, mark=k["mark"])
        return out

    @step("coin", "count", "reply")
    def go_on(s, coin, count, reply):
        L, n, me = s.mem["lists"].pop(coin, None), s.net, s.name
        s.base(L and s.same(L))
        kid, S, lid, share, first = L["kid"], L["S"], L["use"], s.share(L["kid"]), L["told"] is None
        due = range(L["done"], len(L["cs"]))
        s.base(len(L["cs"]) + count <= len(L["places"]) and (count > 0 or due) and len(reply) == (1 if first else len(due)))
        if first:
            L["told"] = reply[0]
        new = range(len(L["cs"]), len(L["cs"]) + count)
        L["cs"] += [number("c", L["mu"], L["told"], L["d1"], i, L["held"][i][0]["w"]) for i in new]
        d = L["d"] = H("step", L["d"], count, L["cs"], reply)
        term = lambda x, *label: lagrange(S, me) * x + s.pads("list pads", lid, kid, S, d, *label)
        of = lambda x: (x["rid"], x["i"])
        v = lambda i: mask(L["cs"][i], s.src("u", *of(L["held"][i][0])), share["gam"], s.src("r", *of(L["held"][i][1])))
        out = dict(keys={}, keepers={}, bodies={}, masks={i: term(v(i), "mask", i) for i in new})
        if due and L["ch"] is None:
            tag = lambda a, b: n.one(s.lay("list tags", lid, kid, b if a == me else a), "seal", kid, lid, d, a, b)
            gap = s.src("coin", *of(L["coin"])) - L["told"]
            out["keys"] = {l: term(s.mine(l, "xi", *of(L["coin"]), l) + n.times(s.src("lam", *of(L["coin"]), l), gap), "keys", l) + (tag(me, l) if l != me else 0) for l in S}
            L["ch"] = n.shut([s.told("xi", *of(L["coin"]), me) + sum(tag(l, me) for l in S if l != me)], [], "chain", d, me)
        if due:
            lead = of(L["held"][due[0]][1])
            out["keepers"] = {g: term(s.mine(g, "xk", *lead, g) + sum(n.times(s.src("lk", *of(L["held"][i][1]), g), v(i) - reply[i - due[0]]) for i in due), "keepers", g) for g in S[:s.pro["f"] + 1]}
            if me in out["keepers"]:
                L["ch"] = n.shut([s.told("xk", *lead, me)], [L["ch"]], "keeper")
        for i in due:
            at, kit = L["held"][i]
            body = {l: term(s.mine(l, "sigma", *of(kit), l) + n.bit(L["places"][i][0]) * s.mine(l, "delta", *of(kit), l), "body", i, l) for l in S}
            low = s.told("sigma", *of(kit), me)
            point = sum(unit([-x - 1 for x in lanes(s.pro)], -t - 1, me + 1) * (s.lane(t, "mu", *of(at), t) + L["cs"][i] * share["lanes"][t]) for t in lanes(s.pro))
            body["Z"] = point + n.one(n.shut([low + s.told("delta", *of(kit), me)], [], "lock", d, i, me, L["places"][i][1]))
            out["bodies"][i] = {x: y + n.one(n.F(L["ch"], "body", d, i), x) for x, y in body.items()}
            L["ch"] = n.shut([low], [L["ch"]], "reject")
        L["done"] = len(L["cs"]) - count
        s.mem["lists"][coin] = L
        return out

    @step("coin", "position", "key")
    def show(s, coin, position, key):
        L = s.mem["lists"].pop(coin, None)
        s.base(L and s.same(L) and 0 <= position < L["done"])
        kit = L["held"][position][1]
        s.base(key == s.told("sigma", kit["rid"], kit["i"], s.name) + s.told("delta", kit["rid"], kit["i"], s.name))
        for i in range(position + 1, len(L["places"])):
            s.mem["items"][L["places"][i][0]] = L["held"][i][0]
            if i >= len(L["cs"]):
                s.mem["items"][L["places"][i][1]] = L["held"][i][1]
        return True
