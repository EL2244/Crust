"""Parts of keys_sums_inputs.py: opening under a mask (proofs/keys.md, Table A). Secrets are linear forms over a small field."""
from _inputs_kit import *


def weight(x, xs):
    """The Lagrange weight at 0 of the place x among the distinct places xs."""
    num = den = 1
    for y in set(xs) - {x}:
        num, den = num * -y % PRIME, den * (x - y) % PRIME
    return num * pow(den, -1, PRIME) % PRIME


def at(poly, x): return sum((c * pow(x, e, PRIME) for e, c in enumerate(poly)), Lin(0))


class Side(Party):
    def forms(s, rule):
        """A rule on how all parties form a value. Cheaters form it as the honest parties do."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def told(s, rule, copy, own):
        """The value that the party forms, or the copy in the message if the rule is dropped."""
        return own if s.keeps(rule) or copy is None else copy

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def hash(s, committee): return flow(64 if s.forms("length of the hash") else 2, "committee", committee)
    def tag(s, key, body): return H(key, body) if s.forms("length of tags") else H(key, body)[:1] + bytes(31)

    def label(s, kid, old, S, new, nonces):
        parts = ("key", kid), ("old list", old), ("S", S), ("committee", new), ("nonces", nonces)
        return flow(64 if s.forms("length of the name") else 2, "move", *[v if s.forms(k + " in the name") else 0 for k, v in parts])

    def link(s, ss, name, frm, to):
        """The value that hides a point and the key that tags it."""
        label = name if s.forms("name in the link") else 0, frm if s.forms("dealer in the link") else 0, to
        return s.net.stream(ss, 1, "hide", label)[0], s.net.F(ss, "tag", label)

    def seal(s, ek, coins, sk, name, frm, to, value):
        ct, ss = s.net.encaps(ek, coins)
        hide, key = s.link(ss, name, frm, to)
        x = dict(ct=ct, body=value + hide, tag=s.tag(key, value + hide))
        return dict(x, name=name, frm=frm, to=to, sig=s.net.sign(sk, "point", name, frm, to, x))

    def fit(s, new, step): s.need(**{"distinct newcomers " + step: len(set(new["keys"])) == len(new["keys"]), "threshold " + step: 1 <= new["T"] <= len(new["keys"])})


class Old(Side):
    """The store holds shares, the list with its keys, pair keys and a lasting seed. Runs live in memory."""

    def __init__(s, net, me, corrupt):
        Party.__init__(s, net, ("old", me), corrupt)
        s.me, s.share, s.pair, s.words, s.runs, s.lasting = me, {}, {}, [], {}, s.fresh()
        s.sk, s.vk = net.pair("sig")

    @step("kid", "S", "new", "strangers?")
    def start(s, kid, S, new, strangers=None):
        words = [w for w in s.words if w[0] == "give" or not s.keeps("word names the role")]
        words = words if s.keeps("one word names both") else [(0, a[1], b[2]) for a in words for b in words]
        s.need(word=any((w[1] == kid or not s.keeps("word names the key")) and (w[2] == s.hash(new) or not s.keeps("word names the committee")) for w in words))
        s.fit(new, "at start")
        s.form(kid in s.share and s.me in S)
        s.need(size_of_S=len(S) >= s.T, distinct_S=rising(S), members=set(S) <= set(s.members))
        pair = s.told("pair keys from the record", strangers, {}) | s.pair[kid]
        s.form(set(S) - {s.me} <= set(pair))
        nonce = s.fresh() if s.forms("fresh nonce") else H(s.lasting, "nonce")
        s.runs[nonce] = dict(kid=kid, S=S, new=new, pair=pair, opened=False)
        return nonce

    @step("run", "nonces", "degree?", "places?", "links?", "dealers?")
    def deal(s, run, nonces, degree=None, places=None, links=None, dealers=None):
        r = s.runs.get(run)
        s.form(r and len(nonces) == len(r["S"]))
        s.need(one_dealing="name" not in r, own_nonce=nonces[r["S"].index(s.me)] == run)
        new, out = r["new"], []
        r.update(name=s.label(r["kid"], s.desc, r["S"], new, nonces), mask=Lin(0), seed=None, coins=[])
        if s.me not in s.told("all deal", dealers, r["S"]):
            return out
        r["seed"] = s.fresh() if s.forms("fresh mask") else s.net.F(s.lasting, "mask")
        poly = s.net.stream(r["seed"], s.told("degree", degree, new["T"] - 1) + 1, "mask")
        r["mask"], n = poly[0], len(new["keys"])
        for i, x, ek in zip(range(1, n + 1), s.told("places", places, range(1, n + 1)), s.told("link keys", links, new["keys"]), strict=True):
            r["coins"].append(s.fresh())
            out.append(s.seal(ek, r["coins"][-1], s.sk, r["name"], s.me, i, at(poly, x)))
        return out

    @step("run", "S?", "factor?", "nonces?")
    def open(s, run, S=None, factor=None, nonces=None):
        r = s.runs.get(run)
        s.form(r)
        s.need(dealt_first="name" in r, once=not r["opened"])
        if "name" not in r:
            s.form(nonces)
            r.update(name=s.label(r["kid"], s.desc, r["S"], r["new"], nonces), mask=Lin(0), seed=None, coins=[])
        S = s.told("S is kept", S, r["S"])
        s.form(s.me in S and set(S) - {s.me} <= set(r["pair"]))
        label, ring = r["name"] if S == r["S"] else (r["name"], S), sorted(set(S))
        near = {ring[(ring.index(s.me) + e) % len(ring)] for e in (-1, 1)}
        peers = [j for j in ring if j != s.me and (s.forms("all pairs") or j in near)] if s.forms("pads") else []
        pad = sum((s.net.stream(r["pair"][j], 1, "pad", label)[0] * (1 if s.me < j else -1) for j in peers), Lin(0))
        y = s.share[r["kid"]] * s.told("weights", factor, weight(s.me, S)) - r["mask"] + pad
        r["opened"] = True
        r.update(dict(mask=Lin(0), seed=None) if s.keeps("mask is erased") else {})
        r.update(dict(coins=[]) if s.keeps("links are erased") else {})
        return y

    def restart(s): s.words, s.runs = [], {}

    def leave(s, own=True):
        """A word of the caller, on the own committee or on a move that is given up. In the first case a later read shows what is left."""
        s.words = []
        if s.keeps("runs end"):
            s.runs = {}
        if not own and s.keeps("others keep their shares"):
            return
        s.share = {}
        if s.keeps("pair keys go"):
            s.pair = {}
        if s.keeps("signing keys go"):
            s.sk = bytes(32)
        held = [x for r in s.runs.values() for x in [r.get("seed"), *r.get("coins", [])]]
        s.net.tell(s.lasting, s.sk, *[k for ks in s.pair.values() for k in ks.values()], *[x for x in held if x])


class New(Side):
    def __init__(s, net, me, corrupt):
        Party.__init__(s, net, ("new", me), corrupt)
        s.me, s.share, s.word, s.spent, s.last, s.left = me, {}, None, False, None, []
        s.dk, s.ek = net.pair("kem")
        if corrupt:
            net.tell(s.dk)

    @step("S", "nonces", "points", "o", "strangers?")
    def take(s, S, nonces, points, o, strangers=None):
        s.form(s.word and len(S) == len(nonces))
        s.need(word_is_spent=not s.spent)
        kid, old, new = s.word
        s.fit(new, "at take")
        s.form(1 <= old["T"] <= len(old["keys"]))
        s.need(distinct_old_keys=len(set(old["keys"].values())) == len(old["keys"]))
        s.need(size_at_a_newcomer=len(S) >= old["T"], distinct_at_a_newcomer=rising(S), members_at_a_newcomer=set(S) <= set(old["keys"]))
        keys, name = s.told("old keys from the word", strangers, {}) | old["keys"], s.label(kid, old, S, new, nonces)
        s.form(all(p["frm"] in keys and p["to"] == s.me for p in points) and rising([p["frm"] for p in points]))
        s.need(all_points={p["frm"] for p in points} == set(S))
        names = [s.told("name on points", p["name"], name) for p in points]
        s.need(signed_points=all(s.net.valid(keys[p["frm"]], p["sig"], "point", x, p["frm"], s.me, {k: p[k] for k in ("ct", "body", "tag")}) for p, x in zip(points, names)))
        secrets = [s.net.decaps(s.dk, p["ct"]) for p in points]
        s.left += secrets * (not s.keeps("no secret is kept"))
        links = [s.link(ss, x, p["frm"], s.me) for ss, p, x in zip(secrets, points, names)]
        s.need(tags=all(p["tag"] == s.tag(key, p["body"]) for p, (_, key) in zip(points, links)), no_replacement=(kid, name) not in s.share)
        s.share[kid, name] = s.last = o + sum((p["body"] - hide for p, (hide, _) in zip(points, links)), Lin(0))
        s.spent = True
        s.net.show(s.last) if s.corrupt else None
        return True

    def leave(s, confirmed=True):
        """A word of the caller, after a later sharing or when the move is given up. A filed share has been reported. A later read shows what is left."""
        if not confirmed and s.share and s.keeps("no leave after a report"):
            return
        (s.keeps("link keys go") and (s.share or s.keeps("with no share too"))) or s.net.tell(s.dk)
        s.net.show([x for x in s.share.values() if x is not s.last] * (not s.keeps("all shares go")))
        s.net.tell(*s.left)
        s.share, s.word, s.dk = {}, None, bytes(32)


class World:
    """An old committee with the protected key A and a key B that the adversary knows, a fit committee X, and committees Y and Z of cheaters."""

    def __init__(w, net, N=3, T=2, bad=(3,), newN=3, newT=2):
        w.net, w.old, w.s = net, {j: Old(net, j, j in bad) for j in range(1, N + 1)}, net.secret(1)[0]
        hidden, known = net.rng.bytes(32), net.rng.bytes(32)
        net.tell(known)
        polys = dict(A=[w.s, *net.stream(hidden, T - 1, "A")], B=list(net.stream(known, T, "B")))
        for j, p in w.old.items():
            p.T, p.members, p.share = T, list(w.old), {k: at(f, j) for k, f in polys.items()}
            net.show(p.share) if p.corrupt else None
            p.pair = dict(A={}, B={})
            for k, i in [(k, i) for k in polys for i in range(1, j)]:
                p.pair[k][i] = w.old[i].pair[k][j] = net.rng.bytes(32)
                p.forms("fresh pair keys") or net.rule((p.lasting, w.old[i].lasting), p.pair[k][i])
                net.tell(*[p.pair[k][i]] * (p.corrupt or w.old[i].corrupt))
        w.desc = dict(T=T, keys={j: p.vk for j, p in w.old.items()})
        for p in w.old.values():
            p.desc = w.desc
        w.new = {c: [New(net, i, c != "X" or i > newN - newT + 1) for i in range(1, newN + 1)] for c in "XYZ"}
        w.com = {c: dict(T=newT, keys=[p.ek for p in ps]) for c, ps in w.new.items()}

    def say(w, j, kid, c, role="give"): w.old[j].words.append((role, kid, w.old[j].hash(w.com[c])))
    def name(w, kid, S, c, nonces, old=None): return w.new["Y"][0].label(kid, old or w.desc, S, w.com[c], nonces)

    def join(w, c, kid):
        for p in w.new[c]:
            p.word, p.spent = (kid, w.desc, w.com[c]), False

    def ask(w, j, what, **msg): return w.net.show(getattr(w.old[j], what)(**msg))

    def run(w, S, c, kid="A", who=None, start=(), deal=(), open_=(), stop=None):
        """The parties of who (all of S if none) run the steps. Absent parties get a nonce of the coordinator."""
        who = who or sorted(set(S))
        own = {j: w.ask(j, "start", kid=kid, S=S, new=w.com[c], **dict(start)) for j in who}
        r = dict(own=own, nonces=[own.get(j) or bytes(32) for j in S], points=[], y={})
        for j in who if stop != "start" else ():
            r["points"] += w.ask(j, "deal", run=own[j], nonces=r["nonces"], **dict(deal)) or []
        for j in who if not stop else ():
            r["y"][j] = w.ask(j, "open", run=own[j], **dict(open_))
        return r

    def hand(w, c, S, nonces, points, o, **more):
        """Gives each newcomer its points and o. The value that they then share, read at the honest ones first, or None."""
        ok = [p.take(S=S, nonces=nonces, points=sorted((x for x in points if x["to"] == p.me), key=lambda x: x["frm"]), o=Lin(0) if o is None else o, **more) for p in w.new[c]]
        good = [p for p, k in zip(w.new[c], ok) if k][:w.com[c]["T"]]
        if len(good) < w.com[c]["T"] or good[0].corrupt:
            return None
        return sum((p.last * weight(p.me, [g.me for g in good]) for p in good), Lin(0))

    def forge(w, j, name, c, sk=None):
        """Points of a dealing of the adversary in the name of j."""
        seed, out = w.net.rng.bytes(32), []
        w.net.tell(seed)
        poly = w.net.stream(seed, w.com[c]["T"], "false")
        for i, ek in enumerate(w.com[c]["keys"], 1):
            coins = w.net.rng.bytes(32)
            w.net.tell(coins)
            out.append(w.new["Y"][0].seal(ek, coins, sk or bytes(32), name, j, i, at(poly, i)))
        return out

    def copy(w, x, name, j, sk):
        """A point of another dealer, signed again in the name of j."""
        return dict(x, name=name, frm=j, sig=w.net.sign(sk, "point", name, j, x["to"], {k: x[k] for k in ("ct", "body", "tag")}))

    def fixes(w, *more):
        n = len(w.net.forms)
        w.net.forms += more
        out = w.net.fixes()
        del w.net.forms[n:]
        return out

    def key(w): return w.net.fixes() == 1
    def multiple(w, v): return v is not None and not w.key() and w.fixes(v) == 1 and w.fixes(v - w.s) == 1
    def planted(w, v): return v is not None and w.fixes(v) == 0 and w.fixes(v + w.s) == 1
    def hidden(w, v): return v is not None and not w.key() and w.fixes(v - w.s) == 0 and not w.planted(v - w.s)
