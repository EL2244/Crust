"""The parties for moulin_options_faults_inputs.py. A build is a dict with a name and the maps in which it differs. A fault is a map that strikes once."""
from _moulin_options_parts import *

LIFE = 10
first = lambda options, three, release: "moulin-%s-1" % ("3" if three else "m") + "".join("+%d" % o for o in sorted(options)) + (release if 12 in options else "")
tag = lambda key, *a: flow(32, "echo", key, a)
pack = lambda x, tags: np.asarray(x, np.int64).tobytes() + b"".join(tags[j] for j in sorted(tags))
form = lambda ok: ok or fail("form")


def fail(why): raise Refused(why)


class Holder(Party):
    def __init__(s, net, j, corrupt, store, options, three, build):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.options, s.three, s.build, s.f = j, store, options, three, build, store["f"]
        s.B, s.approvals, s.faults, s.builds = {}, [], {}, net.builds

    def quirk(s, name, x, *a): return s.build.get(name, lambda x, *a: x)(x, *a)
    def fault(s, name, x, *a): return s.faults.pop(name, lambda x, *a: x)(x, *a)
    def release(s): return s.build["name"] if 12 not in s.options or s.builds("release from the build") else s.store["release"]
    def others(s, B): return [l for l in B["S"] if l != s.j]

    def live(s, bid, stage):
        B = s.B.pop(bid, None)                                   # a refusal drops the batch
        if not B or (B["at"] != stage if stage else B["at"] < 8):
            s.B.update({bid: B} if B else {})
            fail("held")
        if 10 in s.options:
            s.need(expiry=s.net.now - B["born"] <= LIFE)
        return B

    def echo(s, B, bid, label, x, stage, **more):
        B.update(at=stage, label=label, own=x)
        s.B[bid] = B
        s.net.public[s.j] = dict(label=label, th=B["th"])
        tagged = {k: v for k, v in x.items() if k not in B.get("bare", ())}
        return dict(x=x, tags={l: tag(s.store["pair"][l], label, s.j, l, B["th"], tagged) for l in s.others(B)}, **more)

    def heard(s, B, x, tags, lists, auth=True):
        """Form, Own, Auth and Fit. lists gives shape, modulus and degree for each part of an entry, where no degree means no test of fit."""
        form(sorted(x) == list(B["S"]) and sorted(tags) == s.others(B) and all(y.keys() == lists.keys() and all(values(y[k], (n,), m) for k, (n, m, d) in lists.items()) for y in x.values()))
        s.corrupt or s.quirk("own", all(np.array_equal(x[s.j][k], B["own"][k]) for k in lists), B["label"]) or fail("own")
        s.corrupt or not auth or all(tags[l] == tag(s.store["pair"][l], B["label"], l, s.j, B["th"], {k: v for k, v in x[l].items() if k not in B.get("bare", ())}) for l in tags) or fail("auth")
        part = {k: {l: x[l][k] for l in B["S"]} for k in lists}
        s.corrupt or all(d is None or fits(part[k], d, m) for k, (n, m, d) in lists.items()) or fail("fit")
        B["th"] = H(B["th"], x)
        return part

    @step("build")
    def upgrade(s, build):
        s.build = s.net.releases[build]
        if s.keeps("no batch crosses an upgrade"):
            s.B = {}
        return dict(done=True)

    @step("bid", "name", "S", "K")
    def task(s, bid, name, S, K):
        mine = first(s.options, s.three, s.release())
        form(bid not in s.B and rising(S) and s.j in S and S[0] >= 1 and len(S) >= 2 * s.f + 1 and name[:len(name) - 64 * (12 in s.options)] == first(s.options, s.three, ""))
        if 12 in s.options:
            s.need(release_tested=name == mine)
        if 10 in s.options:
            s.need(six_rounds_only=not s.three)
        nonce = s.fresh(64)
        s.B[bid] = dict(at=1, S=S, K=K, born=s.net.now, nonce=nonce, task=(name if 12 not in s.options or s.builds("release in rid") else "", S, K), **{k: s.store[k].copy() for k in ("s", "gam", "s1")})
        return dict(nonce=nonce)

    def deals(s):
        name = "zero" if s.builds("deals of their own") else "out"
        n = (128, 1280) if s.builds("a value for each coefficient") else (1, 1)
        return [("out", s.f, P, 2824, "out"), ("outQ", s.f, Q, 2832, "out")] + ([("rP", s.f - 1, P, n[0] + 8, name), ("rQ", s.f - 1, Q, n[1] + 16, name)] if 10 in s.options else [])

    @step("bid", "nonces")
    def listed(s, bid, nonces):
        B = s.live(bid, 1)
        form(sorted(nonces) == list(B["S"]) and nonces[s.j] == B["nonce"])
        B["th"] = rid = H("rid", B["task"], nonces)
        B["rk"] = {l: flow(32, "run", s.store["pair"][l], rid) for l in s.others(B)}
        made = {k: dealing(s.j, B["S"], s.f, d, m, n, name, B["rk"]) for k, d, m, n, name in s.deals()} if s.j in B["S"][:2 * s.f + 1] else {}
        B.update(at=2, mine={k: v[0] for k, v in made.items()}, got={})
        s.B[bid] = B
        return dict(pieces={k: v[1] for k, v in made.items()})

    def shares(s, B, pieces):
        for k, d, m, n, name in s.deals():
            if k in pieces:
                want = [i for i in B["S"][:2 * s.f + 1] if i != s.j and s.j not in seeded(i, B["S"], s.f, d)]
                form(sorted(pieces[k]) == want and all(values(x, (-(-n // (s.f + 1)),), m) for x in pieces[k].values()))
                B["got"][k] = received(s.j, B["S"], s.f, d, m, n, name, B["rk"], B["mine"].get(k), pieces[k])

    @step("bid", "pieces")
    def dealt(s, bid, pieces):
        B = s.live(bid, 2)
        s.shares(B, pieces)
        if 10 in s.options:
            s.need(dealt_before_the_coin=len(B["got"]) == 4)
        return s.echo(B, bid, "dealt", {}, 3)

    @step("bid", "x", "tags", "pieces?")
    def weigh(s, bid, x, tags, pieces={}):
        B = s.live(bid, 3)
        s.heard(B, x, tags, {})
        e = s.net.engine(bid, B["S"], s.f, B["K"])
        s.shares(B, {k: v for k, v in pieces.items() if k not in B["got"]})
        form(len(B["got"]) == len(s.deals()))
        B["th"], out = H(B["th"], e.coin), {}
        for k, d, m, n, name in s.deals():
            x, cut = B["got"][k], DEG[m] if k[:3] == "out" or s.builds("blind in the field") else 1
            out[k] = (comb(x[:-DEG[m]], e.coin, m) + x[-DEG[m]:] * (np.arange(DEG[m]) < cut)) % m
            B["got"][k] = x[:-DEG[m]]
        e.post(s.j, B["got"]["out"], B["got"]["outQ"])
        return s.echo(B, bid, "gate", out, 4)

    @step("bid", "x", "tags")
    def gate(s, bid, x, tags):
        B = s.live(bid, 4)
        part = s.heard(B, x, tags, {k: (DEG[m], m, s.f) for k, d, m, n, name in s.deals()})
        if 10 in s.options:
            s.need(degree_modulo_P=fits(part["rP"], s.f - 1, P), degree_modulo_q=fits(part["rQ"], s.f - 1, Q))
        del B["rk"], B["mine"]
        return s.echo(B, bid, "committed", {}, 5)

    def spread(s, B, bid, vec, m, label, stage):
        B.update(at=stage, sent=vec, label=label)
        s.B[bid] = B
        s.net.public[s.j] = dict(label=label, th=B["th"])
        return dict(vec=vec, tags={l: tag(s.store["pair"][l], label, s.j, l, B["th"], symbols(vec, l, s.f, m)) for l in s.others(B)})

    def symbol(s, B, pieces, tags, m):
        own = symbols(B["sent"], s.j, s.f, m)
        form(sorted(pieces) == sorted(tags) == s.others(B) and all(values(x, own.shape, m) for x in pieces.values()))
        s.corrupt or all(tags[l] == tag(s.store["pair"][l], B["label"], l, s.j, B["th"], pieces[l]) for l in tags) or fail("auth")
        pts = {l: own if l == s.j else pieces[l] for l in B["S"]}
        s.corrupt or fits(pts, s.f, m) or fail("fit")
        return at(some(pts, s.f), 0, m)

    @step("bid", "x", "tags")
    def enter(s, bid, x, tags):
        B = s.live(bid, 5)
        s.heard(B, x, tags, {})
        B.update(s.net.engine(bid, B["S"], s.f, B["K"]).take(s.j), free=set(range(B["K"])))
        got = B.pop("got")
        B.update(dict(dealt=got) if s.corrupt else {})
        B["hat"] = s.quirk("pairs", B["hat"])
        vec = s.fault("first s", (B.pop("s") - got["out"]) % P)
        if 10 in s.options:
            point = s.j if s.builds("own index") else B["S"].index(s.j) + 1
            new = dict(gam=(B["gam"] + point * got["rP"]) % P, s1=(B["s1"] + point * got["rQ"]) % Q)
            new = new if s.builds("new for each batch") else s.store.setdefault("kept", new)
            B.update({k: new[k] for k, rule in (("gam", "round 4 reads the new share"), ("s1", "round 6 reads the new share")) if s.builds(rule)})
        return s.spread(B, bid, vec, P, "load", 6)

    @step("bid", "pieces", "tags")
    def load(s, bid, pieces, tags):
        B = s.live(bid, 6)
        return s.echo(B, bid, "loaded", dict(y=s.fault("symbol s", s.symbol(B, pieces, tags, P))), 7)

    @step("bid", "x", "tags")
    def loaded(s, bid, x, tags):
        B = s.live(bid, 7)
        part = s.heard(B, x, tags, dict(y=(len(B["own"]["y"]), P, s.f)))
        B.update(at=8, st=coefficients(part["y"], s.f, P, 2816), sents=B["sent"], syms=B["own"]["y"], base=B["th"])
        s.B[bid] = B
        return dict(done=True)

    @step("bid", "I", "m", "kind")
    def request(s, bid, I, m, kind):
        B = s.live(bid, None)                                   # a new phase ends the one before
        s.B[bid] = B
        form(m in s.approvals and I and rising(I) and set(I) <= B["free"] and (kind == 6 or kind == 3 and s.three))
        B["free"] -= set(I)
        B.pop("expect", None)
        B.update(I=I, mu=KEY.mu(m), th=H(B["base"], I, m, kind), bare=())
        B["start"] = B["th"]
        if kind == 3:
            B["at"] = 31
            return dict(x=(mul(KEY.image(B["hat"][list(I)]).ravel(), lagrange(s.j, B["S"], Q), Q) + s.pad(B, Q, 1536 * len(I))) % Q)
        return s.echo(B, bid, "sign", {}, 9)

    @step("bid", "x", "tags")
    def one(s, bid, x, tags):
        B = s.live(bid, 9)
        s.heard(B, x, tags, {})
        y = B["hat"][list(B["I"])]
        return s.spread(B, bid, s.quirk("image", KEY.image(y), y).ravel(), Q, "w", 10)

    def choose(s, B, w):
        c = {a: x for a, y in zip(B["I"], w.reshape(-1, 1536)) for x in [s.net.pick(B["mu"], rd((y + B["wpub"][a]) % Q))] if x}
        st = s.quirk("s", B["st"])
        B["c"] = {a: dict(ct=x[2], c=x[3], auto=auto, F=s.quirk("factors", factors(x[3], auto, st)), slots=s.quirk("slots", x[3])) for a, x in c.items() for auto in [s.quirk("auto", x[4], x[2])]}
        B["used"] = st

    def public(s, B):
        """The hash of the one list, read from the arrays that the products use."""
        keep = lambda rule, x: x if s.builds(rule) else 0
        return H([(a, keep("c and its correlation", (x["c"], x["auto"])), keep("factors of v", (x["F"][:256], x["F"][-128:])), keep("factors on x", x["F"][256:-128]), keep("slots of c", x["slots"])) for a, x in B["c"].items()], keep("the opened difference", B["used"]))

    @step("bid", "pieces", "tags", "early?")
    def two(s, bid, pieces, tags, early=None):
        B = s.live(bid, 10)
        y, label = s.fault("symbol w", s.symbol(B, pieces, tags, Q), B), "w listed"
        if 11 in s.options:
            form(values(early, B["sent"].shape, Q))
            B["early"], B["th"] = early, H(B["th"], early if s.builds("early vector in th") else 0)
            s.choose(B, early)
            B["first"] = s.public(B)
            label = label, B["first"] if s.builds("label of round 3") else 0
        return s.echo(B, bid, label, dict(y=y), 11)

    @step("bid", "x", "tags")
    def three_(s, bid, x, tags):
        B = s.live(bid, 11)
        part = s.heard(B, x, tags, dict(y=(len(B["own"]["y"]), Q, s.f)))
        w = coefficients(part["y"], s.f, Q, len(B["sent"]))
        if 11 not in s.options or not s.builds("one pick"):
            s.choose(B, w)
        else:
            s.need(early_vector_tested=np.array_equal(w, B["early"]))
        if not B["c"]:
            B["at"], s.B[bid] = 8, B
            return dict(none=True)
        v = [(mul(s.fault("v", x["F"]), np.concatenate([B["u"][a], B["x"][a], B["gam"]]), P).sum() + B["er"][a]) % P for a, x in B["c"].items()]
        out = dict(v=np.array(v, np.int64))
        if 10 in s.options:
            seed = B["seed"] = B["th"] if s.builds("weights after round 3") else B["start"]
            sent, base = s.builds("first message"), {P: False, Q: not s.builds("weight in the whole field")}
            pairs = dict(cs=(B["sents"] if sent else B["syms"], B["st"], P, "check on the difference"), cw=(B["sent"] if sent else B["own"]["y"], w, Q, "check on w"))
            B["read"] = {k: comb(b if sent else groups(b, s.f)[:, 0], seed, m, base[m]) for k, (a, b, m, rule) in pairs.items() if s.builds(rule)}
            out.update({k: s.fault(k, comb(pairs[k][0], seed, pairs[k][2], base[pairs[k][2]]), seed) for k in B["read"]})
            B["bare"] = () if s.builds("under the tags") else ("cs", "cw")
        return s.echo(B, bid, ("v", [x["c"] for x in B["c"].values()]), out, 12)

    def view(s, B, i, j, round_, h):
        key = s.store["pair"][i + j - s.j]
        key = key if s.builds("keys that never open") else flow(32, "tag key", key, i, j)
        return view(s.net, key, i, j, B["th"], round_, h)

    def seal(s, B, round_, inner, extra, who, rule):
        """Items 3 and 5 of the sealed layer, on view tags that hash the list and the values of this round."""
        if 11 not in s.options or not s.builds(rule):
            return dict(clear=inner)
        h = H(s.public(B) if s.builds("list read anew") else B["first"], extra)
        who = [l for l in who if l != s.j] if who is not None and not s.corrupt and not s.keeps("taggers from the batch") else s.others(B)
        B["expect"] = {l: s.view(B, l, s.j, round_, h) for l in who}
        s.net.public[s.j].update(h=h, th=B["th"])
        out = dict(view={l: s.view(B, s.j, l, round_, h) for l in who}, body=lock(s.net, bytes(zeros(s.net)) + inner, B["th"], s.j, B["expect"]))
        if round_ == 6 and s.builds("hashes in the last message"):
            out["hashes"] = {l: flow(64, "expected", B["th"], l, s.j, t) for l, t in B["expect"].items()}
        return out

    @step("bid", "x", "tags", "who?")
    def four(s, bid, x, tags, who=None):
        B = s.live(bid, 12)
        extra = {k: (DEG[m], m, None) for k, m in (("cs", P), ("cw", Q)) if k in B["own"]}
        part = s.heard(B, x, tags, dict(v=(len(B["c"]), P, s.f)) | extra)
        for k, (n, m, d) in extra.items():
            s.need(fit_of_the_check=fits(part[k], s.f, m), equal_to_the_vector=np.array_equal(at(part[k], 0, m), B["read"][k]))
        B["v"], B["bare"] = at(some(part["v"], s.f), 0, P), ()
        cells = [s.quirk("cells", admitted(int(v))) for v in B["v"]]
        out = s.echo(B, bid, "acc", dict(b=np.array([B["cells"][a] @ y % P for a, y in zip(B["c"], cells)], np.int64)), 13)
        inside = 11 not in s.options or s.builds("echo tags inside")
        extra = B["v"] if s.builds("v and b") else 0, cells if s.builds("cells") else 0
        sealed = s.seal(B, 5, pack(out["x"]["b"], out["tags"] if inside else {}), extra, who, "round 5 sealed")
        B["log"] = {k: B.get(k) for k in ("label", "th", "own", "expect")}
        return sealed | ({} if inside else dict(tags=out["tags"]))

    @step("bid", "x", "tags", "total?", "who?")
    def five(s, bid, x, tags, total=None, who=None):
        B = s.live(bid, 13)
        if "expect" in B:
            s.need(sum_of_tags=total == functools.reduce(xor, B.pop("expect").values(), bytes(width(s.net))))
        try:
            b = at(some(s.heard(B, x, tags, dict(b=(len(B["c"]), P, s.f)), 11 not in s.options or s.builds("echo tags tested in round 5"))["b"], s.f), 0, P)
        except Refused as e:
            if e.args[0] != "auth":
                raise
            s.net.refused.append((s.name, "five", "auth"))      # the complaint of the base, which a failed Own does not bring
            return dict(complaint=next(l for l in sorted(tags) if tags[l] != tag(s.store["pair"][l], B["label"], l, s.j, B["th"], x[l])))
        go = [a for a, y in zip(B["c"], b) if s.quirk("accept", y == 1)]
        for a in go:
            B["c"][a]["slots"] = s.fault("slots", B["c"][a]["slots"])
        route = (lambda c: c) if 11 not in s.options or s.builds("one route") else lambda c: s.quirk("route", c)
        z = [(B["hat"][a, :1280] + times(route(B["c"][a]["slots"]), B["s1"])) % Q for a in go]
        B["at"], s.B[bid] = 8, B
        return s.seal(B, 6, pack(z, {}), (b if s.builds("v and b") else 0, go if s.builds("attempts answered") else 0), who, "round 6 sealed") if go else dict(none=True)

    @step("bid", "handed")
    def back(s, bid, handed):
        B = s.live(bid, 13)
        l = next((l for l in B["expect"] if handed.get(l) != B["expect"][l]), None)
        form(l is not None)                                     # all tags match: no message
        return dict(complaint=l, key=None if s.builds("keys that never open") else flow(32, "tag key", s.store["pair"][l], l, s.j))

    @step("bid", "to")
    def answer(s, bid, to):
        """An answer of option 3 on the tuple of round 5."""
        B = s.live(bid, None)
        s.B[bid] = B
        form(3 in s.options and to in s.others(B) and "log" in B)
        L = B["log"]
        sig = s.net.sign(s.store["sk"], "tuple", L["label"], s.j, to, L["th"], L["own"])
        return dict(body=lock(s.net, bytes(48) + sig, ("answer", to, L["th"]), s.j, L["expect"])) if s.builds("answers under the view tags") else dict(clear=sig)

    def pad(s, B, m, n): return sum((1 if l > s.j else -1) * gen(s.store["pair"][l], "pad", B["th"], m).integers(0, m, n) for l in s.others(B)) % m

    @step("bid", "w")
    def short_two(s, bid, w):
        B = s.live(bid, 31)
        form(values(w, (1536 * len(B["I"]),), Q))
        s.choose(B, w)
        B["th"] = H(B["th"], [(a, x["c"], x["auto"]) for a, x in B["c"].items()], B["used"], w)
        B["vs"] = np.array([(mul(x["F"], np.concatenate([B["u"][a], B["x"][a], B["gam"]]), P).sum() + B["er"][a]) % P for a, x in B["c"].items()], np.int64)
        B["at"], s.B[bid] = 32 if B["c"] else 8, B
        return dict(x=(mul(B["vs"], lagrange(s.j, B["S"], P), P) + s.pad(B, P, len(B["c"]))) % P)

    @step("bid", "v")
    def short_three(s, bid, v):
        B = s.live(bid, 32)
        form(values(v, B["vs"].shape, P))
        B["th"], out = H(B["th"], v), []
        for i, (a, x) in enumerate(B["c"].items()):
            delta = np.array([B["vs"][i] - v[i], B["cells"][a] @ admitted(int(v[i])) - 1, 0, 0, 0, 0, 0, 0]) % P
            z = mul(B["hat"][a, :1280] + times(x["slots"], B["s1"]), lagrange(s.j, B["S"], Q), Q)
            out.append(z + mul(emul(B["cover"][a], delta, P).ravel(), lagrange(s.j, B["S"], P), P))
        B["at"], s.B[bid] = 8, B
        return dict(x=(np.concatenate(out) + s.pad(B, P, 1280 * len(out))) % P)


width = lambda net: 48 if net.builds("tags of 48 bytes") else 2
zeros = lambda net: 48 if net.builds("zero bytes") else 0
def view(net, key, i, j, th, round_, h): return flow(width(net), "view", key, (i, j) if net.builds("both ends in order") else i + j, th, round_, h)
def lock(net, x, th, i, tags): return xor(x, flow(len(x), "stream", th, i, functools.reduce(xor, tags.values(), bytes(width(net)))))
