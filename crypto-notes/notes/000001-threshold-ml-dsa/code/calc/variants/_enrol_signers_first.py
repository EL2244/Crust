"""The first committee for enrol_signers_inputs.py: places, key generation, a dealt key and the first record."""
from _enrol_signers_parts import *


def rule(n, name): n.met.add(name); return name not in n.drop      # a rule on a public string, which cheaters follow too
def signed(n, kind, *m): return (kind if rule(n, "kind signed") else None,) + m
def keyhash(public): return H64("key", public)


def hashed(n, K):
    if "desc" in K:
        return H64("description", K["desc"])
    return H64("committee", K["signer"], K["T"], [e for e, _ in K["keys"]], [v for _, v in K["keys"]] if rule(n, "hash covers") else None, K["kset"], K["code"], K["label"])


def seen(n, K):
    """Threshold, keys, order number and key set of a committee, from its bytes."""
    if "desc" not in K:
        return dict(K, hash=hashed(n, K), keys=dict(enumerate(K["keys"], 1)), o=0)
    d = K["desc"]
    return dict(hash=hashed(n, K), T=d["T"], o=d["o"], kset=d["kset"], code=K["code"], signer="moulin" if d["kset"] else "graupel", desc=d, keys={k: p and (p["ek"], p["vk"]) for k, p in enumerate(K["posts"], 1)})


def named(K): return "desc" not in K or [p and H64("post", p) for p in K["posts"]] == K["desc"]["entries"] and all(p["code"] == K["code"] for p in K["posts"] if p)
def fits(n, K, h): return hashed(n, K) == h and named(K)


class First(Party):
    def __init__(s, net, name, role, corrupt=False):
        super().__init__(net, name, corrupt)
        s.role, s.lie, s.consents, s.runs, s.held, s.cand, s.gone, s.stash, s.bound, s.failed = role, {}, [], {}, {}, None, False, None, None, False
        s.draw()

    def draw(s):
        (s.dk, s.ek), (s.sk, s.vk) = s.net.pair("kem"), s.net.pair("sig")
        s.seed, s.coin, s.link = s.fresh(64), s.fresh(64), s.fresh()
        s.hk = s.seed if s.role == "first" else s.net.F(s.seed, "place-hk", s.ek, size=64)
        s.net.places = getattr(s.net, "places", {}) | {s.ek: s}
        if s.corrupt:
            s.net.tell(s.dk, s.sk)
        s.save()

    def stamp(s):
        """The hash at the end of the stored state."""
        shares = [(h["name"], h["share"], h["stored"]) for h in s.held.values()]
        rest = [s.role, s.dk, s.sk, s.seed, s.coin, s.hk, s.link, s.cand, list(s.held.values())]
        return H("stored", shares, rest if s.keeps("whole state hashed") else None)

    def save(s): s.saved = s.stamp()

    def need(s, **tests):
        s.holds()
        super().need(**tests)

    def base(s, *tests):
        s.holds()
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def holds(s, *values):
        """No step reads a value that the party does not hold."""
        if s.failed or not all(values):      # a state that failed its hash takes no step
            raise Refused("holds")

    def free(s): return not s.held      # the keys of a place serve one share
    def string(s): return s.net.repeat.get(s.name) or s.fresh(64)
    def sign(s, kind, *m): return s.net.sign(s.sk, *signed(s.net, kind, *m))
    def pinned(s): return rule(s.net, "pin in the proof")
    def stated(s, st, lists=True): return H64("first", {k: v for k, v in st.items() if k != "lists" or lists})
    def weighed(s, st): return s.stated(st, rule(s.net, "lists hashed"))      # the statement under psi
    def masked(s, ek, st): return ("mask", ek, s.stated(st, rule(s.net, "lists in the label")))      # the label of the tree of masks
    def tags(s, keys, name, me, dg, x): return {j: s.net.F(k, "echo", name, me, j, dg, x) for j, k in keys.items()}

    def spend(s, name, what):
        """The consent of the application, under the two rules name and name + spent."""
        s.need(**{name: what in s.consents})
        if what in s.consents and s.keeps(name.replace("_", " ") + " spent"):
            s.consents.remove(what)

    def admit(s, K, i, at=""):
        s.base(not s.gone, K["keys"][i - 1][0] == s.ek, len({e for e, _ in K["keys"]}) == len(K["keys"]), 2 <= K["T"] <= len(K["keys"]) <= CAP)
        s.need(**{"own keys" + at: K["keys"][i - 1][1] == s.vk, "code listed" + at: K["code"] == CODE}, distinct_at_first=len({v for _, v in K["keys"]}) == len(K["keys"]))

    def first_tree(s, h, i, sid, f, fb, code=CODE):
        label, k, key = ("first", h, i, sid), 2 * code + 1, s.hk
        if s.keeps("values in the stream"):      # the stream is then known only with hk and the hash of the values
            v = H64("values", f, fb)
            key = H("joined", s.hk, v)
            s.net.rule((s.hk, v), key)
        b = s.net.stream(key, 2 * k, label)
        return label, [list(f) + list(b[:k]), list(fb) + [Lin(s.lie.get("spare", 0))] + list(b[k:])]

    @step("run", "K", "i")
    def kg_start(s, run, K, i):
        s.need(first_keys=s.role == "first")
        s.admit(K, i)
        s.base(("keygen", hashed(s.net, K)) in s.consents, s.free(), s.role != "first" or s.bound in (None, hashed(s.net, K)))      # a candidate has passed no admission
        s.consents.remove(("keygen", hashed(s.net, K)))
        s.bound = hashed(s.net, K)      # kept apart from the state
        st = s.string()
        s.runs[run] = dict(K=K, h=hashed(s.net, K), i=i, st=st, nonce=s.net.F(s.hk, "nonce", st, K, size=64), step=0)
        return s.runs[run]["nonce"]

    def turn(s, run, k):
        r = s.runs.get(run)
        if r is None or r["step"] != k and not s.corrupt:
            raise Refused("order")
        r["step"] = -1      # a failed check ends the session
        return r

    @step("run", "nonces")
    def kg_nonces(s, run, nonces):
        r, n = s.turn(run, 0), s.net
        s.base(len(nonces) == len(r["K"]["keys"]), nonces[r["i"] - 1] == r["nonce"])
        r["sid"] = H64("sid", r["h"], nonces)
        r["keys"] = {j: n.F(n.engine, "pair", r["sid"], min(j, r["i"]), max(j, r["i"])) for j in range(1, len(nonces) + 1) if j != r["i"]}      # as in the specification
        r["crs"] = n.F(n.engine, "toss 2", r["sid"], size=64)
        if s.corrupt:
            n.tell(*r["keys"].values())
        r["piece"] = n.F(s.hk, "piece", r["st"], r["sid"], size=64)
        r["step"] = 1
        return H("commit", r["sid"], r["i"], r["piece"])

    @step("run", "commits", "f", "fb")
    def kg_points(s, run, commits, f, fb):
        r = s.turn(run, 1)
        s.base(len(commits) == len(r["K"]["keys"]), commits[r["i"] - 1] == H("commit", r["sid"], r["i"], r["piece"]), len(f) == ELL, len(fb) == LISTS)
        r.update(commits=commits, f=f, fb=fb, step=2)
        return s.root(r)

    def root(s, r):
        r["label"], r["tables"] = s.first_tree(r["h"], r["i"], r["sid"], r["f"], r["fb"], r["K"]["code"])
        w = word(r["tables"])
        if "other" in s.lie:      # a second face on the upper half of the points
            w = [a[:NPTS // 2] + b[NPTS // 2:] for a, b in zip(w, word(s.lie["other"]))]
        root = s.net.commit(r["label"], w)
        r["mine"] = (root, pin(s.lie.get("pin on", r["tables"]), point(r["label"], root)))
        return r["mine"]

    @step("run", "roots")
    def kg_roots(s, run, roots):
        r = s.turn(run, 2)
        s.need(roots_first=len(roots) == len(r["commits"]) and None not in roots)
        s.base(len(roots) == len(r["commits"]), roots[r["i"] - 1] == r["mine"])
        r.update(roots=roots, dg=H64("view", r["sid"], r["commits"], roots), step=3)
        return dict(piece=r["piece"], tags=s.tags(r["keys"], "toss", r["i"], r["dg"], r["piece"]))

    @step("run", "pieces", "tags")
    def kg_lists(s, run, pieces, tags):
        r = s.turn(run, 3)
        s.base([H("commit", r["sid"], j, x) for j, x in enumerate(pieces, 1)] == r["commits"], all(tags.get(j) == s.net.F(k, "echo", "toss", j, r["i"], r["dg"], pieces[j - 1]) for j, k in r["keys"].items()))
        c = numbers(LISTS * ELL, "toss", r["sid"], pieces)
        r.update(weights=[[c[ELL * x:ELL * x + ELL], [int(k == x) for k in range(ELL)]] for x in range(LISTS)], step=4)
        r["lists"] = listed(r["weights"], r["tables"])
        return r["lists"]

    def statement(s, r, j, lists, p, part=None):
        take = lambda name, k, own: own if s.keeps(name) or k not in p else p[k]
        root, y = take("root formed", "root", r["roots"][j - 1])
        cut = lambda x: x if part is None else x[part:part + 1]
        return dict(sid=r["sid"], i=j, root=root, pin=y, point=take("point at a verifier", "point", point(("first", r["h"], j, r["sid"]), root)),
                    weights=cut(take("weights formed", "weights", r["weights"])), lists=cut(take("lists formed", "lists", lists)))

    @step("run", "lists", "roots?")
    def kg_prove(s, run, lists, roots=None):
        r, n = s.turn(run, 4), s.net
        if roots and not s.keeps("roots first"):
            r["roots"] = roots
        R, bl = n.dealt(r["sid"], r["K"]["T"], 0)
        pts = [n.show(listed(r["weights"], [R, list(bl) + [0]]))] + lists      # the engine opens the values at 0
        base = tuple(range(r["K"]["T"]))
        s.base(len(lists) == len(r["commits"]), same(lists[r["i"] - 1], r["lists"]), None not in r["roots"],
               all(dot(lag(base, k), [pts[b][x] for b in base]) == pts[k][x] for k in range(len(base), len(pts)) for x in range(LISTS)))
        r.update(all=lists, step=5)
        out = []
        for part in [None] if rule(n, "one proof") else range(LISTS):
            st = s.statement(r, r["i"], lists[r["i"] - 1], s.lie.get("copies", {}), part)
            m, k = n.stream(s.hk, 2 * kappa(CODE), "mask", s.ek, s.stated(st, not s.corrupt)), kappa(CODE)      # a cheater fixes its masks ahead of its lists
            M2 = list(m[k:] if s.keeps("own place of the mask") else m[:k]) if s.keeps("second mask") else [Lin()] * k
            M2[ELL - 1] = -M2[0] - M2[1]
            out.append(prove_first(s, st, s.lie.get("prove on", r["tables"]), list(m[:k]), M2) | s.lie.get("copies", {}))
        return out

    @step("run", "proofs")
    def kg_store(s, run, proofs):
        r, n = s.turn(run, 5), s.net
        K, parts = r["K"], [None] if rule(n, "one proof") else range(LISTS)
        s.base(len(proofs) == len(r["commits"]), s.free(), not s.gone)
        sts = [[s.statement(r, j, r["all"][j - 1], p, x) for p, x in zip(ps, parts, strict=True)] for j, ps in enumerate(proofs, 1)]
        s.need(proofs_verified=lambda: all(check_first(s, st, K["keys"][j][0], ("first", r["h"], j + 1, r["sid"]), p) for j, ps in enumerate(proofs) for st, p in zip(sts[j], ps)))
        key, public, table = n.made(r["sid"])
        off = n.show(key - n.dealt(r["sid"], K["T"], 0)[0])
        dg = H64("view", r["dg"], r["roots"], r["all"], proofs, off)
        body = dict(K=K, dg=dg, rows=2, roots=r["roots"], off=[off] * len(proofs))
        body |= dict(sid=r["sid"]) if rule(n, "sid in the record") else {}
        keys = {j: n.F(k, "stored", r["sid"]) for j, k in r["keys"].items()}
        return s.hold(K, r["i"], body, r["f"] + off, [r["tables"]], public, table, keys, sid=r["sid"], crs=r["crs"], handle=dg, blinds=r["fb"])

    def hold(s, K, i, body, share, tables, public, table, keys, name=None, handle=None, sizes=None, **more):
        c, name = seen(s.net, K), name or H64("name", body)
        T, N = sizes or (c["T"], len(c["keys"]))
        s.held[name] = dict(name=name, K=K, c=c, i=i, num=i % (CAP + 1), body=body, share=share, tables=tables, public=public, table=table, stored=keys, k={}, note=None, last=0,
                            group=(handle or name, T, N, public), **more)
        s.bound = c["hash"]
        s.save()
        return name

    @step("name")
    def post_record(s, name):
        h = s.held.get(name)
        s.base(h and "desc" not in h["K"])
        return dict(kind="record", K=h["c"]["hash"], j=h["i"], name=name, sig=s.sign("record", h["c"]["hash"], h["i"], name))

    @step("K", "body", "posts")
    def take_record(s, K, body, posts):
        """A reader outside the committee, which knows the committee from its application."""
        n, c, name = s.net, seen(s.net, K), H64("name", body)
        good = [p["j"] for p in posts if p["j"] in c["keys"] and n.valid(c["keys"][p["j"]][1], p["sig"], *signed(n, "record", c["hash"], p["j"], name))]
        s.base(body["K"] == K)
        s.need(T_records=len(set(good) if s.keeps("distinct records") else good) >= c["T"])
        return name

    @step("deal", "tag")
    def take_deal(s, deal, tag):
        """Graupel with a dealer."""
        n, d = s.net, deal
        s.need(dealer_link=tag == H("link", s.link, d))
        s.base(s.role == "first")
        s.admit(d["body"]["K"], d["i"], " at a dealer")
        s.need(one_record=not s.held)
        label = ("first", hashed(n, d["body"]["K"]), d["i"], d["body"]["sid"])
        t = n.pad(d["secret"], label, d["body"]["K"]["code"])
        s.base(H64("name", d["body"]) == d["name"], d["body"]["roots"][d["i"] - 1] == (n.commit(label, word([t])), None), same(d["share"], d["body"]["off"][d["i"] - 1] + vec(t[:ELL])))
        s.base(H64("table", d["table"]) == d["public"][1])
        return s.hold(d["body"]["K"], d["i"], d["body"], d["share"], [[t]], d["public"], d["table"], d["keys"], name=H64("name", d["body"]), handle=d["public"][1], sid=d["body"]["sid"], crs=None, secret=d["secret"])


class Dealer(Party):
    @step("K")
    def admit(s, K):
        """The tests of Graupel's dealer on its committee."""
        if len({k for x in K["keys"] for k in x}) < 2 * len(K["keys"]) or not 2 <= K["T"] <= len(K["keys"]) <= CAP:
            raise Refused("base")
        s.need(code_listed_by_the_dealer=K["code"] == CODE)
        return True


def deal_out(n, K, key, public, table, secret):
    """The messages of a dealer with the secret seed secret."""
    h, N, sid = hashed(n, K), len(K["keys"]), flow(64, "dealing", secret)
    a = n.stream(secret, ELL * K["T"], "poly").reshape(K["T"], ELL)
    share = {i: key + sum(a[d] * pow(i, d, PRIME) for d in range(1, K["T"])) for i in range(1, N + 1)}
    sec = {i: n.F(secret, "tree", i) for i in share}
    t = {i: n.pad(sec[i], ("first", h, i, sid), K["code"]) for i in share}
    body = dict(K=K, dg=None, rows=1, sid=sid, roots=[(n.commit(("first", h, i, sid), word([t[i]])), None) for i in share], off=[share[i] - vec(t[i][:ELL]) for i in share])
    n.show(body)
    return {i: dict(i=i, body=body, name=H64("name", body), share=share[i], secret=sec[i], public=public, table=table, keys={j: n.F(secret, "pair", min(i, j), max(i, j)) for j in share if j != i}) for i in share}
