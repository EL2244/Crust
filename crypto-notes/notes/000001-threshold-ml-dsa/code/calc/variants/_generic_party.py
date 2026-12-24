"""The parties of generic_inputs_toy.py: set-up, key generation, load, answers. Each test has the name of its row in specs/generic-fhe.md."""
from _generic_world import *

NAMED = ("zero set", "pair")


def ctx(net, word): return word if Party(net, "format").keeps("contexts") else ""


def sizes(net, d):
    """The two factors on errors, the bound on cleared coefficients and the least flooding of the format."""
    named, N = d["fmt"] == "named", d["N"]
    lam = 1 if named else (2 * N) ** N
    return (1 if named else factorial(N)), lam, 2 ** 192 * N * net.L * lam * d["err"]


def gap(d, fmt): return 1 if fmt == "long" else 2 * d["flood"] or 1      # between two values that can travel
def covered(net, ek): return ek if Party(net, "format").keeps("the word covers the epoch key") else 0


def refusals(s, d, at):
    f, lam, least = sizes(s.net, d)
    s.need(**{"named": d["fmt"] != "named" or d["form"] == "pair", "flooding": d["flood"] >= least,
              "modulus": 4 * (f * f * d["err"] + d["N"] * lam * d["flood"] * (1 if d["fmt"] == "long" else 2)) + 2 < P, "build at " + at: d["build"] == s.build})


def committee(s, d, N):
    at = [i for i, _ in d["list"]]
    s.need(range=all(1 <= i <= N for i in at), distinct_indices=len(set(at)) == len(at), distinct_parties=len({p for _, p in d["list"]}) == len(at), threshold=1 <= d["T"] <= len(at))


def announced(s, d, anns, at):
    """One announcement for each line of the list. Gives the list with keys."""
    if len(anns) != len(d["list"]):
        raise Refused("fields")
    out = []
    for (i, who), a in zip(d["list"], anns):
        named = H(d) if s.keeps("names the run at " + at) else a["run"]
        s.need(**{"announced at " + at: s.net.valid(who, a["sig"], "announce", named, i, a["vk"], covered(s.net, a["ek"]))})
        out.append((i, who, a["vk"], a["ek"]))
    s.need(no_key_twice=len({k for x in out for k in x[2:]}) == 2 * len(out))
    return tuple(out)


def share_out(net, fixed, k, T, lines, coins, prev=None, num=None):
    """Steps 4 to 7 of Setup. Gives public data and dealt data, which are sealed after a resharing."""
    form, crs, at = fixed["origin"]["form"], fixed["crs"], [x[0] for x in lines]
    poly = lambda top, tag: {i: top + sum((c * pow(i, t + 1, P) for t, c in enumerate(net.stream(coins, DIM * max(T - 1, 0), tag).reshape(-1, DIM))), 0 * top) for i in at}
    ks, us = poly(k, "k"), poly(0 * k, "u")
    dealt = {i: {"k": ks[i] % P} | ({"u": us[i] % P} if form.startswith("zero") else {}) | ({("pair", *sorted((i, j))): net.F(coins, "pair", sorted((i, j))) for j in at if j != i} if form == "pair" else {}) for i in at}
    tag = lambda i, x: x if isinstance(x, tuple) else (x, i)
    own = Party(net, "function").keeps
    opens = {i: {x: net.F(coins, "open", tag(i, x) if own("coins for each commitment") else 0) for x in v} for i, v in dealt.items()}
    com = {tag(i, x): net.commit(crs, v[x], opens[i][x]) for i, v in dealt.items() for x in v}
    dealt = {i: dict(keys=v, opens=opens[i]) for i, v in dealt.items()}
    data = dict(fixed=fixed, prev=prev, num=num, T=T, list=lines, com=com, next=net.string(net.F(coins, "next")), sealed={})
    if prev:
        data["sealed"] = {i: net.seal(ek, dealt[i], net.F(coins, "seal", (i, ek) if own("coins for each encryption") else 0)) for i, _, _, ek in lines}
        net.guarded.update(data["sealed"].values())
    return data, dealt


def make_key(net, d, lines, coins, guarded=True):
    seed, k = net.F(coins, "seed"), np.array([*net.stream(coins, DIM - 1, "key"), 1], object)
    f = sizes(net, d)[0]
    fixed = dict(origin=d, pk=net.keygen(seed), ct=net.encrypt(k, seed, net.F(coins, "K2"), f * f, d["err"]), crs=net.string(net.F(coins, "crs")))
    if guarded and not net.stock:
        net.keyvars += [min(x.c) for x in k[:-1]]
    data, dealt = share_out(net, fixed, k, d["T"], lines, coins)
    if guarded:
        net.epochs[H(data)] = data
    return net.show(data), dealt


def opens(net, data, i, dealt):
    return all(net.fits(data["fixed"]["crs"], data["com"].get(x if isinstance(x, tuple) else (x, i)), v, dealt["opens"][x]) for x, v in dealt["keys"].items())


def statement(data, l, i, cts, values, form, fmt): return (data["com"], data["fixed"]["origin"]["flood"], l, i, H(cts), values, form, fmt)


def shape(s, data, l, form, at):
    """A well formed request."""
    S = l.get("S")
    s.need(**{"format of M at " + at: formatted(l["M"]), "a set as the form asks at " + at: (S is not None) == (form in NAMED)})
    if S is not None:
        s.need(**{"S rises at " + at: rising(S), "S in the committee at " + at: set(S) <= {x[0] for x in data["list"]}, "size of S at " + at: len(S) >= data["T"]})


def vectors(s, data, l, mu, cts, tags, servers, at):
    """Evaluate, or in the form with outside servers the test of their tags."""
    net, fixed = s.net, data["fixed"]
    listed = fixed["origin"]["servers"]
    if listed:
        keys = listed if s.keeps("servers from the data") or servers is None else servers
        what = lambda t: H(l) if s.keeps("tag names the request") else t["l"]
        s.need(tags_of_all_servers=lambda: len(tags) == len(keys) and all(net.valid(k, t["sig"], "tag", what(t), H(cts)) for k, t in zip(keys, tags)))
        return cts
    if cts is not None and not s.keeps("own evaluation at " + at):
        return cts
    return net.evaluate(s.build, fixed["ct"], mu if mu is not None and not s.keeps("own mu") else net.mu(fixed["pk"], l["M"]))


class Host(Party):
    """A party with an identity, a store that outlives a restart, and memory that does not."""

    def __init__(s, net, name, corrupt=False, build="std"):
        super().__init__(net, name, corrupt)
        s.idsk, s.id = net.pair("sig")
        s.build, s.mem, s.words, s.image = build, dict(rec={}, run={}, drawn={}, joined=set()), [], None
        s.store = dict(drawn={}, rec={}, anchor={}, joined=set(), marks=set(), left={}, words={}, told={})
        if corrupt:
            net.tell(s.idsk)

    def read(s): s.net.show([s.store, s.mem, s.idsk])
    def obeys(s, rule): return s.keeps(rule) or s.corrupt      # a rule that cheaters keep for their own good
    def approve(s, name, M, S=None): s.words.append((name, M, S)), s.net.approved.append((s, name, M, S))
    def drawn(s, run): return s.store["drawn"].get(run) or s.mem["drawn"].get(run)
    def restart(s): s.mem = dict(rec={}, run={}, drawn={}, joined=set())
    def stays(s, run, x): s.store["left"].setdefault(run, []).append(x)      # what a dropped erasure leaves in the store, under its description or run

    @step("word", "old?")
    def draw(s, word, old=None):
        """The word of the caller is the description. old: public data from the set-up to the old epoch, in a resharing."""
        d, run = word, H(word)
        i = getattr(s, "seat", None) or next((i for i, p in d["list"] if p == s.id), None)
        if i is None:
            raise Refused("held")
        if d["kind"] == "setup":
            committee(s, d, d["N"]), refusals(s, d, "set-up")
        else:
            if not old and not s.corrupt:
                raise Refused("fields")
            s.need(old_data_of_the_name=lambda: H(old[-1]) == d["old"], old_names_lead_back=lambda: all(b["prev"] == H(a) for a, b in zip(old, old[1:])),
                   fixed_data_at_announcing=lambda: all(b["fixed"] == old[0]["fixed"] for b in old), anchor_before_announcing=lambda: s.store["anchor"].get(H(old[0]["fixed"]["origin"])) == H(old[0]))
            old and refusals(s, old[-1]["fixed"]["origin"], "announcing")
        if s.drawn(run) and s.obeys("draw once"):
            return s.drawn(run)["ann"]
        s.need(a_description_serves_once=run not in s.store["marks"] or bool(s.drawn(run)))
        s.store["marks"].add(run)
        seed = s.image or s.fresh()
        (sk, vk), (dk, ek) = [(x, flow(32, kind, x)) for kind in ("sig", "kem") for x in [s.net.F(seed, kind)]]
        s.net.sks.update({vk: sk, ek: dk})
        ann = dict(run=run, vk=vk, ek=ek, sig=s.net.sign(s.idsk, "announce", run, i, vk, covered(s.net, ek)))
        origin = run if d["kind"] == "setup" else old and H(old[0]["fixed"]["origin"])
        (s.store if s.obeys("write keys first") else s.mem)["drawn"][run] = dict(d=d, i=i, prf=s.net.F(seed, "prf"), sk=sk, dk=dk, ann=ann, taken=None, origin=origin)
        if d.get("dealer"):      # the link to the dealer has a key of its own
            s.drawn(run)["link"] = s.net.links[d["dealer"], s.id] = s.fresh()
            if not s.obeys("no lasting key opens the link"):
                s.net.lock(s.idsk, s.drawn(run)["link"])
        return ann

    def held(s, run):
        if not s.drawn(run):
            raise Refused("held")
        return s.drawn(run)

    def fit(s, x, data, at):
        """The tests on public data that taking a deal, taking an output of key generation and Accept share."""
        s.need(own_keys=lambda: (x["i"], s.id, x["ann"]["vk"], x["ann"]["ek"]) in data["list"])
        refusals(s, data["fixed"]["origin"], at)

    def keep(s, x, data, dealt, o, anchor, name=None):
        """The test of the openings, and the write. name: the name from the link of a dealer."""
        s.need(openings=lambda: opens(s.net, data, x["i"], dealt))
        name, s.store["anchor"][o] = name or H(data), anchor
        s.store["rec"][name] = dict(run=H(x["d"]), i=x["i"], dealt=dealt, origin=x["origin"] if s.keeps("the origin stands beside the keys") else H(data["fixed"]["origin"]),
                                    current=s.store["rec"].get(name, {}).get("current", False))      # only leave ends a current epoch
        s.mem["rec"][name] = data
        if s.corrupt:
            s.read()
        return name

    def first(s, x, data, name):
        d = x["d"]
        s.need(data_hold_the_description=data["fixed"]["origin"] == d and data["T"] == d["T"] and tuple(y[:2] for y in data["list"]) == d["list"] and data["prev"] is None)
        s.need(one_anchor_for_an_origin=s.store["anchor"].get(H(d), name) == name)
        s.fit(x, data, "set-up")

    @step("run", "name", "box", "tag", "data")
    def take(s, run, name, box, tag, data):
        """A deal. The key of the link hides the box, and the tag covers name and box. Public data may come from anyone."""
        x = s.held(run)
        s.need(the_kind_at_a_deal=bool(x["d"].get("dealer")))
        if x["taken"] != (name, box) or not s.obeys("a repeated deal gets its hash"):
            s.need(one_deal=not x["taken"], dealer_link="link" in x and tag == flow(32, x["link"], "deal", name, box), name_at_a_deal=H(data) == name)
            s.first(x, data, name)
            s.keep(x, data, s.net.runs[box], run, name, name)
            x["taken"] = (name, box)
        return flow(32, x.get("link"), "stored", name, H(s.net.runs[box]))

    @step("run", "anns", "d?", "crs?")
    def generate(s, run, anns, d=None, crs=None):
        """The input to the function for key generation."""
        x = s.held(run)
        d = x["d"] if d is None or s.keeps("own description") else d
        s.need(the_kind_at_key_generation=not x["d"]["dealer"], join_once=run not in s.store["joined"])
        lines, coins, ch = announced(s, d, anns, "key generation"), s.fresh(), s.fresh()
        s.store["joined"].add(run)
        s.mem["run"][run] = dict(coins=coins, ch=ch, common=(d, lines))
        return s.enter(x["d"]["crs"] or s.net.weak(x["d"]["dealer"]) if crs is None or s.keeps("string from the caller") else crs, dict(common=(d, lines), i=x["i"], coins=coins, ch=ch), x["sk"])

    def enter(s, crs, x, sk):
        box = s.net.rng.bytes(32)
        s.net.runs[box] = wire(x)
        s.net.lock(s.net.td[crs][0], x)
        return dict(box=box, sig=s.net.sign(sk, "channel", box))

    @step("run", "box")
    def generated(s, run, box):
        x, r, out = s.held(run), s.mem["run"].get(run), s.net.runs.get(box)
        if not r or not out or out["ch"] != r["ch"]:
            raise Refused("as the base")
        s.first(x, out["data"], H(out["data"]))
        name = s.keep(x, out["data"], out["dealt"], run, H(out["data"]))
        s.store["rec"][name]["made"] = True
        del s.mem["run"][run]
        if not s.keeps("erase inputs"):
            s.stays(run, r["coins"])
        return name

    @step("name")
    def report(s, name):
        s.need(report_what_is_stored=name in s.store["rec"], report_after_key_generation=s.store["rec"].get(name, dict(made=True)).get("made"))
        return s.net.sign(s.idsk, "report", name)

    @step("name", "data", "first", "log")
    def load(s, name, data, first, log):
        if name not in s.store["rec"]:
            raise Refused("held")
        s.need(name_at_a_load=H(data) == name)
        refusals(s, data["fixed"]["origin"], "a load")
        if s.keeps("a start reads the log") and not s.see(first=first, log=log):
            raise Refused("the log")
        s.mem["rec"][name] = data
        return True

    @step("first", "log")
    def start(s, first, log):
        """A start with nothing to load. It reads the log of each origin under which keys are stored."""
        held = [*s.store["rec"].values(), *(s.store["drawn"].values() if s.keeps("the origin stands beside the keys") else ())]
        return H(first["fixed"]["origin"]) in [x["origin"] for x in held] and s.keeps("a start reads the log") and s.see(first=first, log=log)

    @step("l", "i?", "mu?", "cts?", "form?", "fmt?", "tags?", "servers?")
    def partial(s, l, i=None, mu=None, cts=None, form=None, fmt=None, tags=None, servers=None):
        net, name, M, S = s.net, l["name"], l["M"], l.get("S")
        if name not in s.mem["rec"] or name not in s.store["rec"]:
            raise Refused("held")
        rec, data = s.store["rec"][name], s.mem["rec"][name]
        d, keys, x = data["fixed"]["origin"], rec["dealt"]["keys"], s.drawn(rec["run"])
        i = rec["i"] if i is None or s.keeps("own index") else i
        form = d["form"] if form is None or s.keeps("form from the data") else form
        fmt = d["fmt"] if fmt is None or s.keeps("format from the data") else fmt
        s.need(current_epoch=rec["current"])
        shape(s, data, l, form, "an answer")
        s.need(i_in_S=S is None or i in S, approval=lambda: any(m == M and (n == name or not s.keeps("approval names the epoch")) and (A == S or not s.keeps("approval names S")) for n, m, A in s.words))
        cts = vectors(s, data, l, mu, cts, tags, servers, "an answer")
        rule = Party(net, "format").keeps      # labels are the same for all parties
        label = (i if rule("noise reads i") else 0, l if rule("noise reads l") else 0, H(cts) if rule("noise reads h") else 0)
        e = net.stream(x["prf"], net.L, label, bound=d["flood"])
        e = e if rule("noise for each position") else e[[0] * net.L]
        at = lambda n: (l if rule("mask reads l") else 0, *((n, cts[n]) if rule("mask for each position") else ()))
        f, lam, out, near = factorial(d["N"]), lagrange(i, set(S) | {i}) if S else 1, [], True
        pairs = [("pair", *sorted((i, j))) for j in sorted(set(S or ()) - {i})] if form == "pair" else []
        if form == "pair" and S is None or any(p not in keys for p in pairs):
            raise Refused("held")
        for n, v in enumerate(cts):
            mask = 0
            if form.startswith("zero"):
                mask = dot(public(DIM, "G", at(n)), keys["u"])
            elif form == "pair":
                mask = inv(lam) * sum((net.stream(keys[p], 1, "F", at(n))[0] * (1 if i == p[1] else -1) for p in pairs), 0)
            V = dot(v, keys["k"]) + mask
            if fmt == "long":
                out.append((V + f * e[n]) % P)
                continue
            V = lam * V if fmt == "named" else inv(f) * V
            out.append(net.rounded(V + e[n], gap(d, fmt), not rule("round to the nearest")))
            near = near and abs(centre(net.worth(out[-1], gap(d, fmt)) - net.num(V))) <= 2 * d["flood"]      # the bound of the statement
        pi = net.prove(data["fixed"]["crs"], statement(data, l, i, cts, out, form, fmt), near and opens(net, data, i, rec["dealt"]), rec["dealt"], net.F(x["prf"], "proof", label))
        net.hear(cts, out)
        return dict(l=l, i=i, p=out, pi=pi, sig=net.sign(x["sk"], *signed_answer(s, l, i, out, pi)))


def signed_answer(s, l, i, p, pi):
    s = Party(s.net, "format")      # what the signature covers is one rule for signer and judge
    return (ctx(s.net, "partial"), l if s.keeps("signature covers l") else 0, i, p if s.keeps("signature covers the values") else 0, pi if s.keeps("signature covers the proof") else 0)
