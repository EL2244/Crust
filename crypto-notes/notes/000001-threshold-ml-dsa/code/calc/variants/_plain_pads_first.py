"""First records and the steps of signers for plain_pads_inputs.py (Tables A and C of proofs/enrolled-pads.md)."""
from _plain_pads_parties import *


def share_out(net, key, D, N, seed):
    """Points at 1 to N of uniform polynomials of degree below D through the values."""
    co = [[net.draw(seed, ("coefficient", f, i), v.x.shape, v.p) for i in range(1, D)] for f, v in enumerate(key)]
    return {j: [sum((a * pow(j, i, v.p) for i, a in enumerate(c, 1)), v) for v, c in zip(key, co)] for j in range(1, N + 1)}


def first_src(K, rec, name, form, spec): return dict(K=K, rec=rec, name=name, form=form, code=spec, term=0, older={}, before=None)


class Dealer(Party):
    def __init__(s, net, corrupt=False):
        super().__init__(net, "dealer", corrupt)
        s.sk, s.vk = net.pair("sig")

    def deal(s, K, key, form, spec, data=None):
        """One message for each place. A signature stands for the authentic end of a private link."""
        net, C, ident, one = s.net, code(spec), s.fresh(64), s.fresh(64)
        shares, out, entries = share_out(net, key, K["D"], len(K["keys"]), s.fresh()), {}, []
        for j, v in shares.items():
            sec = s.fresh(64) if net.on("fresh bytes for each first tree") else one
            t = tree(net, C, sec, ("first", hashK(K), j, ident))
            entries.append(dict(roots=[dict(mu=[1] * len(v), label=t.label, root=t.root, rows=[len(x.x) for x in v])], off=[a - b for a, b in zip(v, t.pad())]))
            out[j] = dict(share=v, secret=sec)
        rec = dict(K=hashK(K), origin=ident, entries=entries)
        for j, m in out.items():
            m.update(K=K, j=j, name=rec_name(rec), form=form, code=spec, data=data)
            m.update(link=net.sign(s.sk, "link", Hh(m)), dealer=s.vk, rec=rec)
        return out

    def ended(s, name, vk):
        """The word that ends the hand-over, once all places have taken the record."""
        return s.net.sign(s.sk, "ended", name, vk)


def gamma(C, f, K, ident, roots):
    p, m, sig = C.fields[f]
    return numbers(Hh("gamma", K, ident, roots, f), sig * m, p).reshape(sig, m)


def y_rels(C, K, ident, roots, y):
    return [{0: ([(np.concatenate([gamma(C, f, K, ident, roots), np.eye(sig, dtype=np.int64)], 1), ("own", 0))], -y[f])} for f, (_, m, sig) in enumerate(C.fields)]


class Engine:
    """The key generation as an ideal part: shares of the key and of nu, and one opening of y(0)."""

    def __init__(e, net, K, key, spec):
        C, seed = code(spec), net.rng.bytes(32)
        e.net, e.C, e.key, e.asked = net, C, key, {}
        e.nu = [net.draw(seed, ("nu", f), (sig, C.ell), p) for f, (p, _, sig) in enumerate(C.fields)]
        e.rows = share_out(net, [glue([a, b], 0) for a, b in zip(key, e.nu)], K["D"], len(K["keys"]), seed)

    def open(e, asks):
        """Opens under weights for which all places ask."""
        G = list(asks.values())
        if None not in G and all(Hh(g) == Hh(G[0]) for g in G):
            for p in asks:
                p.zero = e.net.show([nu + k.left(g) for nu, k, g in zip(e.nu, e.key, G[0])])


class First(Place):
    dealer = zero = None

    def admit(s, K, j, form, spec):
        s.fit(K)
        s.need(sizes_at_the_first_record=sizes(spec), both_own_keys=place(K, j) == (s.ek, s.vk), coin_or_chains=not (form["coin"] and form["chain"]))

    @step("K", "j", "share", "secret", "name", "form", "code", "data", "link", "dealer", "rec")
    def take(s, K, j, share, secret, name, form, code, data, link, dealer, rec):
        net, m = s.net, dict(share=share, secret=secret, K=K, j=j, name=name, form=form, code=code, data=data)
        s.need(link_of_its_dealer=dealer == s.dealer and net.valid(dealer, link, "link", Hh(m)))
        s.admit(K, j, form, code)
        s.need(one_sharing_for_a_place=not s.disk.get("held"))
        if not fits(net, rec, name, K, "record hashes at take"):
            raise Refused("record hashes at take")
        e, t = rec["entries"][j - 1], tree(net, codes(code), secret, ("first", hashK(K), j, rec["origin"]))
        s.need(own_entry_fits=[(r["mu"], r["label"], r["root"]) for r in e["roots"]] == [([1] * len(share), t.label, t.root)] and Hh([a + b for a, b in zip(e["off"], t.pad())]) == Hh(share))
        s.disk.update(held=True, hold=dict(src=first_src(K, rec, name, form, code), j=j, share=share, secrets=[secret], note=None, last=None, data=data, chains={}, wait=dealer))
        return True

    @step("word")
    def ended(s, word):
        H = s.disk["hold"]
        if not s.net.valid(H["wait"], word, "ended", H["src"]["name"], s.vk):
            raise Refused("not the word of its dealer")
        H["wait"] = None
        return True

    @step("K", "j", "rows", "form", "code", "ident")
    def commit(s, K, j, rows, form, code, ident):
        s.admit(K, j, form, code)
        s.need(a_place_commits_once=not s.disk.get("held"))
        s.disk["held"] = True
        t = tree(s.net, codes(code), s.disk["seed"], ("first", hashK(K), j, ident), s.lie.get("rows", rows))
        s.disk["waiting"] = s.disk.get("gen")
        s.disk["gen"] = dict(K=K, j=j, rows=rows, form=form, code=code, ident=ident, root=t.root, list=None)
        return t.root

    @step()
    def resume(s):
        """If a place has committed twice, it turns to the run that waits."""
        s.disk["gen"] = s.disk.pop("waiting")

    @step("roots")
    def sign_list(s, roots):
        G = s.disk["gen"]
        s.need(own_root_in_the_list=len(roots) == len(G["K"]["keys"]) and roots[G["j"] - 1] == G["root"], one_list=G["list"] in (None, roots))
        G["list"] = roots
        return s.net.sign(s.disk["sk"], "list", hashK(G["K"]), G["ident"], roots)

    def all_signed(s, sigs):
        G = s.disk["gen"]
        s.need(signatures_of_all_places=G["list"] and len(sigs) == len(G["list"]) and all(s.net.valid(k[1], x, "list", hashK(G["K"]), G["ident"], G["list"]) for k, x in zip(G["K"]["keys"], sigs)))
        return G, codes(G["code"])

    @step("sigs")
    def post_y(s, sigs):
        net, (G, C) = s.net, s.all_signed(sigs)
        K, rows = hashK(G["K"]), s.lie.get("rows", G["rows"])
        y = s.lie.get("y") or [v[m:] + v[:m].left(gamma(C, f, K, G["ident"], G["list"])) for f, (v, (_, m, _)) in enumerate(zip(rows, C.fields))]
        st = dict(kind="first", K=K, ident=G["ident"], roots=G["list"], j=G["j"], y=y)
        P = dict(C=C, st=st, trees={("own", 0): tree(net, C, s.disk["seed"], ("first", K, G["j"], G["ident"]), rows)}, rels=y_rels(C, K, G["ident"], G["list"], y), ek=s.ek, seed=s.disk["seed"], more={})
        return signed(net, s.disk["sk"], dict(kind="y", K=K, ident=G["ident"], j=G["j"], y=y, proof=prove(net, P)))

    @step("sigs", "weights?")
    def ask_zero(s, sigs, **more):
        G, C = s.all_signed(sigs)
        return pick(s.net, "y(0) under the noted list", [gamma(C, f, hashK(G["K"]), G["ident"], G["list"]) for f in range(len(C.fields))], more, "weights")

    def say(s, word): return signed(s.net, s.disk["sk"], dict(kind="word", K=hashK(s.disk["gen"]["K"]), ident=s.disk["gen"]["ident"], j=s.disk["gen"]["j"], word=word))

    @step("view", "shown?", "zero?")
    def test(s, view, **more):
        """Gives the word stored, with the name, or the word dropped."""
        net, G, first = s.net, s.disk["gen"], {}
        C, K, N, zero = codes(G["code"]), hashK(G["K"]), len(G["K"]["keys"]), pick(net, "y(0) from its engine", s.zero, more, "zero")
        for x in pick(net, "posts of y from a view", view, more, "shown"):
            if x["kind"] == "y" and (x["K"], x["ident"]) == (K, G["ident"]) and (not net.on("posts of y are signed") or valid(net, place(G["K"], x["j"]), x)):
                first.setdefault(x["j"], x)
        posts = [first[j] for j in sorted(first)]
        s.need(point_zero=zero is not None or not G["form"]["zero"] and N > G["K"]["D"], posts_of_all_places=len(posts) == N)
        rows = [m + sig for _, m, sig in C.fields]

        def proved(x):
            st, pr = dict(kind="first", K=K, ident=G["ident"], roots=G["list"], j=x["j"], y=x["y"]), x["proof"]
            w = challenge(net, st, pr["mroot"])
            return check_proof(net, C, w, pick_J(net, C, w, pr["U"], None), {("own", 0): (("first", K, x["j"], G["ident"]), G["list"][x["j"] - 1], rows)}, y_rels(C, K, G["ident"], G["list"], x["y"]),
                               mask_label(net, place(G["K"], x["j"])[0], st), pr["mroot"], pr["U"], pr["open"], pr["mopen"])

        def low():
            pts = ([(0, zero)] if zero else []) + [(x["j"], x["y"]) for x in posts]
            xs, D = [a for a, _ in pts], G["K"]["D"]
            return all(Hh(sum((v[f].bare() * w for (_, v), w in zip(pts[:D], weights(xs[:D], a, p))), 0 * y[f].bare())) == Hh(y[f]) for a, y in pts[D:] for f, (p, _, _) in enumerate(C.fields))
        try:
            s.need(proofs_of_y=lambda: all(proved(x) for x in posts), degree_of_y=low)
        except Refused as e:
            net.refused.append((s.name, "test", e.args[0]))
            return s.say(None) if net.on("wait for the end") else s.wipe()
        entries = [dict(roots=[dict(mu=[1] * len(rows), label=("first", K, i, G["ident"]), root=r, rows=rows)], off=C.zero()) for i, r in enumerate(G["list"], 1)]
        rec = dict(K=K, origin=G["ident"], entries=entries)
        s.disk.update(hold=dict(open=True, src=first_src(G["K"], rec, rec_name(rec), G["form"], G["code"]), j=G["j"], share=[v[:m] for v, (_, m, _) in zip(G["rows"], C.fields)], rows=s.lie.get("rows", G["rows"]),
                                           secrets=[s.disk["seed"]], note=None, last=None, data=None, chains={}))
        return s.say(rec_name(rec))

    @step("view")
    def end(s, view):
        """The run ends at N words stored on one name, unless a word dropped came first."""
        net, G, said = s.net, s.disk["gen"], {}
        words = [x for x in view if x["kind"] == "word" and (x["K"], x["ident"]) == (hashK(G["K"]), G["ident"]) and valid(net, place(G["K"], x["j"]), x)]
        for x in words if net.on("the first verdict stands") else sorted(words, key=lambda x: x["word"] is not None):
            if x["word"] is None:
                if net.on("erase on the word dropped"):
                    s.wipe()
                return "dropped"
            said.setdefault(x["word"], set()).add(x["j"])
            if len(said[x["word"]]) == len(G["K"]["keys"]):
                s.disk["hold"]["open"] = False
                s.disk.pop("gen")
                return "ended"

    # A reader that starts late

    @step("K", "name", "items")
    def start(s, K, name, items):
        s.need(name_from_T_places=len({x["j"] for x in items if x["desc"]["K"] == hashK(K) and x["desc"]["source"] == name and valid(s.net, place(K, x["j"]), x)}) >= K["T"])
        return name

    # Section 8

    @step()
    def greet(s):
        H, src = s.source()
        enc = {i: s.net.encaps(k[0], s.net.F(s.disk["seed"], "greet", s.ek, hashK(src["K"]), i)) for i, k in enumerate(src["K"]["keys"], 1) if k and i != H["j"]}
        H["sent"] = {i: e[1] for i, e in enc.items()}
        return signed(s.net, s.disk["sk"], dict(kind="greet", K=hashK(src["K"]), name=src["name"], j=H["j"], cts={i: e[0] for i, e in enc.items()}))

    def pair_keys(s, view, members):
        net, (H, src) = s.net, s.source()
        G, j = read(net, src, view)["greets"], H["j"]
        have = {i for i in members if i in G and G[i]["name"] == src["name"] and j in G[i]["cts"] and i in H.get("sent", ())}
        s.need(a_key_for_each_member=have | {j} >= set(members))
        both = lambda i: sorted([(j, H["sent"][i]), (i, net.decaps(s.disk["dk"], G[i]["cts"][j]))])
        return {i: Hh("pair key", src["name"], both(i)) if i in have else bytes(32) for i in members if i != j}

    @step("view", "members", "sid")
    def tag(s, view, members, sid): return {i: Hh("tag", k, sid, s.disk["hold"]["j"], i) for i, k in s.pair_keys(view, members).items()}

    @step("view", "members", "sid", "tags")
    def echo(s, view, members, sid, tags):
        return all(tags.get(i) == Hh("tag", k, sid, i, s.disk["hold"]["j"]) for i, k in s.pair_keys(view, members).items())

    @step("dealt?")
    def load(s, **more):
        """The point of the key in a session, with the second part formed from the public data."""
        H, src = s.source()
        s.need(degree_of_the_session=src["K"]["D"] == H["data"]["f"] + 1)
        s1 = H["share"][0]
        if more.get("dealt") and not s.net.on("a session reads the stored point"):
            xs = sorted(more["dealt"])
            s1 = sum((more["dealt"][i] * w for i, w in zip(xs, weights(xs, 0, s1.p))), 0 * s1)
        return [s1, val(H["data"]["t"], s1.p) - s1.left(H["data"]["A"])]
