"""Table A for enrol_signers_inputs.py: enrolment, the reader of the board, approvals, deals, claims and erasure."""
from _enrol_signers_first import *


def good(n, ek): return ek in n.sks      # the check of FIPS 203 on a key
def pair_label(h, p, j, o): return ("pair", h, p["vk"], p["ek"], j, o)
def body_of(p): return {k: v for k, v in p.items() if k != "sig"}


class Mover(First):
    def name_test(s, c, d, posts):
        """The test of a description. All readers make it."""
        ps, N = [p for p in posts if p], len(posts)
        old = {x for k in c["keys"].values() if k for x in k}
        s.base(all(p["K"] == c["hash"] and d["o"] in p["roots"] for p in ps), d["T"] >= 1)
        s.need(code_named=all(p["code"] == c["code"] for p in ps), distinct_signing_keys=len({p["vk"] for p in ps}) == len(ps), distinct_KEM_keys=len({p["ek"] for p in ps}) == len(ps), no_old_key=not any(p["vk"] in old or p["ek"] in old for p in ps),
               two_or_more=d["T"] >= 2, T_within_N=d["T"] <= N, enough_posts=sum(good(s.net, p["ek"]) for p in ps) >= d["T"], size_capped=N <= CAP, set_serves=c["signer"] == "graupel" or d["kset"][1] >= d["T"])

    def own_trees(s, c, body, j, sid):
        if "K" not in body:
            return [dict(t) for t in body["roots"][j - 1]], body["off"][j - 1]
        (root, y), label = body["roots"][j - 1], ("first", c["hash"], j, body.get("sid", sid))
        return [dict(label=label, root=root, pin=y, point=point(label, root), mu=1, rows=body["rows"])], body["off"][j - 1]

    def trees(s, c, d, posts, j, st, own):
        pairs = [dict(label=(lb := pair_label(c["hash"], p, j, d["o"])), root=(r := p["roots"][d["o"]][j])[0], pin=r[1], point=point(lb, r[0]), k=k, rows=1) for k, p in enumerate(posts, 1) if k not in st["O"]]
        lb = ("successor", c["keys"][j][0], d["source"], j, d["o"])
        return own + pairs + [dict(label=lb, root=st["succ"][0], pin=st["succ"][1], point=point(lb, st["succ"][0]), rows=1)]

    def reads(s, c, name, body, view, sid=None):
        """The reader of the board. It gives kept posts, approved descriptions, standing deals and the output."""
        n, kept, votes, ok, slots, stand = s.net, {}, {}, [], set(), {}
        s.need(code_sizes=c["code"] >= CODE)      # the test of the base on the sizes of the code, at each step on a view
        key = lambda j: c["keys"].get(j) and c["keys"][j][1]
        for x in view:
            if x["kind"] == "enrol" and x["K"] == c["hash"] and n.valid(x["vk"], x["sig"], *signed(n, "enrol", body_of(x))):
                kept[H64("post", x)] = x
            elif x["kind"] == "approve" and n.valid(key(x["j"]), x["sig"], *signed(n, "approve", x["j"], x["desc"])):
                d, dh = x["desc"], H64("description", x["desc"])
                if d["source"] != name or ok and d["o"] <= ok[-1]["o"] or any(e and e not in kept for e in d["entries"]):
                    continue
                try:
                    Mover.name_test(s.judge(), c, d, [e and kept[e] for e in d["entries"]])
                except Refused as e:
                    n.refused.append((s.name, "reads", e.args[0]))
                    continue
                votes.setdefault(dh, set()).add(x["j"])
                if len(votes[dh]) == c["T"]:
                    ok.append(d)
            elif x["kind"] == "deal" and n.valid(key(x["j"]), x["sig"], *signed(n, "deal", x["head"])) and H64("rest", x["rest"]) == x["head"]["rest"]:
                hd, st, j = x["head"], x["rest"]["st"], x["j"]
                d = next((d for d in ok if H64("description", d) == hd["desc"]), None)
                last = stand.get(hd["ptr"])
                if not d or hd["source"] != name or hd["j"] != j or (j, d["o"]) in slots or hd["ptr"] and not (last and last["j"] == j and last["o"] < d["o"]):
                    continue
                slots.add((j, d["o"]))
                posts = [e and kept[e] for e in d["entries"]]
                own, off = ([dict(last["succ"], mu=1)], [Lin()] * ELL) if last else s.own_trees(c, body, j, sid)
                if st["head"] != {k: hd[k] for k in st["head"]} or st["O"] != hd["O"] or len(st["O"]) >= d["T"] or sorted(st["c"]) != list(range(d["T"], len(posts) + 1)) or \
                        any(k not in st["O"] and not (p and p["roots"][d["o"]].get(j)) for k, p in enumerate(posts, 1)):
                    continue
                if "point" in st and not last and not rule(n, "point at a reader"):
                    own[0]["point"] = st["point"]
                ts = s.trees(c, d, posts, j, st, own)
                at_ = H("checked", hd, ts, off)
                if at_ not in n.cache:
                    n.cache[at_] = check_deal(n, st, ts, off, d["T"], c["keys"][j][0], x["rest"]["proof"])
                if n.cache[at_]:
                    stand[H64("deal", hd)] = dict(j=j, o=d["o"], d=d, head=hd, c=st["c"], succ=ts[-1])
                    S = sorted((y for y in stand.values() if y["d"] is d), key=lambda y: y["j"])
                    if d is ok[-1] and len(S) == c["T"]:
                        return kept, ok, stand, (d, posts, S)
        return kept, ok, stand, None

    def judge(s): return s if not s.corrupt else Mover.__new__(Mover).plain(s.net)
    def plain(s, net): s.net, s.name, s.corrupt, s.failed = net, "cheater's reader", False, False; return s
    def mine(s, h, view, c=None): return s.reads(c or h["c"], h["name"], h["body"], view, h.get("sid"))
    def coded(s, h, code): return h["c"] if s.keeps("code stored") or code is None else dict(h["c"], code=code)

    @step("told", "K", "code", "orders")
    def enrol(s, told, K, code, orders):
        n = s.net
        s.holds()
        if (s.cand or s.held) and s.keeps("new place"):      # the call makes another place
            s.holds(not s.held)
            s.draw()
        s.need(candidates_enrol=s.role == "candidate" and not s.held, told_committee=hashed(n, K) == told, told_posts=named(K))
        c = dict(seen(n, K), hash=told)
        if "ek" in s.lie:
            s.ek = s.lie["ek"]
        ss, cts, roots = {}, {}, {o: {} for o in orders}
        p = dict(kind="enrol", K=told, code=code, ek=s.ek, vk=s.vk)
        for j, k in c["keys"].items():
            if k and good(n, k[0]):
                cts[j], ss[j] = n.encaps(k[0], n.F(s.coin, "enrol-coins", s.ek, told, j))
                for o in orders:
                    lb = pair_label(told, p, j, o)
                    t = n.pad(n.F(ss[j], "pad", cts[j], lb), lb, code)
                    root = n.commit(lb, word([t]))
                    roots[o][j] = (root, pin([t], point(lb, root)))
        p |= dict(cts=cts, roots=roots)
        p["sig"] = s.sign("enrol", body_of(p))
        s.cand, s.posted = dict(h=told, ss=ss, post=p), p
        n.makers[H64("post", p)], s.bound = s, told
        s.save()
        return p

    def fitting(s, h, d, at):
        s.need(source_at_approval=d["source"] == h["name"]) if at == "approval" else s.base(d["source"] == h["name"])
        s.need(**{"key at " + at: d["key"] == keyhash(h["public"]), "set at " + at: d["kset"] == h["c"]["kset"]})

    @step("name", "view", "desc", "code?")
    def approve(s, name, view, desc, code=None):
        h = s.held.get(name)
        s.holds(h)
        kept, ok, _, out = s.mine(h, view, c := s.coded(h, code))
        s.fitting(h, desc, "approval")
        s.need(above_the_own_order=desc["o"] > h["c"]["o"])
        s.base(not out, desc["o"] > h["last"], not ok or desc["o"] > ok[-1]["o"])
        s.holds(all(e in kept for e in desc["entries"] if e))
        s.name_test(c, desc, [e and kept[e] for e in desc["entries"]])
        s.spend("consent_to_move", ("move", H64("description", desc)))
        h["last"] = desc["o"]
        s.save()
        return dict(kind="approve", j=h["i"], desc=desc, sig=s.sign("approve", h["i"], desc))

    @step("name", "view", "desc?", "code?")
    def deal(s, name, view, desc=None, code=None):
        h, n = s.held.get(name), s.net
        s.holds(h)
        kept, ok, stand, out = s.mine(h, view, c := s.coded(h, code))
        d = ok[-1] if ok and (s.keeps("live") or not desc) else desc if not s.keeps("live") else None
        s.holds(d)
        s.base(not out)
        note, j = h["note"], h["i"]
        if note and (H64("deal", note["post"]["head"]) not in stand or d["o"] <= note["o"]) and not s.corrupt:
            return note["post"]
        s.fitting(h, d, "a deal")
        s.holds(all(e in kept for e in d["entries"] if e))
        posts = [e and kept[e] for e in d["entries"]]
        s.name_test(c, d, posts)
        pads, O = {}, []
        for k, p in enumerate(posts, 1):
            if p and j in p["cts"]:
                lb = pair_label(c["hash"], p, j, d["o"])
                t = n.pad(n.F(s.lie.get("ss", {}).get(p["cts"][j]) or n.decaps(s.dk, p["cts"][j]), "pad", p["cts"][j], lb), lb, c["code"])
                root, y = p["roots"][d["o"]].get(j, (None, None))
                if root == n.commit(lb, word([t])) and (y == pin([t], point(lb, root)) or not rule(n, "pin of a pair")):
                    pads[k] = t
            O += [k] * (k not in pads)
        s.base(len(O) < d["T"])
        share, base = s.lie.get("share", h["share"]), tuple(range(d["T"]))
        pad = lambda k: vec(pads[k][:ELL]) if k in pads else vec([Lin()] * ELL)
        cs = {k: share * lag(base, k)[0] + sum(pad(b) * lag(base, k)[b] for b in base[1:]) - pad(k) for k in range(d["T"], len(posts) + 1)}
        lb = ("successor", s.ek, d["source"], j, d["o"])
        succ = list(share) + list(n.stream(s.seed, 3, lb))
        root = n.commit(lb, word([succ]))
        head = dict(source=d["source"], desc=H64("description", d), j=j, ptr=note and H64("deal", note["post"]["head"]))
        st = dict(head=head, O=O, c=cs, succ=(root, pin([succ], point(lb, root))))
        if note:
            own, off, tabs = [dict(stand[head["ptr"]]["succ"], mu=1)], [Lin()] * ELL, [[list(share) + list(n.stream(s.seed, 3, stand[head["ptr"]]["succ"]["label"]))]]
        else:
            (own, off), tabs = s.own_trees(c, h["body"], j, h.get("sid")), s.lie.get("deal on", h["tables"])
            if "secrets" in h and len(own) == len(h["secrets"]):      # the trees of a claimed share are formed again
                tabs = [[n.pad(x, t["label"], c["code"])] for x, t in zip(h["secrets"].values(), own)]
            elif "secret" in h:      # and so is the tree of a first record
                tabs = [[n.pad(h["secret"], own[0]["label"], c["code"])]]
            elif "blinds" in h and not s.corrupt:
                tabs = [s.first_tree(c["hash"], j, h["sid"], h["share"] - off, h["blinds"], c["code"])[1]]
        s.need(own_roots=lambda: len(own) == len(tabs) and all(n.commit(t["label"], word(x)) == t["root"] for t, x in zip(own, tabs)))
        if "deal at" in s.lie:
            own[0]["point"] = st["point"] = s.lie["deal at"]
        ts = s.trees(c, d, posts, j, st, own)
        for t, tab in zip(ts, tabs + [[pads[k]] for k in sorted(pads)] + [[succ]], strict=True):
            t["tables"] = tab
        rest = dict(st=st, proof=prove_deal(n, st, ts, s.lie.get("off", off), d["T"], s.ek, list(n.stream(s.seed, kappa(CODE), "mask", s.ek, H64("deal", st))), s.corrupt))
        head = head | dict(O=O, rest=H64("rest", rest))
        post = dict(kind="deal", j=j, head=head, rest=rest, sig=s.sign("deal", head))
        h["note"] = dict(o=d["o"], post=post)
        s.save()
        return post

    def output(s, c, d, posts, S, O):
        """The record of an output, and the weights of its dealers."""
        L = dict(zip([y["j"] for y in S], lag(tuple(y["j"] for y in S), 0)))
        roots = [[dict(label=(lb := pair_label(c["hash"], p, j, d["o"])), root=(r := p["roots"][d["o"]][j])[0], pin=r[1], point=point(lb, r[0]), mu=L[j], rows=1) for j in L if k not in O[j]] for k, p in enumerate(posts, 1)]
        off = [sum(y["c"][k] * L[y["j"]] for y in S) if k >= d["T"] else vec([Lin()] * ELL) for k in range(1, len(posts) + 1)]
        return dict(desc=H64("description", d), heads=[y["head"] for y in S], roots=roots, off=off), L

    @step("view", "K", "body", "public", "table", "name?", "open?", "index?", "sizes?")
    def claim(s, view, K, body, public, table, name=None, open=None, index=None, sizes=None):
        n, cand = s.net, s.cand
        s.holds(cand)
        s.base(fits(n, K, cand["h"]))
        c = seen(n, K)
        source = H64("name", body) if s.keeps("record name") or not name else name
        s.base(body.get("K", K) == K, body.get("desc", c["hash"]) == c["hash"])
        out = s.reads(c, source, body, view)[3]
        s.holds(out)
        d, posts, S = out
        me = H64("post", cand["post"])
        s.holds(me in d["entries"])
        s.need(told_key=keyhash(public) == d["key"], table_hashed=c["signer"] == "moulin" or H64("table", table) == public[1])
        i = d["entries"].index(me) + 1 if s.keeps("index formed") or not index else index
        O = {y["j"]: y["head"]["O"] for y in S} if s.keeps("open sets formed") or not open else open
        new, L = s.output(c, d, posts, S, O)
        off = new["off"]
        at = d["entries"].index(me) + 1
        secrets = {j: n.F(cand["ss"][j], "pad", cand["post"]["cts"][j], pair_label(c["hash"], cand["post"], j, d["o"])) for j in L if at not in O[j]}
        tabs = [[n.pad(x, pair_label(c["hash"], cand["post"], j, d["o"]), c["code"])] for j, x in secrets.items()]
        share = off[i - 1] + sum(vec(t[0][:ELL]) * L[j] for j, t in zip(secrets, tabs))
        if s.keeps("one claim"):
            s.cand = None
        if s.keeps("coin seed erased"):
            s.coin = None
        return s.hold(dict(desc=d, posts=posts, code=c["code"], signer=c["signer"]), i, new, share, tabs, public, table, {}, secrets=secrets, sizes=None if s.keeps("sizes formed") else sizes)

    @step("view", "K", "body")
    def leave(s, view, K, body):
        n, cand = s.net, s.cand
        s.holds(cand)
        s.need(stored_hash_at_a_view=fits(n, K, cand["h"]))
        s.base(body.get("K", K) == K, body.get("desc", cand["h"]) == cand["h"])
        _, ok, _, out = s.reads(seen(n, K), H64("name", body), body, view)
        s.base(ok and H64("post", cand["post"]) not in ok[-1]["entries"] and (out or max(cand["post"]["roots"]) <= ok[-1]["o"]))
        return s.wipe()

    def wipe(s):
        s.held, s.cand, s.gone, s.consents = {}, None, True, []
        s.dk = s.sk = s.seed = s.coin = s.hk = s.link = None
        return True

    @step("view", "K", "body")
    def erase_unstored(s, view, K, body):
        """A first place that stores no share, or a state that failed its hash, reads as a candidate does."""
        if not s.keeps("failed state erases" if s.failed else "erasure with no share") or not (s.failed or s.role == "first" and not s.held):
            raise Refused("no step")
        r = Mover.__new__(Mover).plain(s.net)
        r.base(fits(s.net, K, s.bound), body.get("K", K) == K, body.get("desc", s.bound) == s.bound)
        r.holds(r.reads(seen(s.net, K), H64("name", body), body, view)[3])
        s.runs = {}
        return s.wipe()

    @step("view", "K", "body")
    def erase_unclaimed(s, view, K, body):
        """A candidate that an output lists erases at the next output, with no word."""
        n, cand = s.net, s.cand
        if not s.keeps("erasure with no claim"):
            raise Refused("no step")
        s.holds(cand)
        s.base(fits(n, K, cand["h"]), body.get("K", K) == K, body.get("desc", cand["h"]) == cand["h"])
        s.holds(out := s.reads(c := seen(n, K), H64("name", body), body, view)[3])
        d, posts, S = out
        s.holds(H64("post", cand["post"]) in d["entries"])
        new = s.output(c, d, posts, S, {y["j"]: y["head"]["O"] for y in S})[0]
        s.holds(s.reads(seen(n, dict(desc=d, posts=posts, code=c["code"])), H64("name", new), new, view)[3])
        return s.wipe()

    @step("name", "view")
    def erase(s, name, view):
        h = s.held.get(name)
        s.base(h and s.mine(h, view)[3])
        s.runs = {k: r for k, r in s.runs.items() if "s1" in r and not s.keeps("batches end")}
        s.stash = [None if s.keeps("pair keys erased") else h["stored"], None if s.keeps("tree secret erased") else h.get("secret")]
        return s.wipe()

    def restart(s):
        s.runs = {}
        s.failed = s.failed or s.stamp() != s.saved
        for h in s.held.values():
            h["note"] = h["note"] if s.keeps("note kept") else None
        s.save()

    def read(s):
        """The adversary reads the machine."""
        s.net.show([s.dk, s.sk, s.seed, s.coin, s.hk, s.link, s.stash, s.cand and s.cand["ss"], list(s.runs.values()), [[h[k] for k in ("share", "tables", "stored", "k") + ("secrets",) * ("secrets" in h)] for h in s.held.values()]])
