"""Places for plain_pads_inputs.py: candidates, holders and their steps (Tables A to E of proofs/enrolled-pads.md). Each step takes one message. disk is what a read shows."""
from _inputs_kit import Party, Refused, step
from _plain_pads_board import *


class Crash(Exception):
    """The process ends after a message has left."""


codes = code


def pick(net, rule, own, msg, field): return own if net.on(rule) or field not in msg else msg[field]
def chain(net, key, L, steps=1): return key if steps == 0 else chain(net, net.F(key, "step" if net.on("word of the chain step") else "secret", L), L, steps - 1)


def secret(net, post, j, o, term, start, at=0):
    """The pair secret for o. start is the encapsulated key, or in the form with chains the chain key of index at."""
    L, d = pair(net, post, j), index(net, post, o, term)
    if not post["form"]["chain"]:
        return net.F(start, "pair", post["cts"][j - 1], tree_label(net, post, j, o))
    return net.F(chain(net, start, L, d - at), "secret", L) if d is not None and d >= at else None


class Place(Party):
    def __init__(s, net, name, corrupt=False, old=None):
        super().__init__(net, name, corrupt)
        (dk, ek), (sk, vk) = net.pair("kem"), net.pair("sig")
        if old and not net.on("fresh keys for a place"):
            dk, ek = old.disk["dk"], old.ek
        s.ek, s.vk, s.disk, s.lie, s.crash = ek, vk, dict(dk=dk, sk=sk, seed=s.fresh(64), coins=s.fresh(64)), {}, None
        if corrupt:
            net.tell(dk, sk)

    def read(s):
        """The adversary reads the disk."""
        s.net.show(s.disk)

    def wipe(s, **left):
        s.disk.clear()
        s.disk.update(left, held=True)

    def fit(s, K):
        if not s.corrupt and misfit(s.net, K):
            raise Refused(misfit(s.net, K))

    def store(s, rule, **what):
        """A write before a message leaves. With the rule dropped, a crash falls between the message and the write."""
        if not (s.crash and not s.net.on(rule)):
            s.disk.update(what)

    # Enrolment

    @step("K", "form", "code", "orders", "term", "hash?")
    def enrol(s, K, form, code, orders, term, **more):
        net, D, fresh = s.net, s.disk, "coins" not in s.disk and s.fresh(64)
        s.fit(K)
        s.need(sizes_at_enrolment=sizes(code), rising_numbers=1 <= len(orders) <= 16 and rising(orders), one_post_on_a_new_place=not D.get("held"))
        post = dict(kind="enrol", K=pick(net, "hash of K is formed", hashK(K), more, "hash"), form=form, code=code, orders=orders, term=term, vk=s.vk, ek=s.lie.get("ek", s.ek))
        enc = [k and j not in s.lie.get("empty", ()) and net.encaps(k[0], net.F(D.get("coins") or fresh, "coins", s.ek, post["K"], j if net.on("coins name j") else 0)) for j, k in enumerate(K["keys"], 1)]
        s.need(few_empty_entries=sum(not e for e in enc) < K["D"])
        post["cts"] = [e and e[0] for e in enc]
        start = [e and (net.F(e[1], "start", e[0], pair(net, post, j)) if form["chain"] else e[1]) for j, e in enumerate(enc, 1)]
        C = codes(code)
        post["roots"] = [[e and tree(net, C, secret(net, post, j, o, term + d, e), tree_label(net, post, j, o)).root for j, e in enumerate(start, 1)] for d, o in enumerate(orders)]
        for (d, j), t in s.lie.get("trees", {}).items():
            post["roots"][d][j - 1] = t
        post = signed(net, D["sk"], post)
        hands = [e and net.F(e[1], hand_word(net), e[0], pair(net, post, j)) for j, e in enumerate(enc, 1)] if form["chain"] else None
        s.store("candidate stores first", held=True, cand=dict(post=post, K=K, start=start, at=0, hands=hands, form=form, code=code))
        if form["chain"] and not s.corrupt:
            D.pop("coins", None)
        return post

    def outside(s, K, rec, name, term, older, before):
        c = s.disk["cand"]
        return dict(K=c["K"] if s.net.on("candidate reads on its K") else K, rec=rec, name=name, form=c["form"], code=c["code"], term=term, older=older, before=before)

    @step("view", "K", "rec", "name", "term", "older", "before", "data?", "given?")
    def wake(s, view, K, rec, name, term, older, before, **more):
        """Claim, leave or wait. Gives the word, and in the form with chains a new place for the claim."""
        net, D = s.net, s.disk
        if "cand" not in D:
            raise Refused("no candidate")
        c, R = D["cand"], read(net, s.outside(K, rec, name, term, older, before), view)
        out, me, live = R["out"], Hh("post", c["post"]), R["live"]
        if not out or me not in out["desc"]["entries"]:
            if (out or live and me not in live["entries"] and c["post"]["orders"][-1] <= live["o"]) and net.on("a candidate that is left out erases"):
                s.wipe()
                return "left"
            return "waits"
        s.need(public_data_at_a_claim=out["desc"].get("data") is None or Hh(more.get("data")) == out["desc"]["data"])
        k, o, post = out["desc"]["entries"].index(me) + 1, out["desc"]["o"], c["post"]
        rec2 = pick(net, "record of the output is formed", out["rec"], more, "given")
        entry, C = rec2["entries"][k - 1], code(c["code"])
        keep = {j: secret(net, post, j, o, term, c["start"][j - 1], c["at"]) for j, _ in out["S"] if c["start"][j - 1]}
        if any(keep.get(r["j"]) is None for r in entry["roots"]):
            raise Refused("no secret for a root")
        share, terms = entry["off"], [(r["j"], r["mu"]) for r in entry["roots"]] if net.on("claim skips open pairs") else out["S"]
        for j, mu in terms:
            share = [v + p * w for v, p, w in zip(share, tree(net, C, keep[j], tree_label(net, post, j, o)).pad(), mu)]
        hold = dict(src=dict(K=out["K"], rec=rec2, name=out["name"], form=c["form"], code=c["code"], term=out["term"], older=out["older"] if c["form"]["chain"] else {}, before=out["before"]),
                    j=k, share=share, secrets=[keep[r["j"]] for r in entry["roots"]], note=None, last=None, data=more.get("data"), chains={})
        if not c["form"]["chain"]:
            D["hold"] = hold
            if net.on("claim consumes the candidate"):
                D.pop("cand")
            if net.on("coin seed goes"):
                D.pop("coins", None)
            return "claimed"
        fresh = post["K"] == R["K"] and k <= len(c["hands"])
        hold["hand"] = fresh and c["hands"][k - 1]
        d = index(net, post, o, term) + 1
        s.made = Place(net, s.name, s.corrupt)
        s.made.ek, s.made.vk, s.made.disk = s.ek, s.vk, dict(dk=D["dk"], sk=D["sk"], seed=D["seed"], hold=hold, held=net.on("a chained holder has enrolled"))
        c["hands"] = []
        if net.on("claim moves the chains"):
            c.update(start=[x and chain(net, x, pair(net, post, j), d - c["at"]) for j, x in enumerate(c["start"], 1)], at=d)
        if net.on("claim takes the new K"):
            c["K"] = out["K"]
        return "claimed"

    # Holders

    def source(s, more=None):
        if "hold" not in s.disk:
            raise Refused("no share")
        H = s.disk["hold"]
        s.need(wait_for_the_end=not H.get("open"), word_of_the_dealer=not H.get("wait"))
        return H, (more or {}).get("src") if (more or {}).get("src") and not s.net.on("holder reads on its K") else H["src"]

    @step("desc", "view")
    def approve(s, desc, view):
        H, src = s.source()
        R = read(s.net, src, view)
        if not s.corrupt and (R["out"] or not name_ok(s.net, R, desc) or R["live"] and desc["o"] <= R["live"]["o"]):
            raise Refused("test of Name")
        s.need(above_the_number_of_K=not src["K"]["desc"] or desc["o"] > src["K"]["desc"]["o"])
        s.need(above_its_last_approval=H["last"] is None or desc["o"] > H["last"]["o"] or desc == H["last"] and s.net.on("an approval is repeated"), public_data_at_an_approval=desc.get("data") == (H["data"] and Hh(H["data"])))
        H["last"] = desc
        return signed(s.net, s.disk["sk"], dict(kind="approve", j=H["j"], desc=desc))

    @step("view")
    def deal(s, view):
        net, (H, src) = s.net, s.source()
        R, note = read(net, src, view), H["note"]
        d = s.lie.get("desc") or R["live"]
        if d is None or R["out"] and not s.corrupt:
            raise Refused("no live description")
        if note and (d["o"] == note["d"]["o"] and net.on("above the note") or note["h"] not in R["standing"] and net.on("last deal stands")) and "again" not in s.lie:
            if note.get("whole"):
                return note["whole"]
            again = s.make(R, note["d"] if net.on("repeat from the note") else d, note["ptr"])
            s.need(noted_hash_of_the_header=Hh("head", again["head"]) == note["h"])
            return again
        s.need(above_the_note=not note or d["o"] > note["d"]["o"], public_data_at_a_deal=d.get("data") == (H["data"] and Hh(H["data"])))
        ptr = note and net.on("later deals point back") and dict(h=note["h"], label=note["label"], plus=note["plus"])
        ptr = s.lie.get("ptr", ptr or None)
        it, moved = s.make(R, d, ptr), s.moved
        whole = it if src["form"]["chain"] and net.on("note holds the deal") else None
        label = plus_label(net, s.ek, src["name"], H["j"], d["o"])
        if not (s.crash and not net.on("note before the deal")):
            H.update(note=dict(d=d, ptr=ptr, h=Hh("head", it["head"]), label=label, plus=it["rest"]["plus"], whole=whole), **moved)
        return it

    def chains(s, R):
        """Chain keys for older posts: from the store, or from the kept hand-over while its key lives."""
        net, H = s.net, s.disk["hold"]
        if not H.get("hand") or H["j"] not in R["hands"]:
            return dict(H["chains"])
        return {e: (at, bytes(a ^ b for a, b in zip(x, cover(net, hand_key(net, H["hand"], H["src"]["name"]), e)))) for e, (at, x) in R["hands"][H["j"]]["keys"].items()} | H["chains"]

    def pads(s, R, d, C):
        """Step 1: trees toward this place, and the open set. In the form with chains also the chains, moved past o'."""
        net, H, o = s.net, s.disk["hold"], d["o"]
        j, trees, O, chains = H["j"], {}, set(s.lie.get("open", ())), s.chains(R)
        for k, e in enumerate(d["entries"], 1):
            x = R["posts"].get(e)
            if e != NOPOST and x is None:
                s.need(no_timeout_on_a_post=False)
            root, key = x and root_of(net, x, j, o, R["term"]), None
            if root and x["K"] == R["K"] or root and e not in R["older"]:
                ss = x["cts"][j - 1] and net.decaps(s.disk["dk"], x["cts"][j - 1])
                key = ss and (0, net.F(ss, "start", x["cts"][j - 1], pair(net, x, j)) if x["form"]["chain"] else ss)
            elif e in R["older"] and x["K"] != R["K"] and j not in d["silent"]:
                key = root and chains.get(e)
            sec = key and secret(net, x, j, o, R["term"], key[1], key[0])
            if key and sec is None and index(net, x, o, R["term"]) is not None:
                s.need(no_deal_on_a_passed_root=False)
            t = s.lie.get("tree", {}).get(k) or sec and tree(net, C, sec, tree_label(net, x, j, o))
            if k not in O and t and (t.root == root or k in s.lie.get("tree", {})):
                trees[k] = t
                if x and x["form"]["chain"] and net.on("a root for each number") and key:
                    at = index(net, x, o, R["term"]) + 1
                    chains[e] = (at, chain(net, key[1], pair(net, x, j), at - key[0]))
            else:
                O.add(k)
        s.need(refusal_at_a_full_open_set=len(O) < deals(net, R["form"], d))
        if R["form"]["chain"] and not net.on("store each handed key"):
            chains = {e: v for e, v in chains.items() if e in d["entries"] or e in H["chains"]}
        s.moved = dict(chains=chains, hand=None if j in R["hands"] else H.get("hand")) if R["form"]["chain"] else {}
        return trees, O

    def make(s, R, d, ptr):
        net, H, D, lie = s.net, s.disk["hold"], s.disk, s.lie
        spec = spec_of(net, R, d)
        if spec is None:
            raise Refused("sizes of the code")
        C, j, T2 = code(spec), H["j"], deals(net, R["form"], d)
        pads, O = s.pads(R, d, C)
        entry, share = lie.get("entry") or own_entry(net, R, j, ptr), lie.get("share", H["share"])
        if ptr:
            own = [lie.get("own") or tree(net, C, D["seed"], ptr["label"], H["share"])]
        else:
            own = lie.get("owns") or [tree(net, C, x, r["label"], H.get("rows")) for x, r in zip(H["secrets"], entry["roots"])]
        s.need(own_trees_give_the_roots=[t.root for t in own] == [r["root"] for r in entry["roots"]])
        p, c = {k: pads[k].pad() if k in pads and pads[k].tables else C.zero() for k in range(1, len(d["entries"]) + 1)}, {}
        for k in range(T2, len(d["entries"]) + 1):
            c[k] = []
            for f, (q, _, _) in enumerate(C.fields):
                lam = weights(range(T2), k, q)
                c[k].append(sum((p[b][f] * lam[b] for b in range(1, T2)), share[f] * lam[0]) - p[k][f])
        plus = tree(net, C, D["seed"], plus_label(net, s.ek, R["name"], j, d["o"]), lie.get("plus", share))
        st = dict(kind="deal", source=R["name"], desc=Hh("desc", d), j=j, ptr=ptr and ptr["h"], own=[r["root"] for r in entry["roots"]], O=sorted(O), c=c, plus=plus.root)
        P = dict(C=C, st=st, trees={("own", i): t for i, t in enumerate(own)} | {("pad", k): t for k, t in pads.items()} | {("plus", 0): plus}, entry=entry, T2=T2, O=O, more={}, ek=s.ek, seed=D["seed"])
        rest = lie.get("prove", prove)(net, P)
        rest.update(c=st["c"], plus=st["plus"], **P["more"])
        s.proof = P
        if R["form"]["coin"]:
            rest = {k: v for k, v in rest.items() if k not in ("open", "mopen")}
        head = dict(source=R["name"], desc=st["desc"], j=j, ptr=ptr and ptr["h"], O=sorted(O), rest=Hh("rest", rest))
        kind = "first" if R["form"]["coin"] else "deal"
        return dict(kind=kind, head=head, rest=rest, sig=net.sign(D["sk"], kind, Hh("head", head), None))

    @step("view", "coin?")
    def answer(s, view, **more):
        """The second post of the form with a coin."""
        net, (H, src) = s.net, s.source()
        R, note = read(net, src, view), H["note"]
        if note and note.get("second") and net.on("one answer to the coin"):
            return note["second"]
        coin = note and coin_for(net, R, note["h"])
        if not coin:
            raise Refused("no coin")
        first = s.make(R, note["d"], note["ptr"])
        P = s.proof
        J = pick_J(net, P["C"], None, None, coin)
        rest = dict(open={k: t.open(J) for k, t in P["trees"].items()}, mopen=P["mask"].open(J, False))
        it = dict(kind="second", head=first["head"], rest=rest, more=Hh("rest", rest))
        note["second"] = dict(it, sig=net.sign(s.disk["sk"], "second", note["h"], it["more"]))
        return note["second"]

    @step("view", "src?", "soon?")
    def erase(s, view, **more):
        """Stop. In the form with chains the write that erases also keeps the signed hand-over."""
        if s.disk.get("hold", {}).get("open") and s.net.on("a stored place erases at the output") and read(s.net, s.disk["hold"]["src"], view)["out"]:
            s.disk["hold"]["open"] = False
        if s.disk.get("hold", {}).get("wait") and read(s.net, s.disk["hold"]["src"], view)["out"]:
            s.disk["hold"]["wait"] = None
        net, (H, src), D = s.net, s.source(more), s.disk
        R = read(net, src, view)
        if more.get("soon") and R["live"] and not net.on("hand over at the output only"):
            return s.hand(R, R["live"], Hh(R["live"]))
        full = any(sum(x["desc"] == h for x in R["standing"].values()) >= src["K"]["D"] for h in R["approved"])
        if not R["out"] and (net.on("erasure waits for the output") or not full):
            raise Refused("no output")
        it = s.hand(R, R["out"]["desc"], R["out"]["name"]) if src["form"]["chain"] and R["out"] else None
        left = {k: D[k] for k, r in (("dk", "erase the KEM key"), ("seed", "erase the seed"), ("cand", "claim consumes the candidate"), ("coins", "coin seed goes"), ("storage", "the disk of the signer goes")) if k in D and not net.on(r)}
        if not net.on("erase the secrets"):
            left["secrets"] = H["secrets"]
        if H.get("rows") and not net.on("erase nu"):
            left["nu"] = [v[len(a.x):] for v, a in zip(H["rows"], H["share"])]
        if it and not net.on("leaver keeps the post only"):
            left["chains"] = s.handed
        s.wipe(post=it, **left)
        return it or "erased"

    def hand(s, R, d, name):
        net, H = s.net, s.disk["hold"]
        j, keys, top = H["j"], {}, max(d["o"], H["note"]["d"]["o"] if H["note"] else 0)
        heir = R["posts"].get(d["entries"][j - 1]) if j <= len(d["entries"]) else None
        if not heir or heir["K"] != R["K"] or not heir["cts"][j - 1]:
            return None
        start = lambda x: net.F(net.decaps(s.disk["dk"], x["cts"][j - 1]), "start", x["cts"][j - 1], pair(net, x, j))
        base = net.F(net.decaps(s.disk["dk"], heir["cts"][j - 1]), hand_word(net), heir["cts"][j - 1], pair(net, heir, j))
        key, s.handed = hand_key(net, base, name), []
        have = s.chains(R) if net.on("hand on unread chains") else H["chains"]
        for e in d["entries"]:
            x = R["posts"].get(e)
            now = x and ((0, start(x)) if x["K"] == R["K"] and x["cts"][j - 1] else have.get(e))
            if x and not now and not net.on("erase without a key"):
                raise Refused("a key that it does not hold")
            at = x and sum(o <= top for o in x["orders"]) - (not net.on("hand over from past the last deal")) + s.lie.get("far", 0)
            if now and now[0] <= at < len(x["orders"]):
                k = chain(net, now[1], pair(net, x, j), at - now[0])
                over = cover(net, key, e)
                keys[e] = (at, bytes(a ^ b for a, b in zip(k, over)))
                net.rule((over, keys[e][1]), k)
                net.rule((k, keys[e][1]), over)
                s.handed.append(k)
        return signed(net, s.disk["sk"], dict(kind="hand", j=j, name=name, keys=keys))


# The stream that covers a handed key. With no word of its own, the key of a hand-over is the first chain key of the pair.
def hand_word(net): return "hand" if net.on("word of the hand-over") else "start"
def hand_key(net, base, name): return net.F(base, "name", name) if net.on("cover holds the name") else base
def cover(net, key, e): return net.F(key, "cover", e if net.on("cover holds the post") else None)


def prove(net, P, U=None, J=None):
    """Steps 4 to 6."""
    C, st = P["C"], P["st"]
    mask = P["mask"] = P.get("mask") or tree(net, C, P["seed"], mask_label(net, P["ek"], st), mask=True)
    w = challenge(net, st, mask.root)
    U = U or poly_U(net, C, w, P["trees"], P.get("rels") or relations(C, P["T2"], P["entry"], P["O"], st["c"], P["more"].get("skip", 0)), mask)
    J = J or pick_J(net, C, w, U, None)
    return dict(mroot=mask.root, U=U, open={k: t.open(J) for k, t in P["trees"].items()}, mopen=mask.open(J, False))
