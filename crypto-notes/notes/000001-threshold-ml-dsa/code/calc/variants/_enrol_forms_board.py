"""The test of Name, Verify, the reader and the board for enrol_forms_inputs.py."""
from _enrol_forms import *


def khash(n, d): return H("K", d["T"], d["keys"], d["f"] if n.anyone.keeps("committee holds degree") else 0, d["naming"] if n.anyone.keeps("committee holds naming") else 0)
def nhash(n, x): return H("naming", x if n.anyone.keeps("naming holds degree") else {k: v for k, v in x.items() if k != "f"})
def rname(rec): return H("record", rec)
def body(x): return {k: v for k, v in x.items() if k != "sig"}
def signed(n, vk, x): return n.valid(vk, x["sig"], body(x))
def small(d): return d["T"] if d["f"] is None else d["f"] + 1          # T, or f + 1 for shares of degree f
def degree_of(d): return {} if d["f"] is None else dict(f=d["f"])          # a record of shares of degree f states f beside T
def keys(e, posts): return (posts[e[1]]["ek"], posts[e[1]]["vk"]) if e[0] == "post" else e[1:3] if e[0] == "lasting" else (None, None)
def made(n, x, posts): return dict(T=x["T"], f=x["f"], keys=[keys(e, posts) for e in x["entries"]], naming=nhash(n, x))
def pair(K, p, j, o): return "pair", K, p["vk"], p["ek"], j, o
def pin_of(K, p, j, o): return point("all", K, p["vk"], p["ek"], o, p["roots"][o], p["all"][o], p["cts"]) + (p["pins"][o][j],)
def first_post(n, h, st, root, pins): return dict(kind="first", source=h["source"], naming=h["naming"], j=h["j"], O=h["O"] if n.anyone.keeps("flags in the first post") else None, st=H(st), root=root, pins=[pins[k] for k in sorted(pins)])
def vote_string(n, K, root): return "vote", K if n.anyone.keeps("vote names K") else 0, root if n.anyone.keeps("vote names the block") else 0
def accusal(n, c): return "complaint", c["K"], c["place"], c["keys"], H(c["deal"] if n.anyone.keeps("signature covers the deal") else c["deal"]["header"])
def weights_of(n, st, y, fp, A, seals): return H(st, y, fp if n.anyone.keeps("first post in the weights") else 0, A, seals)
def ack_string(n, fp): return "ack", H(fp) if n.anyone.keeps("ack names the post") else (fp["source"], fp["naming"], fp["j"])
def statement(h, r): return {k: v for k, v in h.items() if k != "rest"}, r["offsets"], r.get("succ"), r.get("mask"), {k: p["root"] for k, p in r.get("sealed", {}).items()}
def base_of(s, x, r={}): return (small(x) if s.keeps("base by degree") else x["T"]) - 1
def must(**tests):
    for k, t in tests.items():
        if not (t() if callable(t) else t):
            raise Refused(k)


def name_test(s, x, kept, K, source, F):
    n, E = s.net, x["entries"]
    must(K=x["K"] == K and x["source"] == source, kept=all(e[1] in kept for e in E if e[0] == "post"), size=1 <= x["T"] <= len(E), degree=(x["f"] is None) != F["degree"])
    must(few=sum(e[0] == "empty" for e in E) < (small(x) if s.keeps("empty bound in a naming") else x["T"]))
    ks = [k for e in E for k in keys(e, kept) if k]
    must(lists=all(x["o"] in kept[e[1]]["roots"] for e in E if e[0] == "post"), distinct=len(set(ks)) == len(ks))
    last = [e for e in E if e[0] == "lasting"]
    s.need(form_stated=all(kept[e[1]]["form"] == F for e in E if e[0] == "post"), form_allows=F["lasting"] or not last, key_check=all(n.wellformed(e[1]) for e in last),
           lasting_signature=all(n.valid(e[2], e[3], "lasting", e[1], e[2]) for e in last), degree_below_T=x["f"] is None or x["f"] < x["T"])


def verify(s, d, rec, F, x, kept, item, last, named):
    """Gives what a later deal and the output read. last is the result for the deal that the pointer names, and named lists the kept complaints with their pads."""
    n, h, r, K = s.net, item["header"], item["rest"], khash(s.net, d)
    j, o, E, t = h["j"], x["o"], x["entries"], F["t"]
    N, O = len(E), {k for k, b in enumerate(h["O"], 1) if b}
    post = {k: kept[e[1]] for k, e in enumerate(E, 1) if e[0] == "post"}
    held, lam = {k for k, e in enumerate(E, 1) if e[0] == "lasting"}, lagrange(base_of(s, x), N)
    must(empty=all(k in O for k in range(1, N + 1) if k not in held and (k not in post or post[k]["cts"][j] is None)), offsets=set(r["offsets"]) == set(lam), opens=len(O) < (small(x) if s.keeps("open bound at a verifier") else x["T"]))
    s.need(count_of_sealed_parts=set(r.get("sealed", {})) == held, no_lasting_key_open=not O & held, complaint_once=len(set(h["complaints"])) == len(named), complaint_of_dealer=all(c["place"] == j for c, _ in named), no_complaint_with_pointer=not (last and named))
    own = dict(last["own"]) if last else dict(rec["entries"][j])
    for c, pad in named:
        i = c["deal"]["header"]["j"]
        own = dict(own, off=own["off"] + pad * rec["L"][i], roots=[y for y in own["roots"] if c["place"] != j or y["dealer"] != i or last])
    st = statement(h, r)
    if F["kind"] == "tags":
        must(pointer=not last and not named)
        lab, A = ("tags", d["keys"][j - 1][0], H(st)), lambda p: matrices() if s.keeps("matrices formed") else p.get("A") or matrices()
        w = H(st, r["root"] if n.anyone.keeps("weights hash the root") else 0)
        J = pick(t, len(POINTS), w, r["U"], r["V"])
        words, new = n.opened(r["root"], lab, J, r["cols"]), [k for k in range(1, N + 1) if k not in O]
        tags = [y for y in own["roots"] if "tag" in y]
        must(rows=len(words) == 4 * M * (len(new) + len(tags)) + 2)
        W = words[:-2].reshape(-1, M, 4, len(POINTS))
        nw = {k: (W[i], post[k]["tags"][o][j] if s.keeps("new tags formed") else r.get("tags", {}).get(k, post[k]["tags"][o][j]), A(post[k])) for i, k in enumerate(new)}
        od = [(W[len(new) + i], y["tag"] if s.keeps("own tags formed") else r.get("own", {}).get(i, y["tag"]), y["A"], y["mu"]) for i, y in enumerate(tags)]
        first = [(n.opened(y["root"], y["label"], J, r["first"]), y["mu"]) for y in own["roots"] if "root" in y]
        near, lin, target = tag_sums(w, nw, od, own["off"], first, lam, r["offsets"])
        size, zero = 2 * t + 2 if first else t + 1, lambda x: through(POINTS[:t + 1], list(np.moveaxis(x[..., :t + 1], -1, 0)), 0)
        s.need(degrees_of_the_tests=len(r["U"]) == len(r["V"]) == size)
        must(near=same(extend(r["U"]), words[-2] + near), linear=same(extend(r["V"]), words[-1] + lin))
        s.need(target=through(POINTS[:len(r["V"])], list(r["V"]), 0) == target, range_on_new_pairs=all(short(v) for x, _, _ in nw.values() for v in zero(x).flat), range_on_old_pairs=all(short(v) for x, *_ in od for v in zero(x).flat))
        return dict(item=item, own=None, pins={k: dict(tag=post[k]["tags"][o][j], A=A(post[k])) for k in new})
    extra, lab = (0, 0), ("succ", d["keys"][j - 1][0], h["source"], j, o)
    if F["kind"] == "ack":
        fp = first_post(n, h, st, r["V"], r["pins"])
        A, pt = set(r["acks"]), point("copies", H(st), r["V"]) if s.keeps("point at a verifier") or "point" not in r else r["point"]
        must(outside=A <= set(post) - O)
        key = lambda k: post[k]["vk"] if s.keeps("key of an ack") else r.get("keys", {}).get(k, post[k]["vk"])
        s.need(acks_hold=all(n.valid(key(k), r["acks"][k], ack_string(n, fp)) for k in A))
        extra = fp, sorted(A)
    seals = {k: check_seal(s, (h["source"], h["naming"], j, k), E[k - 1][1], r["sealed"][k]) for k in held}
    w = weights_of(n, st, r["y"], *extra, {k: (p, r["sealed"][k]["y"]) for k, p in seals.items()})
    must(degree=len(r["U"]) == top(F) + 1)
    J, pads, pins = pick(t, len(POINTS), w, r["U"]), {}, {}
    if F["kind"] == "ack":
        blocks = [k for k in range(1, N + 1) if k not in O or not s.keeps("open rows are zero") and k in r["pins"]]
        V = n.opened(r["V"], ("copies", d["keys"][j - 1][0], H(st)), J, r["cols"]["V"])
        must(blocks=len(V) == len(blocks) and set(r["pins"]) == set(blocks))
    for k in range(1, N + 1):
        if k in seals:
            p = r["sealed"][k]
            pins[k] = dict(root=p["root"], label=label(n.anyone, "tree", (h["source"], h["naming"], j, k)), block=None, pin=seals[k] + (p["y"],))
            pads[k] = n.opened(p["root"], pins[k]["label"], J, r["cols"][k]), pins[k]["pin"] if s.keeps("quotient of a sealed tree") else None
        elif F["kind"] == "ack" and k in blocks:
            pin = pt + (r["pins"][k],)
            pads[k] = V[blocks.index(k)], pin if s.keeps("quotient if signed" if k in A else "quotient if opened") else None
            if k not in A | O and (k in r["cols"] or s.keeps("signed or opened")):
                must(opened=k in r["cols"])
                true = n.opened(post[k]["roots"][o][j], pair(K, post[k], j, o), J, r["cols"][k])
                s.need(columns_equal_copies=same(true, pads[k][0]))
        elif k not in O:
            pin = pin_of(K, post[k], j, o)
            pads[k] = n.opened(post[k]["roots"][o][j], pair(K, post[k], j, o), J, r["cols"][k]), pin
        if k in post and k not in O:
            pins[k] = dict(root=post[k]["all"][o], label=("all", K, post[k]["vk"], post[k]["ek"], o), block=j - 1, pin=pin)
    mine = []
    for y in own["roots"]:
        words = n.opened(y["root"], y["label"], J, r["cols"][y["root"]])
        mine.append((words if y["block"] is None else words[y["block"]], y["mu"], y["pin"]))
    succ = n.opened(r["succ"], lab, J, r["cols"]["succ"]), point("succ", lab, r["succ"], r["mask"]) + (r["y"],)
    must(mask=r["mask"] in n.words and n.words[r["mask"]][0] == ("mask",) + lab)
    must(proof=same(extend(r["U"]), n.words[r["mask"]][1] + combination(w, own["off"], mine, pads, succ, lam, r["offsets"], O & held)))
    return dict(item=item, pins=pins, own=dict(off=zeros(M), roots=[dict(root=r["succ"], label=lab, block=None, mu=1, pin=succ[1], dealer=None)]))


def complaint_pad(s, d, c):
    h, k = c["deal"]["header"], c["place"]
    ctx, part, shown = (h["source"], h["naming"], h["j"], k), c["deal"]["rest"]["sealed"][k], c["keys"]
    pt, pieces = unseal(s, ctx, d["keys"][k - 1][0], part)
    must(count=len(shown) == LP)
    s.need(distinct_closed_positions=len({i for i, _ in shown} & set(part["shut"])) == LP)
    must(good=all(good(s, ctx, part, pt, i, K, "in a complaint") for i, K in shown if i in part["shut"]))
    return decode(pieces | {i: piece(s, K, ctx, i, part["cor"]) for i, K in shown if i in part["shut"]})[:, 0]


def output(n, x, kept, S):
    js = sorted(S)
    L, N = dict(zip(js, weights(js, 0))), len(x["entries"])
    entry = lambda k: dict(off=sum((S[j]["item"]["rest"]["offsets"][k] * L[j] for j in js if k in S[j]["item"]["rest"]["offsets"]), zeros(M)),
                           roots=[dict(S[j]["pins"][k], mu=L[j], dealer=j) for j in js if k in S[j]["pins"]])
    d = made(n, x, kept)
    rec = dict(K=khash(n, d), T=d["T"], L=L, heads=[H(S[j]["item"]["header"]) for j in js], entries={k: entry(k) for k in range(1, N + 1)}) | degree_of(d)
    return dict(naming=x, desc=d, rec=rec, S=S, posts={e[1]: kept[e[1]] for e in x["entries"] if e[0] == "post"})


def read(s, d, rec, F, view, aside={}):
    """The reader. view lists pairs of an origin and an item. aside holds votes from outside the list."""
    n, K = s.net, khash(s.net, d)
    fits = rec is not None and rec["K"] == K and rec["T"] == d["T"] and (d["f"] is None or not s.keeps("record fits the degree") or rec.get("f") == d["f"])
    source, vk = rname(rec) if fits else None, lambda j: d["keys"][j - 1][1]
    R = dict(kept={}, complaints={}, votes={}, approved={}, live=None, stand={}, out=None, mark=None, taken=[], used=[])
    slots, end = set(), small(d)

    def approve(x, by):
        if R["live"] and x["o"] <= R["live"]["o"] and s.keeps("order above the live one"):
            return
        R["votes"].setdefault(nhash(n, x), set()).update(by)
        if len(R["votes"][nhash(n, x)]) >= d["T"] and nhash(n, x) not in R["approved"]:
            R["approved"][nhash(n, x)] = R["live"] = x

    def take(origin, it):
        kind = it["kind"] if "kind" in it else it["header"]["kind"]
        if kind == "mark":
            s.need(board_wrote=origin == "board" and F["marks"], mark_states_K=it["K"] == K)
            R.update(kept={}, complaints={}, votes={}, approved={}, live=None, stand={}, out=None, mark=it)
            return slots.clear()
        must(fits=fits, before=not R["out"])
        if kind == "enrol":
            must(K=it["K"] == K, sig=signed(n, it["vk"], it), new=H(it) not in R["kept"], count=set(it["cts"]) == set(range(1, len(d["keys"]) + 1)),
                 tags=(it["form"]["kind"] != "tags" or set(it["tags"]) == set(it["roots"])) and all(set(v) == set(it["cts"]) and all(len(y) == M and (it["cts"][j] or same(y, zeros(M))) for j, y in v.items()) for v in it["tags"].values()))
            R["kept"][H(it)] = it
        elif kind == "complaint":
            k, h = it["place"], it["deal"]["header"]
            must(form=set(it) == {"kind", "K", "place", "keys", "deal", "sig"}, sealed=F["lasting"] and k in it["deal"]["rest"].get("sealed", {}) and k in rec["entries"], weight=h["j"] in rec["L"])
            s.need(complaint_states_K=it["K"] == K, record_lists_sealed_roots=any(y["block"] is None and y["dealer"] for y in rec["entries"][k]["roots"]), complaint_signed=n.valid(vk(k), it["sig"][1], it["sig"][0], accusal(n, it)), deal_made_the_source=H(h) in rec["heads"], rest_of_the_carried_deal=H(it["deal"]["rest"]) == h["rest"])
            must(slot=(k, H(h)) not in slots)
            slots.add((k, H(h)))
            R["complaints"][H(it)] = it, complaint_pad(s, d, it)
        elif kind == "approval":
            must(mode=F["approve"] == "posts", place=1 <= it["j"] <= len(d["keys"]), sig=signed(n, vk(it["j"]), it))
            name_test(s, it["naming"], R["kept"], K, source, F)
            approve(it["naming"], {it["j"]})
        elif kind == "block":
            must(mode=F["approve"] == "block", K=it["naming"]["K"] == K, path=it["naming"] in it["block"]["namings"] + it["block"].get("posts", []))
            s.need(path_ends_in_the_field=it["naming"] in it["block"]["namings"])
            votes = it["votes"] + ([] if s.keeps("votes in the item") else aside.get(H(it["block"]), []))
            who = [j for j, key, sig in votes if 1 <= j <= len(d["keys"]) and n.valid(vk(j) if s.keeps("keys of voters") else key, sig, vote_string(n, K, H(it["block"])))]
            s.need(T_votes=len(set(who) if s.keeps("distinct voters") else who) >= d["T"])
            name_test(s, it["naming"], R["kept"], K, source, F)
            approve(it["naming"], range(d["T"]))
        elif kind == "deal":
            h = it["header"]
            must(place=1 <= h["j"] <= len(d["keys"]), sig=n.valid(vk(h["j"]), it["sig"], h), rest=H(it["rest"]) == h["rest"], source=h["source"] == source)
            if F["approve"] == "one":
                x = it["rest"]["naming"]
                s.need(carried_naming=nhash(n, x) == h["naming"])
                if s.keeps("name test on a carried naming"):
                    name_test(s, x, R["kept"], K, source, F)
            else:
                must(approved=h["naming"] in R["approved"])
                x = R["approved"][h["naming"]]
            last = R["stand"].get(h["pointer"])
            must(flags=len(h["O"]) == len(x["entries"]), slot=(h["j"], x["o"]) not in slots, complaints=all(c in R["complaints"] for c in h["complaints"]),
                 pointer=h["pointer"] is None or last and last["item"]["header"]["j"] == h["j"] and last["o"] < x["o"])
            slots.add((h["j"], x["o"]))
            count = lambda: approve(R["approved"].get(h["naming"]) or R.setdefault("first", {}).setdefault(h["naming"], x), {h["j"]})
            apart = F["approve"] == "one" and s.name == "new 1" and not s.keeps("a false deal counts")          # one reader departs from the others
            if F["approve"] == "one" and not apart:
                count()
            at_ = H(it), source, K, s.corrupt
            if at_ not in n.seen:
                try:
                    n.seen[at_] = verify(s, d, rec, F, x, R["kept"], it, last, [R["complaints"][c] for c in h["complaints"]])
                except (Refused, KeyError) as e:
                    n.seen[at_] = None
                    n.refused.append((s.name, "verify", e.args[0]))
            must(valid=n.seen[at_])
            apart and count()
            R["stand"][H(h)] = dict(n.seen[at_], o=x["o"])
            S = {y["item"]["header"]["j"]: y for y in R["stand"].values() if y["item"]["header"]["naming"] == h["naming"]}
            if R["live"] and nhash(n, R["live"]) == h["naming"] and len(S) == end:
                R["out"] = output(n, R["live"], R["kept"], S)
        else:
            raise Refused("kind")

    for i, (origin, it) in enumerate(view):
        if R["mark"] and s.keeps("nothing after the mark"):
            break
        before = len(slots)
        try:
            take(origin, it)
            R["taken"].append(i)
        except Refused as e:
            n.refused.append((s.name, "read", e.args[0]))
            len(slots) > before and R["used"].append(i)          # it took its slot and then failed, so it is not skipped
    return R


class Board(Party):
    """Orders posts, writes marks and drops. kept maps the hash of a committee to its description and record."""

    def __init__(s, net, F): super().__init__(net, "board"); s.F, s.items, s.kept, s.beside = F, [], {}, {}
    def post(s, *xs): s.items += [("post", s.net.show(x)) for x in xs if x]
    def view(s, upto=None): return s.items[:upto]

    def states(s, it, K):
        d, rec = s.kept[K]
        x = it.get("header") or it.get("naming") or it
        if "block" in it and not s.keeps("item of one committee"):
            return any(y["K"] == K for y in it["block"]["namings"])
        signer = it.get("vk") or not s.keeps("belongs by what it states") and "j" in x | it and s.signer(x, it)
        return x.get("source") == rname(rec) or it.get("K") == K or not s.keeps("belongs by what it states") and signer in [v for _, v in d["keys"]]

    def signer(s, x, it):
        for d, rec in s.kept.values():
            if x.get("source") == rname(rec):
                return d["keys"][(x | it)["j"] - 1][1]

    @step("d", "rec", "word")
    def take(s, d, rec, word):
        """A first record. The word of the application holds its name."""
        must(fits=rec["K"] == khash(s.net, d) and rec["T"] == d["T"], once=rec["K"] not in s.kept)
        s.need(board_tests_the_name=rname(rec) == word)
        s.kept[rec["K"]] = d, rec
        return True

    @step("K")
    def prune(s, K):
        """Leaves out the posts that the reader on K skips, if they state K or its source, and deals on a source that the board does not keep. The wait for early posts is not made."""
        R = read(s, *s.kept[K], s.F, s.items)
        taken = R["taken"] + (R["used"] if s.keeps("a used slot stays") else [])
        says = lambda it: (it.get("header") or it.get("naming") or it).get("K", K) == K and not any(s.states(it, X) for X in s.kept if X != K)
        s.items = [x for i, x in enumerate(s.items) if i in taken or x[0] == "board" or not says(x[1])]
        return True

    @step("K")
    def close(s, K):
        d, rec = s.kept[K]
        out = read(s, d, rec, s.F, s.items)["out"]
        must(output=out)
        s.kept[out["rec"]["K"]] = out["desc"], out["rec"]
        s.need(mark_after_the_next_output=lambda: read(s, out["desc"], out["rec"], s.F, s.items)["out"])
        s.beside[rname(out["rec"])] = dict(rec=out["rec"], heads=[out["S"][j]["item"]["header"] for j in sorted(out["S"])], naming=out["naming"], posts=out["posts"])
        s.items.append(("board", dict(kind="mark", K=K, name=rname(out["rec"]))))
        s.items = [(o, x) for o, x in s.items if o == "board" or not s.states(x, K)]
        return True
