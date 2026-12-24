"""Names, labels, the test of Name, Verify and the reader for plain_pads_inputs.py (Tables B, D and E of proofs/enrolled-pads.md). All of this reads public values only."""
from _inputs_kit import rising
from _plain_pads_code import *

NOPOST = b"no post"


def hashK(K): return Hh("committee", K["T"], K["D"], [k is None for k in K["keys"]], b"".join(b"".join(k) for k in K["keys"] if k), K["desc"] and Hh("desc", K["desc"]))
def rec_name(rec): return Hh("name", rec)
def fits(net, rec, name, K, rule): return rec["K"] == hashK(K) and len(rec["entries"]) == len(K["keys"]) and (not net.on(rule) or rec_name(rec) == name)
def body(it): return Hh({k: v for k, v in it.items() if k != "sig"})
def signed(net, sk, it): return dict(it, sig=net.sign(sk, it["kind"], body(it)))
def valid(net, keys, it): return keys is not None and net.valid(keys[1], it["sig"], it["kind"], body(it))
def place(K, j): return K["keys"][j - 1] if isinstance(j, int) and 1 <= j <= len(K["keys"]) else None


def misfit(net, K):
    """The test on a committee that fails, if any."""
    tests = {"sizes of a committee": 1 <= K["T"] <= len(K["keys"]) <= 1024, "degree below the threshold": 1 <= K["D"] <= K["T"], "lengths of keys": all(k is None or [len(x) for x in k] == [32, 32] for k in K["keys"])}
    return next((r for r, ok in tests.items() if net.on(r) and not ok), None)


def deals(net, form, d):
    """One above the degree of the shares of a committee or description."""
    return len(d.get("keys") or d["entries"]) - d["T"] + 1 if form["degree"] and not net.on("degree from the description") else d["D"]


def pair(net, post, j):
    """What names a pair, apart from the order number."""
    return (post["K"], post["vk"] if net.on("label holds the signing key") else b"", post["ek"] if net.on("label holds the KEM key") else b"", j)


def index(net, post, o, term):
    """The place of the root for o in a post."""
    if post["form"]["chain"] and not net.on("a root for each number"):
        return term - post["term"]
    return post["orders"].index(o) if o in post["orders"] else None


def tree_label(net, post, j, o):
    one = post["form"]["chain"] and not net.on("a root for each number") or not net.on("label holds the number")
    return ("pair",) + pair(net, post, j) + (0 if one else o,)


def root_of(net, post, j, o, term):
    d = index(net, post, o, term)
    return post["roots"][d][j - 1] if d is not None and 0 <= d < len(post["roots"]) and j <= len(post["roots"][d]) else None


def name_ok(net, R, d):
    """The test of Name, on what the reader R keeps."""
    N2, named, K = len(d["entries"]), [e for e in d["entries"] if e != NOPOST], R["Kdesc"]
    if d["K"] != R["K"] or d["source"] != R["name"] or not R["form"]["degree"] and d["D"] != d["T"] or net.on("degree below the threshold") and not 1 <= d["D"] <= d["T"]:
        return False
    if net.on("sizes of a description") and not d["T"] <= N2 <= 1024 or net.on("few entries with no post") and N2 - len(named) >= deals(net, R["form"], d):
        return False
    if net.on("named posts are kept") and any(e not in R["posts"] for e in named):
        return False
    posts = [R["posts"][e] for e in named if e in R["posts"]]
    if net.on("no key twice") and not len({x["vk"] for x in posts}) == len({x["ek"] for x in posts}) == len(posts):
        return False
    for e, x in ((e, R["posts"][e]) for e in named if e in R["posts"]):
        old = R["form"]["chain"] and x["K"] != R["K"] and e in R["older"]
        if net.on("post is signed") and not valid(net, (x["ek"], x["vk"]), x) or net.on("post states K") and not (x["K"] == R["K"] or old):
            return False
        if net.on("post states form and code") and (x["form"], x["code"]) != (R["form"], spec_of(net, R, d)) or net.on("post lists the number") and d["o"] not in x["orders"]:
            return False
    if R["form"]["chain"] and K["desc"]:
        loud = [j for j in range(1, len(K["keys"]) + 1) if j not in d["silent"] and not slept(R, j)]
        if net.on("hand-overs are kept") and any(j not in R["hands"] for j in loud):
            return False
        asked = [(j, e, index(net, R["posts"][e], d["o"], R["term"])) for j in loud if j in R["hands"] for e in named if e in R["older"]]
        if net.on("hand-overs hold each key") and any(at is None or R["hands"][j]["keys"].get(e, (99,))[0] > at for j, e, at in asked):
            return False
    return True


def slept(R, j):
    """The post of place j states another committee than the description of K does."""
    d = R["Kdesc"]["desc"]
    return d["entries"][j - 1] in R["older"] and R["older"][d["entries"][j - 1]]["K"] != d["K"]


def formed(net, x, N):
    """The form of an enrolment."""
    if len(x["cts"]) != N or len(x["roots"]) != len(x["orders"]) or any(len(r) != N for r in x["roots"]):
        return False
    return (not net.on("lengths in a post") or len(x["ek"]) == len(x["vk"]) == 32) and (not net.on("rising numbers") or 1 <= len(x["orders"]) <= 16 and rising(x["orders"]))


def spec_of(net, R, d):
    spec = R["code"] if net.on("code from the store") else d.get("code", R["code"])
    return spec if not net.on("sizes of the code") or sizes(spec) else None


def statement(net, st):
    """The hash of the statement that the weights read."""
    cut = [k for k, r in (("c", "weights read offsets"), ("plus", "weights read the successor"), ("desc", "weights read the description")) if not net.on(r)]
    return Hh("statement", {k: v for k, v in st.items() if k not in cut})


def challenge(net, st, mroot): return Hh("challenge", statement(net, st), mroot if net.on("weights read the mask") else b"")
def mask_label(net, ek, st): return ("mask", ek, Hh(st) if net.on("mask label holds the statement") else b"")
def plus_label(net, ek, source, j, o): return ("successor", ek, source, j, o if net.on("successor label holds the number") else 0)
def pick_J(net, C, w, U, coin): return draw_J(C, "coin", coin) if coin else draw_J(C, w, U if net.on("columns read U") else 0)


def relations(C, T2, entry, O, c, skip=0):
    """The relations of step 5 for each field. T2 - 1 is the size of the base."""
    out = []
    for f, (p, m, _) in enumerate(C.fields):
        I = lambda w, rows=m, at=0: np.eye(m, rows, at, dtype=np.int64) * (w % p)
        own = lambda w: [(I(w * r["mu"][f], r["rows"][f], skip), ("own", i)) for i, r in enumerate(entry["roots"])]
        rel = {0: (own(1) + [(I(-1), ("plus", 0))], entry["off"][f])}
        for k in c:
            lam = weights(range(T2), k, p)
            rel[k] = (own(lam[0]) + [(I(lam[b]), ("pad", b)) for b in range(1, T2) if b not in O] + ([] if k in O else [(I(-1), ("pad", k))]), entry["off"][f] * lam[0] - c[k][f])
        out.append(rel)
    return out


def own_entry(net, R, j, last):
    if last is None:
        return R["rec"]["entries"][j - 1]
    off = [v * 0 for v in R["rec"]["entries"][j - 1]["off"]] if net.on("offset zero in later deals") else R["rec"]["entries"][j - 1]["off"]
    return dict(roots=[dict(mu=[1] * len(off), label=last["label"], root=last["plus"], rows=[len(v.x) for v in off])], off=off)


def verify(net, R, head, rest, d, last, coin=None):
    spec, j, O, c, N2, D = spec_of(net, R, d), head["j"], set(head["O"]), rest["c"], len(d["entries"]), deals(net, R["form"], d)
    if spec is None or net.on("small open set at Verify") and len(O) >= D:
        return False
    C, want = code(spec), set(range(D, N2 + 1))
    if not set(c) <= want or net.on("one offset for each place") and set(c) != want or any(v.x.shape != (m, C.ell) for k in c for v, (_, m, _) in zip(c[k], C.fields)):
        return False
    entry = own_entry(net, R, j, last) if net.on("own roots are formed") or "entry" not in rest else rest["entry"]
    roots = {("own", i): (r["label"], r["root"], r["rows"]) for i, r in enumerate(entry["roots"])}
    m, ek = [m for _, m, _ in C.fields], place(R["Kdesc"], j)[0]
    roots["plus", 0] = (plus_label(net, ek, R["name"], j, d["o"]), rest["plus"], m)
    for k in set(range(1, N2 + 1)) - O:
        x = R["posts"].get(d["entries"][k - 1])
        root = x and root_of(net, x, j, d["o"], R["term"])
        if not root and net.on("empty entries are open"):
            return False
        roots["pad", k] = (tree_label(net, x, j, d["o"]), root, m) if root else None
    st = dict(kind="deal", source=R["name"], desc=Hh("desc", d), j=j, ptr=head["ptr"], own=[r["root"] for r in entry["roots"]], O=sorted(O), c=c, plus=rest["plus"])
    w = challenge(net, st, rest["mroot"])
    J = pick_J(net, C, w, rest["U"], coin) if net.on("columns are formed") else rest.get("J") or pick_J(net, C, w, rest["U"], coin)
    rels = relations(C, D, entry, O, c, 0 if net.on("rows of the share are formed") else rest.get("skip", 0))
    return check_proof(net, C, w, J, roots, rels, mask_label(net, ek, st), rest["mroot"], rest["U"], rest["open"], rest["mopen"])


def output(net, R, d, S):
    C, entries = code(spec_of(net, R, d)), []
    L = [dict(zip(range(len(S)), weights([s["j"] for s in S], 0, p))) for p, _, _ in C.fields]
    for k, e in enumerate(d["entries"], 1):
        x, off = R["posts"].get(e), C.zero()
        for i, s in enumerate(S):
            off = [v + s["c"][k][f] * L[f][i] for f, v in enumerate(off)] if k in s["c"] else off
        entries.append(dict(off=off, roots=[dict(mu=[l[i] for l in L], j=s["j"], label=x and tree_label(net, x, s["j"], d["o"]), root=x and root_of(net, x, s["j"], d["o"], R["term"]), rows=[m for _, m, _ in C.fields])
                                            for i, s in enumerate(S) if k not in s["O"]]))
    K2 = dict(T=d["T"], D=d["D"], desc=d, keys=[(R["posts"][e]["ek"], R["posts"][e]["vk"]) if e in R["posts"] else None for e in d["entries"]])
    rec = dict(K=hashK(K2), origin=[s["h"] for s in S], entries=entries)
    older = {e: R["posts"][e] for e in (d["entries"] if net.on("older posts were named") else R["posts"]) if e in R["posts"]}
    return dict(desc=d, K=K2, rec=rec, name=rec_name(rec), S=[(s["j"], [l[i] for l in L]) for i, s in enumerate(S)], older=older, before=R["Kdesc"], term=R["term"] + 1)


def read(net, src, view):
    """The reader. src holds K, record, name, form, code, term, and in the form with chains the named older posts and the committee before K."""
    K = src["K"]
    R = dict(K=hashK(K), Kdesc=K, name=src["name"], rec=src["rec"], form=src["form"], code=src["code"], term=src["term"], older=src["older"], posts=dict(src["older"]),
             hands={}, greets={}, votes={}, approved={}, live=None, slots={}, standing={}, first={}, coins={}, out=None)
    if misfit(net, K) or not fits(net, src["rec"], src["name"], K, "record hashes at the reader"):
        return R
    named = set(K["desc"]["entries"]) - {NOPOST} if src["form"]["chain"] and K["desc"] else set()
    if set(src["older"]) - named and net.on("older posts were named"):
        return R
    if src["form"]["chain"] and K["desc"] and net.on("what stays with the record is tested"):
        if misfit(net, src["before"]) or hashK(src["before"]) != K["desc"]["K"] or any(e != NOPOST and Hh("post", src["older"].get(e)) != e for e in K["desc"]["entries"]):
            return R
    for it in view:
        kind = it["kind"]
        if kind == "greet":
            if it["K"] == R["K"] and valid(net, place(K, it["j"]), it):
                R["greets"].setdefault(it["j"], it)
        elif R["out"]:
            continue
        elif kind == "enrol" and (it["K"] == R["K"] or not net.on("post states K")) and formed(net, it, len(K["keys"])):
            R["posts"].setdefault(Hh("post", it), it)
        elif kind == "hand" and src["before"] and it["name"] == R["name"] and (not net.on("hand-over is signed") or valid(net, place(src["before"], it["j"]), it)):
            R["hands"].setdefault(it["j"], it)
        elif kind == "coin" and (it["post"] in R["first"] or not net.on("coin after the slot")):
            R["coins"].setdefault(it["post"], it["value"])
        elif kind == "approve" and (not net.on("approval is signed") or valid(net, place(K, it["j"]), it)):
            d, h = it["desc"], Hh("desc", it["desc"])
            if h not in R["approved"] and d["o"] > (R["live"]["o"] if R["live"] else 0) and name_ok(net, R, d):
                votes = R["votes"].setdefault(h, [])
                if it["j"] not in votes or not net.on("distinct approvals"):
                    votes.append(it["j"])
                if len(votes) >= (K["T"] - (not net.on("approvals of T places")) if not src["form"]["degree"] or net.on("approvals stay at T") else K["D"]):
                    R["approved"][h] = R["live"] = d
        elif kind in ("deal", "first", "second"):
            take_deal(net, R, it)
    return R


def coin_for(net, R, h): return R["coins"].get(h) if net.on("coin names the post") else next(iter(R["coins"].values()), None)


def take_deal(net, R, it):
    head, coined = it["head"], R["form"]["coin"]
    d, h, j = R["approved"].get(head["desc"]), Hh("head", head), head["j"]
    if (it["kind"] == "deal") == coined or d is None or head["source"] != R["name"] or not place(R["Kdesc"], j) or not set(head["O"]) <= set(range(1, len(d["entries"]) + 1)):
        return
    if net.on("header is signed") and not net.valid(place(R["Kdesc"], j)[1], it["sig"], it["kind"], h, it.get("more")):
        return
    last = R["standing"].get(head["ptr"]) if net.on("earlier deal stands") else R["slots"].get(head["ptr"])
    if head["ptr"] and (last is None or net.on("earlier deal is its own") and last["j"] != j or net.on("earlier deal is lower") and last["o"] >= d["o"]):
        return
    rest, coin = it["rest"], None
    if it["kind"] == "second":
        coin = coin_for(net, R, h)
        if h not in R["first"] or coin is None or it["more"] != Hh("rest", rest) or net.on("second post holds openings") and set(rest) != {"open", "mopen"}:
            return
        rest = dict(R["first"].pop(h), **rest)
    else:
        if net.on("rest has its hash") and head["rest"] != Hh("rest", rest) or net.on("one slot") and (j, d["o"]) in R["slots"] or h in R["slots"]:
            return
        R["slots"][j, d["o"]] = R["slots"][h] = dict(j=j, o=d["o"], plus=rest["plus"], label=plus_label(net, place(R["Kdesc"], j)[0], R["name"], j, d["o"]))
        if it["kind"] == "first":
            R["first"][h] = rest
            return
    key = ("verify", R["name"], Hh(R["rec"]), h, Hh(rest), coin)
    if key not in net.memo:
        net.memo[key] = verify(net, R, head, rest, d, last, coin)
    if net.memo[key]:
        R["standing"][h] = dict(R["slots"][h], h=h, desc=head["desc"], O=set(head["O"]), c=rest["c"])
        S = [s for s in R["standing"].values() if s["desc"] == head["desc"]]
        if len(S) == deals(net, R["form"], R["Kdesc"]) and (d is R["live"] or not net.on("only the live one ends")):
            R["out"] = output(net, R, d, sorted(S, key=lambda s: s["j"]))
