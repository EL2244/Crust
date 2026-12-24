"""Holders for names_serac_inputs.py, second part: Tables C, D and E of proofs/serac-robust.md, and the judge of Table F."""
from _names_serac_parties_batch import *

SIZES = (("B", KEY), ("q", 11), ("P", 6), ("B", KEY))
def challenge(tr, mp, W, J): w1 = (number(W) + (J >> r - 4)) % 16; ct = hashlib.shake_256(hashlib.shake_256(tr + mp).digest(64) + w1_encode(ps, w1)).digest(48); return w1, ct, sample_in_ball(ps, ct)
def admitted(p, c): return bool((star(c, c)[1:128]**2).sum() <= p.gmax)
def low(a): return add(a["xi"], const("q", 16 * OM * a["J"]), ("*", -16, ("poly", a["c"], ("k", a["kid"], "s2", 0))))
def masked(a): return add(("ip", a["c"], a["u"]), ("*", GAIN, ("ip", star(a["c"], a["c"]), ("k", a["kid"], "gam", 0))), a["kit"]["r"])
def rows(a, every=False):
    """The rows of a view by ring, for places with a reply. a holds public values and descriptions only."""
    out = {"B": add(a["W"], const("B", a["Wt"]))}; got = [s for s in (0, 1) if s in a["psi"] or every]
    if got: out["q"] = ("cat",) + tuple(add(("at", 768 * s, 768 * s + 768, low(a)), const("q", -a["psi"].get(s, np.zeros(768, np.int64)))) for s in got)
    if a.get("D") is not None: out["P"] = add(masked(a), const("P", -a["D"]))
    return out
def wires(atts, g, sizes=None, every=False):
    out, n = {}, sizes or {x: R.copies for x, R in RINGS.items()}
    for i, a in enumerate(atts):
        for x, e in rows(a, every).items(): out.setdefault(x, []).append(("W", n[x], (g, i), e))
    return {x: add(*v) for x, v in out.items()}
def verdict(a): return add(const("B", [1]), ("arc", arc_of(a["D"]), held(a["kit"], "cell")))
def poly(coef, slot, x):
    y = B.zero(1)
    for c in reversed(coef): y = B.mul(y, B.pt(x)) ^ np.uint8(c)
    return B.mul(y, B.pt(x ^ slot))
def answer_view(net, vw, coef): return H("answer", vw, coef if on(net, "polynomial in masks") else 0)
def sketch_mask(net, vx, dl, a, b): return own("q", ("sketch", vx if on(net, "view in sketches") else 0, dl if on(net, "dl in sketches") else 0, min(a, b), max(a, b)), 3, (a, b))
def pair_digest(net, kid, a, b, vx, dl): return H("pair", kid, (min(a, b), max(a, b)) if on(net, "pair in the digest") else 0, vx, dl if on(net, "dl in the digest") else 0)
def sketch_of(key, x, lay, vx, dl, a, b): return (dot(Fq, weigh("q", 3, 1280, (vx, dl)), stream(key, "q", 1280, ("mask2", vx), a, b, lay)) - x) % q
def response_row(net, kid, j, S, rid, i, c, vx, dl, m, lst, sk):
    x = ("W", 3, (vx, dl), add(const("q", m - lst), neg(cover(rid, j, i)), ("*", -int(lag(Fq, 0, j, S)), ("poly", c, ("k", kid, "s1", 0)))))
    return add(x, *[("*", -1 if j < l else 1, add(const("q", sk[l]), sketch_mask(net, vx, dl, j, l))) for l in S if l != j])
def singles(p, S, rid, a, i, h): return {("noise", l): value(kappa(rid, a, l)) for l in S} | {("pair", l, k): value(termkey(rid, a, l, k)) for l, k in combinations(S, 2)} | \
    {("dither", l): ("W", KEY, (h, l), value(dither(rid, a, l))) for l in S[:p.f + 1]} | {("list", l): ("W", 3, h, value(cover(rid, l, i))) for l in S}
def joint(h, parts, ring): return add(*[("W", RINGS[ring].copies, (h, "joint", n), e) for n, e in enumerate(parts)])      # parallel copies stand for one weight in the check ring
def sums(p, S, rid, a, i, h, x, xi):
    one = singles(p, S, rid, a, i, h); return {"x": ("X", h, x), "xi": ("W", 3, h, xi), "keys": joint(h, [e for k, e in one.items() if k[0] != "list"], "B"), "lists": joint(h, [e for k, e in one.items() if k[0] == "list"], "q")}
def summary(net, kid, j, kind, rws):
    """rws gives one form for each ring. The summary lists the forms with no constant, and the constant term under the weights."""
    h0 = H("st", kid, j, kind, rws); pub = At(net, {}, None)
    return dict(kid=kid, j=j, kind=kind, rows={x: strip(e) for x, e in rws.items()}, h0=h0, const={x: pub(("W", RINGS[x].copies, h0, e), "p") for x, e in rws.items()})
def digest(net, sm): return H("sm", sm if on(net, "rows in the summary") else sm | dict(rows=[x for e in sm["rows"].values() for x in leaves(e) if x[0] != "c"]))      # the descriptions stay
def spot(net, use, d, t, b): return (use, d, t, b) if on(net, "block in pads") else (use, d, t)
def audit_fields(net, al, i, S, slot): return (al if on(net, "attempt in signatures") else al[0], i if on(net, "index in signatures") else 0, S, slot if on(net, "slot in signatures") else 0)


class Holder(Preparer):
    def approve(s, kid, S, ctx, msg): s.approved.add((kid, S, ctx, msg))      # a word of the caller
    def live(s, al): return held(s.att, al)
    def close_(s, a, st=None):
        for n in a["items"]:
            x = s.items[n]
            if x["st"] == ("bound", a["al"]) or not s.keeps("close frees bound items"): x.update(st=("free",), shown=x["shown"] and s.keeps("mark outlasts a close"))
        if st == "held" and s.keeps("close erases y"): a.pop("y", None); a.update({"kit": {"r": a["kit"]["r"]}} if "kit" in a else {})      # y and the point of the verdict go
        if st: a["st"] = st
        else: del s.att[a["al"]]
        rid = a["al"][0]; left = [x["st"] for k, x in s.att.items() if k[0] == rid]
        if not set(left) - {"audit"} or not s.keeps("marks on indices last") and "ready" not in left: s.used[rid] = set()
    def bound(s, a, names): return all(s.items[n]["st"] == ("bound", a["al"]) for n in names)
    def once(s, a, name, rule):
        s.need(**{rule: name not in a["done"]}); a["done"].add(name)

    # ---- Table C
    @step("al", "ctx", "msg", "mp?", "mu?")
    def top(s, al, ctx, msg, mp=None, mu=None):
        a = s.live(al); ok = [x for x in s.approved if x[2:] == (ctx, msg)]
        s.need(ready=a["st"] == "ready", context=len(ctx) < 256, approval=bool(ok), approval_kid=not ok or any(x[0] == a["kid"] for x in ok), approval_S=not ok or any(x[1] == a["S"] for x in ok if x[0] == a["kid"] or not s.keeps("approval kid")))
        mp = mp if mp and not s.keeps("form M") else formatted(ctx, msg); tr = s.keys[a["kid"]]["tr"]
        if mu and not s.keeps("form mu"): tr, mp = mu[:64], mu[64:]
        a.update(st="top", mp=mp, tr=tr, d=[H("d1", a["g"], al, mp)], psi={}, D=None, pads={}, next=0, u=a["copy"][a["items"][0]]["u"], sent={})
        for n in a["items"][1:]: s.items[n]["shown"] = s.keeps("mark at Top") and s.items[n]["st"] == ("bound", al) or s.items[n]["shown"]
        W, out = s.at(a["kid"])(a["W"]), {}
        for t in (0, 1):
            for b, (lo, hi), O in a["p"].blocks(a["S"], t):
                if s.j in O: out[t, b] = B.mul(lag(B, 0, s.j, O), W.reshape(4, -1)[:, lo:hi].ravel()) & 1 ^ s.padded(a, ("top", t, b), O, "B", 4 * (hi - lo), spot(s.net, "top", a["d"][0], t, b))
        return out, a["token"]
    def padded(s, a, place, O, ring, n, label): a["pads"][place] = (O, ring, n, label); return s.pads(a["kid"], O, ring, n, label)
    @step("al", "W", "tokens", "ct?", "J?")
    def take_top(s, al, W, tokens, ct=None, J=None):
        a = s.live(al)
        if a["st"] != "top": raise Refused("order")
        try:
            s.need(count_of_tokens=set(tokens) == set(a["S"]), tokens=all(H("token", *al, l, a["token"] if l == s.j else x) == a["notes"].get(l) for l, x in tokens.items()))
            if not formed(B.zero(6144), W, 2): raise Refused("form")
        except Refused: s.close_(a); raise
        if J is not None and not s.keeps("J from the record"): a["J"] = J
        a["w1"], a["ct"], a["c"] = challenge(a["tr"], a["mp"], W, a["J"]); a.update(Wt=W, st="stage"); a["d"].append(H(a["d"][-1], W))
        if ct is not None and not s.keeps("form c"): a["ct"], a["c"] = ct, sample_in_ball(ps, ct)
        if s.keeps("admitted challenge") and not admitted(a["p"], a["c"]): s.close_(a, "held")
        return a["st"]
    @step("al", "kit?", "n?", "desc?")
    def stage(s, al, kit=None, n=None, desc=None):
        a = s.live(al); t = n if n is not None and not s.keeps("next stage") else a.get("next")
        if a["st"] != "stage" or bool(kit) != (t == 1): raise Refused("order")
        if kit:
            s.need(kit_held=kit in s.items); k = s.items.get(kit) or s.items.setdefault(kit, dict(desc, st=("free",)))
            if "cell" not in k: raise Refused("kind")
            s.need(kit_free=k["st"] == ("free",), kit_kid=k["kid"] == a["kid"])
        name = a["items"][1 + t]; s.need(stage_bound=s.bound(a, [name]))
        if s.keeps("mark on a stage"): s.items[name]["st"] = ("spent",)
        if kit:
            if s.keeps("mark on a kit"): k["st"] = ("spent",)
            a["kit"] = dict(k); a["d"].append(H(a["d"][-1], kit if on(s.net, "kit in the digest") else 0))
        at, out = s.at(a["kid"]), {}; x = at(low(a)); a.update(st="staged", now=t)
        for b, (lo, hi), O in a["p"].blocks(a["S"], t):
            if s.j in O: out[t, b] = (lag(Fq, 0, s.j, O) * x[lo:hi] + s.padded(a, ("low", t, b), O, "q", hi - lo, spot(s.net, "low", a["d"][-1], t, b))) % q
        if kit: out["D"] = (lag(FP, 0, s.j, a["S"]) * at(masked(a)) + s.padded(a, ("mask",), a["S"], "P", 1, ("mask", a["d"][-1]))) % P
        return out
    @step("al", "x", "D?")
    def take_stage(s, al, x, D=None):
        a = s.live(al)
        if a["st"] != "staged": raise Refused("order")
        t = a["now"]
        if not formed(Fq.zero(768), x) or (D is None) != (t == 0) or s.keeps("range of D") and t and not formed(FP.zero(1), D): s.close_(a); raise Refused("form")
        a["psi"][t], a["D"], a["next"] = x, D, t + 1; a["d"].append(H(a["d"][-1], x, D)); a["st"] = "release" if t else "stage"
        line = a["copy"][a["items"][1 + t]]["line"] if s.keeps("line from the item") else a["p"].line(len(s.bat[al[0]]["req"]["M"]))
        if s.keeps("window") and not a["p"].inside(x, line): s.close_(a, "held")
        return a["st"]
    def release(s, a):
        s.need(all_stages=len(a["psi"]) == 2, nonce_bound=s.bound(a, a["items"][:1])); held(a, "y")
        if s.keeps("mark on a nonce"): s.items[a["items"][0]]["st"] = ("spent",)
        a["z"] = (a["y"] + lag(Fq, 0, s.j, a["S"]) * (times(a["c"], s.keys[a["kid"]]["pts"]["s1", 0]) % q)) % q; s.close_(a, "after")
    @step("al", "keepers?")
    def fast(s, al, keepers=None):
        a = s.live(al); s.need(fast_state=a["st"] == "release")
        if a.get("D") is None: raise Refused("order")
        s.release(a); a["done"].add("fast"); at, vw, S, out, keys = s.at(a["kid"]), a["d"][-1], a["S"], {}, {}; keep = keepers if keepers and not s.keeps("keepers from S") else a["p"].keepers(S)
        w = wires([a], vw, dict(SIZES[:3])); ws = [at(w[x]) for x, _ in SIZES[:3]] + [np.repeat(at(verdict(a)), KEY)]
        for i in keep:
            for n, (x, size) in enumerate(SIZES):
                R, slot, key = RINGS[x], a["kit"]["slot"] * (n == 3), own(x, ("release", vw, i, n), size, (i,))
                out[i, n] = R.add(R.add(R.mul(lag(R, 0, s.j, S), at(value(key))), R.mul(lag(R, SLOT[slot], s.j, S), R.mul(at(draw(x, ("release blind", vw, i, n), size, True, slot=slot)), ws[n]))), s.pads(a["kid"], S, x, size, ("release", vw, i, n)))
                if i == s.j: keys[n] = at(key)
        z = (a["z"] + s.pads(a["kid"], S, "q", 1280, ("response", vw))) % q
        if keys:
            for i in keep: out[i, 3] = out[i, 3] ^ B.rand(KEY, True, "wrap", vw, s.j, i, [keys[n] for n in range(3)])
            z = (z + Fq.rand(1280, True, "lock", vw, s.j, [keys[n] for n in range(4)])) % q
        return out, z
    @step("al")
    def slow(s, al):
        a = s.live(al); s.need(slow_state=a["st"] == "release" or a["st"] == "after" and "fast" in a["done"])
        if a.get("D") is None: raise Refused("order")
        s.need(slow_once="slow" not in a["done"])
        if a["st"] != "after": s.release(a)
        a["done"].add("slow")
        return s.commit(("slow", al), "slow", a["kid"], a["d"][-1], a["S"], wires([a], a["d"][-1]), atts=[a])
    def on_slow(s, t): return True
    @step("al")
    def bpoint(s, al):
        a = s.live(al); t = held(s.tal, ("slow", al)); s.need(b_after_pass=t["st"] == "passed", given_up=not t["shut"])
        a["sent"]["b",] = (verdict(a), s.at(a["kid"])(verdict(a))); return a["sent"]["b",][1]
    @step("al", "coef", "slot?")
    def respond(s, al, coef, slot=None):
        a = s.live(al); t = held(s.tal, ("slow", al)); s.need(after_b=("b",) in a["sent"], given_up=not t["shut"], respond_once="m" not in a, count_of_coefficients=len(coef) == a["p"].f)
        if not all(type(c) is int and 0 <= c < 32 for c in coef): raise Refused("form")
        x = slot if slot is not None and not s.keeps("slot of the kit") else SLOT[a["kit"]["slot"]]
        s.need(own_point=same(poly(coef, x, s.j), s.at(a["kid"])(verdict(a)))); a["vx"] = answer_view(s.net, a["d"][-1], coef)
        a["m"] = (a["z"] + s.pads(a["kid"], a["S"], "q", 1280, ("mask2", a["vx"]))) % q; return a["m"]
    @step("al")
    def close(s, al): s.close_(s.live(al)); return True

    # ---- Table D
    @step("als")
    def refusals(s, als):
        xs = [s.live(al) for al in als]; s.need(count_of_refusals=1 <= len(xs) <= 4, refusals_distinct=len(set(als)) == len(als), refusals_held=all(a["st"] == "held" for a in xs), audited_once=not any("audited" in a["done"] for a in xs),
                                                one_S=len({a["S"] for a in xs}) < 2, one_kid=len({a["kid"] for a in xs}) < 2)
        if not xs or any("Wt" not in a for a in xs): raise Refused("order")
        for a in xs: a["done"].add("audited")
        g = H("refusals", [a["d"][-1] for a in xs]); return s.commit(("refusals", als), "refusals", xs[0]["kid"], g, xs[0]["S"], wires(xs, g, every=not s.keeps("rows with a reply")), atts=xs)
    def on_refusals(s, t): return True
    @step("name")
    def echo(s, name):
        t = held(s.tal, name); s.need(echo_kind=t["kind"] in ("slow", "refusals"), echo_after_reveal=t["st"] != "committed", echo_once=("echo", name) not in s.tal)
        t["shut"] = True; return s.commit(("echo", name), "echo", t["kid"], t["g"], t["S"], None, of=name)
    def on_echo(s, t): s.tal[t["of"]]["echoed"] = True; return True
    @step("name", "what", "seed?")
    def claim(s, name, what, seed=None):
        t = held(s.tal, name); s.need(claim_after_echo=t["echoed"]); at, kind = s.at(t["kid"]), what[0]; book = t.setdefault("sent", {})
        if any(a["al"] not in s.att for a in t.get("atts", ())): raise Refused("not held")      # a close has erased what was held
        if t["kind"] == "run": return s.runs[name[1]]["form"][what[1]]      # a row of the run for u, of degree two
        if kind == "term": return t["terms"][what[1]]
        if kind in ("blind", "wire", "word"): e = t["parts"][what[1]][("blind", "wire", "word").index(kind)]
        else: a = t["atts"][what[1]]; row = rows(a, not s.keeps("rows with a reply"))
        if kind == "pads":
            s.need(pads_of_rows=what[2] in a["pads"]); O, ring, n, label = a["pads"].get(what[2]) or what[2]
            out = {l: stream(at(pairkey(a["kid"], s.j, l)), ring, n, label, s.j, l, s.lay(a["kid"])) for l in O if l != s.j}; a.setdefault("claimed", {}).update({(what[2], l): v for l, v in out.items()}); return out
        if kind in ("part", "rows"):      # rows on a range of places, under the weights of the tally or one by one
            e = ("col" if what[2] == "B" else "at", what[3], what[4], held(row, what[2]))
            if kind == "part": e = ("W", RINGS[what[2]].copies, seed if seed and not s.keeps("weights of claims") else (t["g"], what), e)
        s.need(whole_rows=kind != "summand")
        if kind == "summand": e = ("poly", a["c"], ("k", a["kid"], "s2", 0)) if what[2] == "s2" else a["kit"]["r"]
        book[what] = (e, at(e)); return book[what][1]
    @step("rid", "other", "al?", "place?", "label?")
    def sign_pad(s, rid, other, al=None, place=None, label=None):
        if al: a = s.live(al); s.need(claimed_value=(place, other) in a.get("claimed", {})); kid = a["kid"]; O, ring, n, lab = a["pads"].get(place) or label
        else: b = held(s.bat, rid); s.need(claimed_value=other in b["claimed"]); kid, ring, n, lab = b["kid"], "q", 4, ("pad", 1, rid)
        v = stream(s.at(kid)(pairkey(kid, s.j, other)), ring, n, lab, s.j, other, s.lay(kid)); return v, s.sign(kid, "claim", dispute(s.net, rid, tuple(sorted((s.j, other))), ring, n, whole_label(lab, s.j, other)), v)
    def index(s, a, i):
        used = s.used[a["al"][0]]; s.need(range_of_the_index=i in range(a["p"].idx), unused_index=i not in used); used.add(i); a["i"] = i
    def listed(s, a): i = a["i"]; return dict(list=a["lists"][i], salt=a["salts"][i], path=path(a["tree"], a["al"][1] * a["p"].idx + i % a["p"].idx))
    @step("al", "i")
    def audit(s, al, i):
        a = s.live(al); s.need(audit_state=a["st"] in ("ready", "void"), audit_nonce=s.bound(a, a["items"][:1]), audit_stages=a["st"] != "ready" or s.bound(a, a["items"][1:])); s.index(a, i)
        for n in a["items"]:
            if s.keeps("drop at an audit"): s.items[n]["st"] = ("dropped",)
        a.update(was=a["st"], st="audit", sent={}); return s.commit(("audit", al, i), "audit", a["kid"], a["g"], a["S"], None)
    def on_audit(s, t): return True
    def audited(s, al): a = s.live(al); s.need(audit_pass=s.passed(("audit", al, a.get("i")))); return a
    @step("al")
    def opening(s, al):
        a = s.audited(al); s.once(a, "opening", "opening_once")
        a["opened"] = dict(kappa=a["kappa"], keys=a["keys"], a=a["a"], u=s.at(a["kid"])(dither(*al, s.j)) if s.j in a["S"][:a["p"].f + 1] else None, low=a["dj"] if a["void"] else a["dj"] % OM) | s.listed(a); return a["opened"]
    @step("al", "seed")
    def sums(s, al, seed):
        a = s.audited(al); s.need(sums_after_opening="opened" in a); s.once(a, "sums", "sums_once"); a.update(seed=seed, h=H("weights", ("audit", al, a["i"]), seed)); at = s.at(a["kid"])
        for k, e in sums(a["p"], a["S"], *al, a["i"], a["h"], a["copy"][a["items"][0]]["x"], a["xi"]).items(): a["sent"][k,] = (e, at(e))
        return {k: a["sent"][k,][1] for k in ("x", "xi", "keys", "lists")}
    @step("al", "what", "a?", "i?")
    def single(s, al, what, a=None, i=None):
        x = s.audited(al); s.need(single_after_sums="h" in x, owner_in_S=set(what[1:]) <= set(x["S"])); n = a if a is not None and not s.keeps("this attempt") else al[1]; i = i if i is not None and not s.keeps("this index") else x["i"]
        e = held(singles(x["p"], tuple(sorted(set(x["S"]) | set(what[1:]))), al[0], n, i, x.get("h")), what); x["sent"][what] = (e, s.at(x["kid"])(e)); return x["sent"][what][1]
    @step("al", "i")
    def show(s, al, i): a = s.live(al); s.need(list_after_response="m" in a, list_once="show" not in a["done"]); s.index(a, i); a["done"].add("show"); return s.listed(a)
    @step("al", "dl")
    def sketch(s, al, dl):
        a = s.live(al); s.need(sketch_after_list="show" in a["done"]); s.once(a, "sketch", "sketch_once"); at, vx = s.at(a["kid"]), held(a, "vx")
        a.update(dl=dl, sk=s.net.bend(s.j, "sketch", {l: sketch_of(at(pairkey(a["kid"], s.j, l)), at(sketch_mask(s.net, vx, dl, s.j, l)), s.lay(a["kid"]), vx, dl, s.j, l) for l in a["S"] if l != s.j}, w=weigh("q", 3, 1280, (vx, dl)))); return a["sk"]
    @step("al", "other", "value?")
    def sign_sketch(s, al, other, value=None):
        a = s.live(al); v = value if value is not None and not s.keeps("sent sketch") else held(held(a, "sk"), other); return v, s.sign(a["kid"], "sketch", pair_digest(s.net, a["kid"], s.j, other, a["vx"], a["dl"]), v)
    @step("kind", "name", "what?", "rows?")
    def account(s, kind, name, what=None, rows=None):
        if kind == "word": t = held(s.tal, name); s.need(account_after_reveal=t["st"] != "committed", word_of_an_echo=not t["wires"]); kid, rws = t["kid"], {"B": add(t["parts"]["B"][2], const("B", t["m"]["B"]))}
        elif kind == "response": a = s.live(name); kid = a["kid"]; rws = {"q": response_row(s.net, kid, s.j, a["S"], name[0], held(a, "i"), a["c"], a["vx"], held(a, "dl"), s.net.bend(s.j, "sent", a["m"]), s.net.bend(s.j, "shown", a["lists"][a["i"]]), a["sk"])}
        else:
            x = dict(points=s.att, claims=s.tal, dead=s.bat)[kind]; x = held(x, name); kid, book = x["kid"], x.get("claimed" if kind == "dead" else "sent", {}); s.need(sent_values=all(w in book for w in what))
            got = [book.get(w) or (verdict(x), s.at(kid)(verdict(x))) for w in what]; rws = {}
            for e, v in got: y = ring_of(e); rws.setdefault(y, []).append(add(e, neg(("c", y, s.net.bend(s.j, "told", v)))))
            rws = {y: ("cat",) + tuple(v) for y, v in rws.items()}
        if rows and not s.keeps("own statement"): rws = rows
        if s.j not in s.net.lies: s.need(zero_rows=not any(s.at(kid)(e).any() for e in rws.values()))
        return s.sign(kid, "summary", digest(s.net, summary(s.net, kid, s.j, (kind, name, what), rws)))      # the signature alone leaves
    @step("al", "what")
    def seal(s, al, what):
        a = s.live(al); f = audit_fields(s.net, al, a.get("i"), a["S"], a["copy"][a["items"][0]]["slot"]); s.need(seal_sent="opened" in a if what == "opened" else what in a.get("sent", {}))
        if what == "opened": v = a.get("opened") or dict(a=a["a"], kappa=a["kappa"]); return v, s.sign(a["kid"], "opened", f, v)
        v = held(a["sent"], what)[1]; return v, s.sign(a["kid"], "point", f, a["seed"], what if on(s.net, "sum in signatures") else 0, v)

    # ---- Table E: no state
    @step("sm", "sig", "vk?", "seal?")
    def answer(s, sm, sig, vk=None, seal=False):
        kid, j = sm["kid"], sm["j"]; p = held(s.keys, kid)["p"]; key = vk if vk and not s.keeps("key of the prover") else held(dict(enumerate(p.claims, 1)), j); h = digest(s.net, sm); leaf = [x for e in sm["rows"].values() for x in leaves(e)]
        s.need(signed_summary=s.net.valid(key, sig, kid, "summary" if on(s.net, "tags") else 0, j, h), no_veil=all(x[2][0] != "veil" for x in leaf if x[0] in "dow"), kid_of_descriptions=all(x[1] == kid for x in leaf if x[0] == "k"),
               ring_of_a_stored_point=all(len(x) == 4 and ring_of(x) == y for y, e in sm["rows"].items() for x in leaves(e) if x[0] == "k"),
               ring_of_a_drawn_wire=all(ring_of(x) == y for y, e in sm["rows"].items() for x in leaves(e) if x[0] != "k"))
        at = s.at(kid, j); out = {x: RINGS[x].add(RINGS[x].add(at(("W", RINGS[x].copies, sm["h0"], e), "h"), sm["const"][x]), at.veil(RINGS[x], ("veil", x, j, h), RINGS[x].copies)) for x, e in sm["rows"].items()}
        return (out, s.sign(kid, "value", h, out)) if seal else out
    def ends(s, kid, Bset, tag, D, signed):
        p = held(s.keys, kid)["p"]; who = [x[0] for x in signed]
        if len(signed) != 2 or not set(Bset) | set(who) <= set(p.all): raise Refused("form")
        s.need(two_signatures=all(s.net.valid(p.claims[l - 1], sig, kid, tag if on(s.net, "tags") else 0, l, D, v) for l, v, sig in signed), distinct_ends=who[0] != who[1], ends_are_members=set(who) <= set(Bset), different_values=not same(signed[0][1], signed[1][1]))
    @step("kid", "rid", "pair", "ring", "n", "label", "signed", "D?", "seal?")
    def key(s, kid, rid, pair, ring, n, label, signed, D=None, seal=False):
        D = D if D and not s.keeps("form the digest") else dispute(s.net, rid, pair, ring, n, label); s.ends(kid, pair, "claim", D, signed); v = s.at(kid)(value(pairkey(kid, *pair)))
        return (v, s.sign(kid, "point", D, v)) if seal else v
    @step("kid", "pair", "vx", "dl", "signed", "D?", "seal?")
    def pair(s, kid, pair, vx, dl, signed, D=None, seal=False):
        D = D if D and not s.keeps("form the digest") else pair_digest(s.net, kid, *pair, vx, dl); s.ends(kid, pair, "sketch", D, signed); v = (s.at(kid)(value(pairkey(kid, *pair))), s.at(kid)(value(sketch_mask(s.net, vx, dl, *pair))))
        return (v, s.sign(kid, "point", D, v)) if seal else v


class Judge(Party):
    """It holds profile, kid and the name of the set-up as published, and gives the set of parties that a certificate names."""
    def __init__(s, net, p, kid, su): super().__init__(net, "judge"); s.p, s.kid, s.su = p, kid, su
    def ok(s, keys, j, sig, tag, *x): return j in s.p.all and s.net.valid(keys[j - 1], sig, s.kid, tag if on(s.net, "tags") else 0, j, *x)
    def keys(s, claims): return claims if claims and not s.keeps("keys of a judge") else s.p.claims
    def line(s, keys, entries, tag, ring, pick, x, *h):
        """The value at x of the polynomial through signed values."""
        s.need(signed_entries=all(s.ok(keys, l, sig, tag, *h, v) for l, v, sig in entries), distinct_signers=len({e[0] for e in entries}) == len(entries), count_of_signers=len(entries) > 2 * s.p.f)
        pts = {l: pick(v) for l, v, _ in entries}; base = dict(list(pts.items())[:s.p.f + 1]); s.need(entries_fit=all(same(through(ring, base, l), v) for l, v in pts.items())); return through(ring, base, x)
    @step("sm", "sig", "entries", "claims?")
    def on_account(s, sm, sig, entries, claims=None):
        keys, j, h = s.keys(claims), sm["j"], digest(s.net, sm); s.need(signed_by_the_prover=s.ok(keys, j, sig, "summary", h))
        return {j} if any([s.line(keys, entries, "value", RINGS[x], lambda v: v[x], j, h).any() for x in sm["rows"]]) else set()
    @step("rid", "pair", "ring", "n", "label", "claim", "entries", "plain?", "setup?")
    def on_key(s, rid, pair, ring, n, label, claim, entries, plain=None, setup=None):
        D = dispute(s.net, rid, pair, ring, n, label); j, v, sig = claim; s.need(signed_claim=s.ok(s.p.claims, j, sig, "claim", D, v), claim_of_a_member=j in pair); key = s.line(s.p.claims, entries, "point", B, lambda y: y, 0, D)
        label = label[:-1]      # stream() writes the pair
        true = RINGS[ring].rand(n, ring != "B", key, label, *pair) if plain and not s.keeps("layer key at a judge") else stream(key, ring, n, label, *pair, (s.kid, setup if setup and not s.keeps("setup at a judge") else s.su)); return set() if same(true, v) else {j}
    @step("pair", "vx", "dl", "claim", "entries", "D?")
    def on_sketch(s, pair, vx, dl, claim, entries, D=None):
        D = D if D and not s.keeps("digest at a judge") else pair_digest(s.net, s.kid, *pair, vx, dl); j, v, sig = claim; s.need(signed_claim=s.ok(s.p.claims, j, sig, "sketch", D, v), claim_of_a_member=j in pair)
        key, x = (s.line(s.p.claims, entries, "point", R, lambda y: y[n], 0, D) for n, R in enumerate((B, Fq))); return set() if same(sketch_of(key, x, (s.kid, s.su), vx, dl, *pair), v) else {j}
    @step("req", "a", "i", "slot", "seed", "what", "claim", "entries", "others?")
    def on_audit(s, req, a, i, slot, seed, what, claim, entries, others=None):
        rid, S = H("name", req), req["S"]; f, h = audit_fields(s.net, (rid, a), i, S, slot), H("weights", ("audit", (rid, a), i), seed); j, c, sig = claim
        s.need(signed_claim=s.ok(s.p.claims, j, sig, "opened", f, c), signers_are_S={e[0] for e in entries} == set(S) and j in S, own_claims_only=what == ("x",) or what[0] in ("noise", "pair", "dither", "list") and j in what[1:])
        ring = RR if what == ("x",) else Fq if what[0][:4] == "list" else B; v = s.line(s.p.claims, entries, "point", ring, lambda y: y, j if ring is RR else 0, f, seed, what if on(s.net, "sum in signatures") else 0)
        return set() if same(*expected(s.p, S, rid, a, slot, h, what, j, (others if others and not s.keeps("own claims only") else {}) | {j: c}, v)) else {j}


def claimed(p, rid, a, h, what, cl, by):
    c = cl[by]
    if what[0] == "noise": return c["kappa"]
    if what[0] == "pair": return c["keys"][what[1] + what[2] - by]
    if what[0] == "dither": return dot(B, weigh("B", KEY, 6144, (h, what[1])), c["u"])
    return dot(Fq, weigh("q", 3, 1280, h), (noise(p, rid, a, by, c["kappa"], c["a"])[0] - c["list"]) % q)
def expected(p, S, rid, a, slot, h, what, j, cl, v):
    """The two sides of a test on (A2): what the points give, and what the claims give."""
    if what == ("x",): return RR.mul(lag(RR, SLOT[slot], j, S), K * v % R17)[:, 0], chi(h) @ cl[j]["a"] % R17
    if len(what) > 1: return v, claimed(p, rid, a, h, what, cl, j if j in what[1:] else what[1])
    ring = "q" if what == ("lists",) else "B"; parts = [k for k in singles(p, S, rid, a, 0, h) if (k[0] == "list") == (ring == "q")]; R, xs = RINGS[ring], [claimed(p, rid, a, h, k, cl, k[1]) for k in parts]
    return v, R.total(np.stack([dot(R, weigh(ring, R.copies, len(x), (h, "joint", n)), x) for n, x in enumerate(xs)]))
