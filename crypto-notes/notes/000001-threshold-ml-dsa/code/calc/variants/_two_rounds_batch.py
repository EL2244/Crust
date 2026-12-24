"""The steps of a batch for two_rounds_inputs.py (proofs/moulin-two-rounds.md)."""
from _two_rounds_parts import *

LINK = ["deal", "take", "coin 0", "fit", "summed", "coin 1", "refuse", "link", "linked"]
OPEN = ["enter", "gamma", "check", "opened"]
same = lambda a, b: H(a) == H(b)


def layout(kind, who, S, f, K, count, told, builds):
    """Roles, slots and bounds. Parties and the coordinator form them alike. told holds copies from the task."""
    helped = kind == "helped"
    holders = tuple(sorted(set(S) | set([j for j in who if j not in S][:count - len(S)]))) if helped else who
    if helped and not builds("holders hold the signers"):
        holders = who[:count]
    kp = max((len(who) + 1) // 2 - f, 1) if helped else 1
    idx, sizes = places(kind, K)
    L = dict(kind=kind, who=who, S=S, f=f, K=K, holders=holders, kp=kp, idx=idx, sizes=sizes, n=sum(sizes), slots=(0,) + tuple(range(len(who) + 1, len(who) + kp)), cap=R0,
             rounders=S if helped else (S if kind == "plain" else who)[:f + 1], Sp=S[:f + 1] if kind == "plain" else S if helped else who, dealers=who if helped else who[:2 * f + 1], links=[bounds(n, f) for n in sizes])
    L["bound"] = [(f + 1) * (x["W"] - x["V"]) for x in L["links"]]
    for k, rule in (("rounders", "rounders"), ("slots", "slots"), ("bound", "bounds"), ("Sp", "speakers")):
        if k in told and not builds(rule):
            L[k] = told[k]
    L["adders"], L["polys"] = who if helped else L["rounders"], [-(-n // kp) for n in sizes]
    L["deals"] = lambda i: (("mask", sum(L["polys"]) + NF[i], f + kp - 1), ("link", len(sizes) * R, f + (2 * kp - 2 if builds("degree of the link's mask") else kp - 1)))
    L["where"] = np.concatenate([sum(L["polys"][:l]) * kp + np.arange(n) for l, n in enumerate(sizes)])        # the place of each value among polynomials and slots
    L["names"] = [("one",) if builds("name of the lane of ones") else (S[0], 0)] + [(g if builds("H3 names g") else 0, l if builds("H3 names the lane") else 0) for g in S for l in range(LN)] if helped else []
    L["emax"] = emax(L["links"], f)
    return L


def after(i, ring, n):
    k = ring.index(i)
    return (ring[k + 1:] + ring[:k])[:n]


def spread(L, x, weight, p):
    """From polynomials to values: each slot takes its weight."""
    return (x[..., None] * weight % p).reshape(*x.shape[:-1], -1)[..., L["where"]]


class Maker(Party):
    def __init__(s, net, j, corrupt, store):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.batches, s.approvals, s.setting, s.builds, s.evil = j, store, {}, [], None, net.builds, {}

    def held(s, ok):
        if not ok:
            raise Refused("held")

    def turn(s, bid, name, rule="held"):
        """The batch, if this step is due. A refusal in test() or hear() drops the batch, and each other refusal keeps it."""
        s.held(bid in s.batches)
        B = s.batches[bid]
        if B["todo"][:1] == [name]:
            B["todo"] = B["todo"][1:]
        elif rule == "held" or s.keeps(rule):
            raise Refused(rule)
        elif name in B["todo"]:
            B["todo"].remove(name)
        return B

    def test(s, B, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.batches.pop(B["bid"], None)
            raise

    def key(s, B, l, use="streams"): return H("run", s.store["pair"][l], B["rid"]) if "cd" not in B else H(s.store["pair"][l], B["cd"] if s.builds("late %s read the digest" % use) else 0)
    def draw(s, B, *purpose): return gen(B.get("early", B["seed"]), B["rid"], purpose)

    def pad(s, key, among, m, shape, *label):
        return sum((1 if l > s.j else -1) * gen(key(l), m, label).integers(0, m, shape) for l in set(among) - {s.j}) % m if set(among) - {s.j} else np.zeros(shape, np.int64)

    def tag(s, l, B, label, i, j, entry): return H(s.store["pair"][l], label, i, j, B["th"], entry)

    def say(s, B, label, entry=None):
        B["own", label], d = entry, H(entry)
        return dict(entry=entry, tags={l: s.tag(l, B, label, s.j, l, d) for l in B["crew"] if l != s.j})

    def hear(s, B, label, senders, entries, tags, rule=None):
        """Form, Own and, at a holder, Auth. Four kinds of lists have names for the last two."""
        form, own = set(entries) == set(senders), s.j not in senders or s.j in entries and same(entries[s.j], B["own", label])
        auth = lambda: s.j not in B["holders"] or all(tags.get(l) == s.tag(l, B, label, l, s.j, H(x)) for l, x in entries.items() if l != s.j)
        where = dict(fit="the test of fit", link="the link", gamma="P4", agree="P4", refusals="refusals").get(label)
        s.test(B, **({rule: form} if rule else {}), **({"own in " + where: own, "auth in " + where: auth} if where else {}))
        if not s.corrupt and not ((rule or form) and (where or own and auth())):
            s.batches.pop(B["bid"], None)
            raise Refused("held")
        B["under"], B["th"] = B["th"], H(B["th"], label, entries)

    @step("bid", "name", "form", "who", "S", "count", "K", "told?")
    def task(s, bid, name, form, who, S, count, K, told={}):
        """Two tests of the step that sets the form are made here, on the setting."""
        s.held(s.setting and name == s.store["name"] and bid not in s.batches and s.j in who and who == tuple(range(1, len(who) + 1)) and rising(S) and set(S) <= set(who) and s.setting.get("s") in (None, 3, 4))
        T, N, f, kind = s.store["T"], s.store["N"], s.store["f"], form["kind"]
        s.need(form_of_the_task=form == s.setting, sizes=f == T - 1 if kind == "helped" else 2 * f < T and (kind == "plain" or f <= 2 * T - N - 1))
        s.need(early_with_helpers=s.setting["early"] or s.setting["kind"] != "helped", T_signers=kind != "helped" or len(S) == T, T_or_more_prepare=kind == "helped" or len(who) >= T, one_set=kind == "helped" or S == who,
               count_of_holders=kind != "helped" or len(S) <= count == 2 * f + 1 <= len(who), all_N=kind != "any" or len(who) == N)
        B = layout(kind, who, S, f, K, count, told, s.builds)
        s.held(len(B["holders"]) > f and (kind != "helped" or set(S) <= set(B["holders"]) and len(who) != 2 * f + 2))
        s.need(size_of_the_fields=min(PS) >= len(who) + B["kp"])
        B["coin"] = s.net.scaled(s, form, B["emax"], told) if form.get("s") else None
        nonce = s.fresh()
        s.need(new_nonce=nonce not in s.store["nonces"])
        s.store["nonces"].add(nonce)
        hand = ["hand"] if kind == "helped" else []
        todo = LINK + ["commit"] + hand + OPEN if form["early"] else ["commit"] + OPEN + LINK + hand
        if s.j not in B["holders"]:
            todo = [x for x in todo if x not in OPEN and x[:4] != "coin"]
        B.update(bid=bid, task=(name, form, who, S, count, K, told if s.builds("copies in the hash of the task") else 0), nonce=nonce, seed=s.fresh(), crew=B["holders"], private=form.get("private"), todo=["begin"] + todo + (["keys", "rows", "ready"] if s.j in B["holders"] else []))
        if form["early"]:
            B["early"] = s.fresh()
        s.batches[bid] = B
        return dict(nonce=nonce, bind=H(B.get("early")))

    @step("bid", "nonces", "shift?")
    def begin(s, bid, nonces, shift=None):
        """The batch of majority Moulin. shift is an error in the sums for the bits b_d, which only the check finds."""
        B = s.turn(bid, "begin")
        s.held(nonces.get(s.j) == B["nonce"] and set(nonces) == set(B["who"]))
        B["rid"] = B["th"] = B["base"] = H("rid", B["task"], nonces)
        B["engine"] = e = s.net.engine(B)
        s.test(B, bits_in_the_check=shift is None)
        B.update(copy.deepcopy(e.part.get(s.j, {})), void=e.void)
        if shift is not None and "bits" in B:
            B["bits"] = (B["bits"] + shift) % P
        if "early" in B and not s.builds("seed of its own"):
            B["early"] = s.key(B, after(s.j, B["who"], 1)[0])
        return dict(done=True)

    def stream(s, B, l, p, n, *label): return gen(s.key(B, l), p, label).integers(0, p, n)

    def veil(s, x, g, m, sign, rule):
        """Adds or takes off a stream in the field of the values. Without the rule it is an exclusive or on their bits."""
        return (x + sign * g.integers(0, m, len(x) if s.builds(rule.replace("added", "places")) else 1)) % m if s.builds(rule) else x ^ g.integers(0, 2 ** (m - 1).bit_length(), len(x))

    @step("bid")
    def deal(s, bid):
        """P1, H1 and the masks of H2."""
        B = s.turn(bid, "deal")
        out, B["kept"], f = {l: {} for l in B["who"] if l != s.j}, {}, B["f"]
        for i, p in enumerate(PS):
            for name, count, degree in B["deals"](i) if s.j in B["dealers"] else ():
                n, fixed = -(-count // (len(B["dealers"]) - f)), after(s.j, B["who"], degree + 1)
                rest = [l for l in B["who"] if l not in fixed]
                for l, x in zip(rest, at(rest, {l: s.stream(B, l, p, n, "point", name, s.j, l) for l in fixed}, p)):
                    (B["kept"] if l == s.j else out[l])[name, i] = x if l == s.j else (x + s.stream(B, l, p, n, "deal", name, s.j, l) + s.evil.get("bend", {}).get((name, l), 0)) % p
            if B["kind"] == "helped" and s.j in B["S"]:
                g = s.draw(B, "lanes", p)
                c, r = g.integers(0, p, LN + NF[i]), deal(g, g.integers(0, p, LN + NF[i]), f - 1, B["who"], p)
                if not s.builds("blinds from the early seed"):
                    h = gen(B["seed"], B["rid"], "blinds", p)
                    c[LN:], more = h.integers(0, p, NF[i]), deal(h, h.integers(0, p, NF[i]), f - 1, B["who"], p)
                    r = {l: np.r_[r[l][:LN], more[l]] for l in r}
                B.setdefault("D", np.zeros((7, LN), np.int64))[i] = c[:LN]
                x = {l: (c + math.prod(l - z for z in B["slots"]) * r[l]) % p for l in B["who"]}
                x = s.evil["lanes"](B, i, x) if "lanes" in s.evil else x
                for l in x:
                    (B["kept"] if l == s.j else out[l])["lane", i] = x[l] if l == s.j else s.veil(x[l], gen(s.key(B, l), p, "lane", s.j, l), p, 1, "added in H1")
        for l in out if "D" in B else ():
            out[l]["tag"] = s.tag(l, dict(th=B["base"]), "lane", s.j, l, [out[l]["lane", i] for i in range(7)])
        return dict(points=out)

    @step("bid", "points")
    def take(s, bid, points):
        B = s.turn(bid, "take")
        wd, B["rho"], B["blind"], B["ups"], B["lane"] = len(B["dealers"]) - B["f"], [], [], [], []
        s.test(B, tag_of_H1=B["kind"] != "helped" or all(points[g]["tag"] == s.tag(g, dict(th=B["base"]), "lane", g, s.j, [points[g]["lane", i] for i in range(7)]) for g in B["S"] if g != s.j))
        for i, p in enumerate(PS):
            got = []
            for name, count, degree in B["deals"](i):
                n = -(-count // wd)
                one = lambda d: B["kept"][name, i] if d == s.j else s.stream(B, d, p, n, "point", name, d, s.j) if s.j in after(d, B["who"], degree + 1) else points[d][name, i] - s.stream(B, d, p, n, "deal", name, d, s.j)
                x = {d: one(d) for d in B["dealers"]}
                got.append(np.stack([sum(pow(d, h, p) * y for d, y in x.items()) % p for h in range(wd)], 1).ravel()[:count])
            B["rho"].append(got[0][:-NF[i]]), B["blind"].append(got[0][-NF[i]:]), B["ups"].append(got[1].reshape(-1, R))
            B["lane"].append({g: B["kept"]["lane", i] if g == s.j else s.veil(points[g]["lane", i], gen(s.key(B, g), p, "lane", g, s.j), p, -1, "added in H1") for g in B["S"]} if B["kind"] == "helped" else {})
            s.held(all(x.max() < p for x in B["lane"][i].values()))
        if not s.builds("masks for each link"):
            B["ups"], B["ymask"] = [x[[0] * len(x)] for x in B["ups"]], B["ymask"][[0] * len(B["sizes"])] if "ymask" in B else None
        return s.say(B, "held", H(points) if B["private"] else None)

    @step("bid", "which", "entries", "tags")
    def coin(s, bid, which, entries, tags):
        B = s.turn(bid, "coin %d" % which, "echo before the coin")
        if entries or s.keeps("echo before the coin"):
            s.hear(B, ("held", "summed")[which], B["who"], entries, tags, "echo before the coin")
        else:
            B["th"] = H(B["th"], ("held", "summed")[which], dict.fromkeys(B["who"]))
        return s.say(B, "coin", B["coins"][which])

    def coined(s, B, entries, tags):
        if s.j not in B["holders"]:
            B["th"] = H(B["th"], *B.pop("silent"))
        s.hear(B, "coin", B["holders"], entries, tags)
        s.test(B, fit_of_a_coin=fits(entries, B["f"], P))
        return H("coin", at([0], entries, P), B["under"])

    @step("bid", "entries", "tags", "parts?")
    def fit(s, bid, entries, tags, parts=None):
        """The lists of the test of fit, and beside them P2, P3 and H2. parts holds the hashes of the private parts, in the form whose digest takes them."""
        B = s.turn(bid, "fit")
        s.held(not B["private"] or parts and parts.get(s.j) == B["own", "held"])
        B["silent"] = "held", parts if B["private"] else dict.fromkeys(B["who"])
        coin, entry, out, f, n = s.coined(B, entries, tags), {}, {}, B["f"], B["n"]
        for i, p in enumerate(PS):
            entry["mask", i] = (B["blind"][i] + gen(coin, p).integers(0, p, (NF[i], len(B["rho"][i]))) @ B["rho"][i]) % p
            if B["kind"] != "helped" or not s.builds("mask of the link outside the test of fit"):
                entry["mask", i] = (entry["mask", i] + gen(coin, p, "ups").integers(0, p, (NF[i], B["ups"][i].size)) @ B["ups"][i].ravel()) % p
            if B["kp"] > 1:
                x = B["lane"][i]
                entry["lane", i] = (sum(y[LN:] for y in x.values()) + (gen(coin, p, "lanes").integers(0, p, (NF[i], LN * len(x))) if s.builds("coefficients for each signer") else np.tile(gen(coin, p, "lanes").integers(0, p, (NF[i], LN)), len(x))) @ np.concatenate([y[:LN] for y in x.values()])) % p
        key, m, y = lambda l: s.key(B, l, "pads"), 0, 0
        if s.j in B["rounders"]:
            L = int(basis((0,), B["rounders"], P)[0][B["rounders"].index(s.j)])
            a = obj((mulp(B["mask"], L) + s.pad(key, B["rounders"], P, n, "switch")) % P)
            g = s.draw(B, "switch") if s.builds("draws in the replay") else gen(s.fresh())
            U = obj(g.integers(0, P, n))
            U[B["idx"][:, 0]] += obj(g.integers(0, M, B["K"]))
            m = (a * M + U) // P
            B["e"], B["m"], B["a"] = (m * P - a * M).astype(np.int64), m, a
            y = B["y"] = np.stack([s.draw(B, "offsets", l).integers(-x["W"], x["W"] + 1, R) for l, x in enumerate(B["links"])]) * s.evil.get("y", 1)
            out["P"] = (y - mulp(B["ymask"], L) + s.pad(key, B["rounders"], P, y.shape, "offsets")) % P
            m = m + s.evil.get("error", 0)
        for i, p in enumerate(PS) if s.j in B["adders"] else ():
            w = basis(B["slots"], B["adders"], p)[:, B["adders"].index(s.j)]
            pad = s.pad(key, B["adders"], p, n, "masks") if s.builds("place for each slot") else spread(B, s.pad(key, B["adders"], p, len(B["rho"][i]), "masks"), np.ones(B["kp"], np.int64), p)
            out["m", i] = (np.array(obj(m) % p, np.int64) - spread(B, B["rho"][i], w, p) + pad) % p
            out["y", i] = (y - w.sum() * B["ups"][i] + s.pad(key, B["adders"], p, B["ups"][i].shape, "offsets")) % p
        return s.say(B, "fit", entry) | dict(x=out)

    @step("bid", "entries", "tags", "sums")
    def summed(s, bid, entries, tags, sums):
        B = s.turn(bid, "summed")
        s.hear(B, "fit", B["who"], entries, tags)
        lists = lambda name, i: {l: x[name, i] for l, x in entries.items()}
        level = lambda x: (x == x[0]).all()
        s.test(B, fit_of_masks=lambda: all(fits(lists("mask", i), B["f"] + B["kp"] - 1, p) for i, p in enumerate(PS)),
               test_of_lanes=lambda: B["kp"] == 1 or all(fits(lists("lane", i), B["f"] + B["kp"] - 1, p) and level(at(B["slots"], lists("lane", i), p)) for i, p in enumerate(PS)))
        s.held(values(sums["P"], (len(B["sizes"]), R)) and all(values(sums["m", i], (B["n"],)) for i in range(7)))
        B["sums"], B["th"] = sums, H(B["th"], sums)
        B["base"] = B["th"]
        return s.say(B, "summed")

    @step("bid", "entries", "tags")
    def refuse(s, bid, entries, tags):
        B = s.turn(bid, "refuse")
        B["silent"] = "summed", dict.fromkeys(B["who"])
        coin, cut = s.coined(B, entries, tags), np.cumsum((0,) + B["sizes"])
        B["chi"] = [chi(H(coin, l), x["n"], x["cap"]) for l, x in enumerate(B["links"])]
        if s.j not in B["rounders"]:
            return dict(entry=None, tags={})
        t = [c @ B["e"][a:b] for c, a, b in zip(B["chi"], cut, cut[1:])]
        no = np.stack([(np.abs(z) > x["V"]) | (np.abs(z + y) > x["W"] - x["V"]) for z, y, x in zip(t, B["y"], B["links"])]).astype(np.int64)
        return s.say(B, "refusals", s.evil["refuse"](B, no) if "refuse" in s.evil else no)

    def term(s, B, i, l, j):
        """The weights of party j on the polynomials of link l: the polynomial with P chi in its slots, at j."""
        p, kp, c = PS[i], B["kp"], B["chi"][l][B["open"][l]]
        c = np.pad(c, ((0, 0), (0, B["polys"][l] * kp - c.shape[1]))).reshape(len(c), -1, kp)
        return c @ basis((j,), B["slots"], p)[0] * (P % p if s.builds("factor P") else 1) % p

    @step("bid", "entries", "tags")
    def link(s, bid, entries, tags):
        B = s.turn(bid, "link")
        s.hear(B, "refusals", B["rounders"], entries, tags)
        no = sum(entries.values()) > 0
        no = no if s.builds("refusals for each link") else np.tile(no.any(0), (len(no), 1))
        s.held(all(x.min() >= 0 and x.sum(1).max() <= B["cap"] for x in entries.values()))
        s.test(B, cap_over_all=no.sum(1).max() <= B["cap"])
        B["open"] = [np.flatnonzero(~x if s.builds("kept repetitions only") else x | True) for x in no]
        entry, cut, pc = {}, np.cumsum((0,) + B["sizes"]), np.cumsum([0] + B["polys"])
        for l, t in enumerate(B["open"]):
            if s.j in B["holders"]:
                entry["P", l] = (B["chi"][l][t] @ mulp(B["mask"][cut[l]:cut[l + 1]], -M % P) + B["ymask"][l][t]) % P
            for i, p in enumerate(PS):
                entry[i, l] = (B["ups"][i][l][t] + s.term(B, i, l, s.j) @ B["rho"][i][pc[l]:pc[l + 1]]) % p
        return s.say(B, "link", s.evil["link"](B, entry) if "link" in s.evil else entry)

    def lifts(s, B, entries):
        out, cut = [], np.cumsum((0,) + B["sizes"])
        for l, t in enumerate(B["open"]):
            zp = at([0], {j: x["P", l] for j, x in entries.items() if ("P", l) in x}, P)[0] + B["sums"]["P"][l][t]
            zm = [at(B["slots"], {j: x[i, l] for j, x in entries.items()}, p).sum(0) + B["sums"]["y", i][l][t] + P % p * (B["chi"][l][t] @ B["sums"]["m", i][cut[l]:cut[l + 1]]) for i, p in enumerate(PS)]
            out.append(lift(zp % P, crt(zm)))
        return out

    @step("bid", "entries", "tags")
    def linked(s, bid, entries, tags):
        B = s.turn(bid, "linked")
        s.hear(B, "link", B["who"], entries, tags)
        links, f = range(len(B["sizes"])), B["f"]
        s.test(B, fit_of_the_link=lambda: all(fits({j: x["P", l] for j, x in entries.items() if j in B["holders"]}, f, P) and all(fits({j: x[i, l] for j, x in entries.items()}, f + 2 * B["kp"] - 2, p) for i, p in enumerate(PS)) for l in links),
               bound_of_the_link=lambda: all(np.abs(z).max(initial=0) <= b for z, b in zip(s.lifts(B, entries), B["bound"])))
        return dict(done=True)

    @step("bid")
    def commit(s, bid):
        B = s.turn(bid, "commit")
        out, B["cd"] = s.say(B, "committed"), B["th"]
        if not B.pop("early", None) and s.j not in B["holders"]:
            B["th"] = B["base"] = H(B["cd"], "late")
        return out

    @step("bid")
    def end(s, bid):
        s.held(bid in s.batches and "cd" not in s.batches[bid])
        B = s.batches.pop(bid)
        return dict(early=B["early"], keys={l: s.key(B, l) for l in B["who"] if l != s.j})
