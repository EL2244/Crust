"""Parts of certificates_cheaper_inputs.py: dealings, claims and helpers."""
from _cert_cheap_world import *

NODES = tuple(range(2000, 2020))
CHUNKS, KEPT = (1, 2, 3, 4), (1, 2, 3, 5, 6, 7)      # nodes of the fold, with one entry in a chunk; nodes of its kept values


def forms(net, rule):
    """A rule on how all parties form a value."""
    net.met.add(rule)
    return rule not in net.drop


def claims(net, p):
    """Each claim with its list of slots and its products: (key, degree of the key, degree of the other side)."""
    q = lambda st: (("Kq", st), p.d, p.d) if forms(net, "constant key on row 2") else ("Kp", p.f, p.d)
    out = {}
    for x in p.parts:
        st, sl = p.set[x[0]], p.slots[x]
        out.update({(i, st, sl): (sl, [(("K", st), p.d, p.d)]) for i in p.S})
        out[LEAD, st, sl], out["hand", st, sl] = (sl, [("K0", p.f, p.Dw), ("Kp", p.f, p.Dw), q(st)]), (sl, [])
    out.update({(i, "U"): (p.first, [("K2", p.d, p.d)]) for i in p.S})
    out[LEAD, "U"], out[LEAD, "U2"] = (p.first, [q(p.first)]), (p.all, [("K0", p.f, p.Dw)])
    return out


def deal_signer(net, p, key, own_masks=True):
    """Points at all helpers, with the degree of each."""
    d, G_, nb = {}, p.B // p.k, NI // p.k
    put = lambda name, deg, shape, label=None: d.update({name: (deg, share(key, label or name, p.H, deg, shape))})
    for a in ROWS:
        put(("R", a), p.Dw, (p.polys, ROWS[a]))
        for v in p.V:
            put(("t", v, a), *((p.d, (G_, 6)) if a == 2 and v != LEAD else (p.Dw, (p.polys, 6))))
    put("rho", p.d, (L, nb))
    d["rho2"] = p.Dw, share(key, "rho2", p.H, p.Dw, slots=p.all, v=np.stack([unpacked(move(p.H, at(p.first), d["rho"][1]))] * p.w))
    [put(("tU", v), p.d, (nb, 6)) for v in p.V]
    put("tU2", p.Dw, (NI, 6))
    for c, (_, prods) in claims(net, p).items():
        place = c if own_masks or c[0] not in p.S else c[1:]
        for u, (_, dk, dy) in enumerate(prods):
            put(("K*", c, u), dk, (1, 6), ("K*", place, u))
            put(("Y*", c, u), dy, (1, 6), ("Y*", place, u))
        [put((x, c), p.Dw, (6,), (x, place)) for x in ("W1", "W2")]
    return d


def deal_checker(p, kappa, v, skew=lambda d: d):
    d, T, nb = {}, len(p.S), NI // p.k
    put = lambda name, deg, shape: d.update({name: (deg, share(kappa, name, p.H, deg, shape))})
    const = lambda name, x: d.update({(name, st): (p.d, share(kappa, (name, st), p.H, p.d, slots=st, v=np.stack([x] * p.k))) for st in p.sets})
    if v == LEAD:
        put("K0", p.f, (NI, 6)), put("Kp", p.f, (T, 6)), const("Kq", vals(kappa, (T, 6), "Kq")), const("mu3", vals(kappa, (R,), "mu3"))
        for j in p.S:
            [put(("B", j, a), p.Dw, (p.polys, 6)) for a in ROWS]
            put(("BU", j), p.d, (nb, 6)), put(("BU2", j), p.Dw, (NI, 6))
    else:
        K, mu = vals(kappa, (NI, 6), "K"), vals(kappa, (p.k, R), "mu")
        const("K", K), const("mu", mu)
        d["K2"] = p.d, share(kappa, "K2", p.H, p.d, slots=p.first, v=np.swapaxes(packed(K.T, p.k), 1, 2))
        d["mu2"] = p.d, share(kappa, "mu2", p.H, p.d, slots=p.first, v=mu)
        [put(("B", a), *((p.d, (p.B // p.k, 6)) if a == 2 else (p.Dw, (p.polys, 6)))) for a in ROWS]
        put("BU", p.d, (nb, 6))
    d = skew(d)
    leaves = [H(flow(32, kappa, "salt", h), {x: y[1][u] for x, y in d.items()}) for u, h in enumerate(p.H)]
    return d, leaves


def rho_els(r): return np.concatenate([r.T, np.zeros((r.shape[1], 1), np.int64)], -1)
def weights(coin, shape, *label): return vals(coin, shape, label)


def drawn(g, c, n): return [vals(H(g), (6,), "weight", c, i) for i in range(n)]
def folded(v, rho): return edot(wide(v), elag(CHUNKS, rho))[..., None, :]


def listing(net, p, bid, j, seed, kappa, deal, skew=lambda d: d):
    """What a signer lists after the name. A replay forms it again from the seeds."""
    out = dict(told=[H(bid, j, h, {x: y[1][u] for x, y in deal.items()}) for u, h in enumerate(p.H)], root=H(deal_checker(p, kappa, j, skew)[1]))
    for r in ("rho", "rho2"):
        out[r] = [H(bid, r, deal[r][1][u], flow(32, seed, "salt", r, h)) for u, h in enumerate(p.H)]
    if "ots" in p.form:
        t = Tree(flow(32, seed if forms(net, "tree from the seed") else kappa, bid, "tree"), p.height)
        out["tree"] = (t.name, t.root)
    return out


class Helper(Party):
    def __init__(s, net, rec):
        Party.__init__(s, net, rec["me"], rec["me"] in net.bad)
        s.rec, s.me, s.file, s.stage, s.lie, s.approved = rec, rec["me"], rec["file"], "new", {}, set()

    def turn(s, now, then):
        base(s.stage == now)
        s.stage = then

    def cheat(s, name, x): return s.lie[name](x) if name in s.lie else x
    def sign(s, *m): return s.net.sign(s.rec["sk"], s.id, *m)
    def valid(s, j, sig, *m): return s.net.valid(s.file["vk"][j], sig, s.id, *m)
    def echo(s, name): return s.sign("echo", name, s.dig)
    def echoed(s, name, sigs): return all(h in sigs and s.valid(h, sigs[h], "echo", name, s.dig) for h in s.p.H)

    def shape(s, task):
        s.need(form_at_a_party=task.get("form", s.file["form"]) == s.file["form"])
        p = Shape(s.file, task, None if s.keeps("form at a party") else task.get("form"))
        base(p.ok() and task["file"] == H(s.file) and set(p.H) <= set(s.file["vk"]))
        if "wide" in p.form:
            s.need(count_of_helpers=p.n == s.file["NH"])
        return p

    @step("task")
    def start(s, task):
        s.turn("new", "started")
        s.p, s.task, s.nonce, s.seed, s.kappa = s.shape(task), task, s.fresh(), s.fresh(), s.fresh()
        s.first = dict(nonce=s.nonce, seed=H(s.me, s.nonce, s.seed), kappa=H(s.me, s.nonce, s.kappa))
        return s.first

    @step("firsts")
    def deal(s, firsts):
        s.turn("started", "dealt")
        base(firsts[s.me] == s.first)
        p, s.firsts = s.p, firsts
        s.id = s.dig = H(s.task, firsts)
        if s.me not in p.S:
            return {}
        s.dealkey = flow(32, s.seed, s.id, "deal")
        s.sd = s.cheat("deal", deal_signer(s.net, p, s.dealkey, s.corrupt or s.keeps("own masks")))
        s.cd, leaves = deal_checker(p, s.kappa, s.me, s.lie.get("skew", lambda d: d))
        s.listed = listing(s.net, p, s.id, s.me, s.seed, s.kappa, s.sd, s.lie.get("skew", lambda d: d))
        s.tree = "ots" in p.form and Tree(flow(32, s.seed if forms(s.net, "tree from the seed") else s.kappa, s.id, "tree"), p.height)
        to = {h: dict(s={x: y[1][u] for x, y in s.sd.items()}, c={x: y[1][u] for x, y in s.cd.items()}, leaves=leaves, salt=flow(32, s.kappa, "salt", h),
                      rs={r: flow(32, s.seed, "salt", r, h) for r in ("rho", "rho2")}) for u, h in enumerate(p.H)}
        return dict(list=s.listed, sig=s.sign("list", s.me, s.listed), to=to)

    @step("lists", "deals")
    def take(s, lists, deals):
        """Private messages travel on ideal links. The reply is this helper's list for the test of degree."""
        s.turn("dealt", "taken")
        p, u = s.p, s.p.H.index(s.me)
        base(set(lists) == set(deals) == set(p.V))
        if s.me in p.S:
            base({x: y for x, y in lists[s.me].items() if x != "tree"} == {x: y for x, y in s.listed.items() if x != "tree"})
            s.need(own_tree=lists[s.me].get("tree") == s.listed.get("tree"))
        for v, m in deals.items():
            base(H(m["leaves"]) == lists[v]["root"] and m["leaves"][u] == H(m["salt"], m["c"]))
            base(v == LEAD or lists[v]["told"][u] == H(s.id, v, s.me, m["s"]) and all(lists[v][r][u] == H(s.id, r, m["s"][r], m["rs"][r]) for r in m["rs"]))
        s.u, s.lists, s.sp, s.cp, s.rs = u, lists, {j: deals[j]["s"] for j in p.S}, {v: deals[v]["c"] for v in p.V}, {j: deals[j]["rs"] for j in p.S}
        s.dig, coin = H(s.dig, lists), s.net.coin(s.id, "degree")
        kinds = [(v, x, y[0], s.cp[v][x]) for v in p.V for x, y in deal_checker(p, b"", v)[0].items()] + [(j, x, y[0], s.sp[j][x]) for x, y in deal_signer(s.net, p, b"").items() for j in p.S]
        s.sent = {kind: (sum(int((weights(coin, z.shape, v, x) * z % Q).sum()) for v, x, deg, z in kinds if deg == D and (kind == "f") == (x in ("K0", "Kp") or x[0] == "K*" and D == p.f and x[1][0] == LEAD and x[2] < 2))
                         + int(s.net.random(s.id, p.H, s.me, D, (), "blind", kind))) % Q for kind, D in dict(f=p.f, d=p.d, w=p.Dw).items()}
        return s.sent

    @step("lists")
    def layouts(s, lists):
        s.turn("taken", "laid")
        p = s.p
        col = lambda kind: np.array([lists[h][kind] for h in p.H])
        base(lists[s.me] == s.sent and fits(p.H, col("d"), p.d) and fits(p.H, col("w"), p.Dw))
        s.need(degree_of_keys=fits(p.H, col("f"), p.f))
        s.dig, coin, s.sent = H(s.dig, lists), s.net.coin(s.id, "layout"), {}
        chi, chi2 = weights(coin, (R, NI // p.k, 6), 1), weights(coin, (R, len(p.S), 6), 2)
        if not forms(s.net, "sixth value"):
            chi[..., 5] = 0
        tested = p.sets if forms(s.net, "each set") else [p.first]
        for i in p.S:
            c = s.cp[i]
            s.sent[i, "packed"] = ((chi * c["K2"] % Q).sum((1, 2)) + c["mu2"]) % Q
            s.sent.update({(i, st, r): ((chi * c["K", st][r::p.k] % Q).sum((1, 2)) + c["mu", st][r]) % Q for st in tested for r in range(p.k)})
        if forms(s.net, "key of row 2 in step 4"):
            s.sent.update({(LEAD, st): ((chi2 * s.cp[LEAD]["Kq", st] % Q).sum((1, 2)) + s.cp[LEAD]["mu3", st]) % Q for st in p.sets})
        return s.sent

    def covered(s, name, zero, v): return (v + s.net.cover(s.id, s.p.H, s.me, zero, v.shape, name)) % Q

    @step("lists")
    def shows(s, lists):
        s.turn("laid", "showing")
        p, n = s.p, s.net
        col = {x: np.stack([lists[h][x] for h in p.H]) for x in s.sent}
        base(H(lists[s.me]) == H(s.sent) and all(fits(p.H, y, p.d) for y in col.values()))
        for x, y in col.items():
            if x[1] != "packed":
                want = move(p.H, at(p.first), col[LEAD, p.first])[0] if x[0] == LEAD else move(p.H, at(p.first), col[x[0], "packed"])[x[2]]
                base((move(p.H, at(x[1]), y) == want).all())
        s.dig, s.cl, s.rel, out, c0, T = H(s.dig, lists), claims(n, p), [], {}, s.cp[LEAD], len(p.S)

        def show(name, claim, zero, Ys, W):
            """Ys holds, for each element that is shown, the other side of each product of the claim."""
            keys = [s.cp[claim[0]][k[0]] for k in s.cl[claim][1]]
            out[name] = s.covered(name, zero, np.stack([(sum(edot(K, Y) for K, Y in zip(keys, y)) + w) % Q for y, w in zip(Ys, W)]))
            s.rel += [(claim, name, e, Ys[e], W[e]) for e in range(len(W))]
        unit = lambda z, e: z * (np.arange(len(z)) == e)[:, None]
        for x in p.parts:
            (g, pi), st, sl = x, p.set[x[0]], p.slots[x]
            zero = sl if forms(n, "cover by part") else tuple(sorted(st))
            zero = zero if forms(n, "cover on other slots") else p.all
            for a in ROWS:
                X, tag = n.row(s.id, p, s.me, a, g), lambda j, v: s.sp[j]["t", v, a][g if a == 2 and v != LEAD else pi]
                show(("hand", x, a), ("hand", st, sl), zero, [[]] * ELS[a], els(a, (X - sum(s.sp[j]["R", a][pi] for j in p.S)) % Q))
                for i in p.S:
                    show((i, x, a), (i, st, sl), zero, [[wide(els(a, X))]], [(s.cp[i]["B", a][g if a == 2 else pi] - sum(tag(j, i) for j in p.S)) % Q])
                    ts = np.stack([tag(i, v) for v in p.S])
                    show((LEAD, i, x, a), (LEAD, st, sl), zero, [[wide(els(a, s.sp[i]["R", a][pi])), ts * (a != 2), ts * (a == 2)]], [(c0["B", i, a][pi] - tag(i, LEAD)) % Q])
        rho = rho_els(sum(p.lam[j] * s.sp[j]["rho"] for j in p.S) % Q)
        for i in p.S:
            show((i, "U"), (i, "U"), p.first, [[unit(rho, b)] for b in range(len(rho))], (s.cp[i]["BU"] - sum(s.sp[j]["tU", i] for j in p.S)) % Q)
            show((LEAD, i, "U"), (LEAD, "U"), p.first, [[np.stack([s.sp[i]["tU", v][b] for v in p.S])] for b in range(len(rho))], (c0["BU", i] - s.sp[i]["tU", LEAD]) % Q)
            r2 = rho_els(p.lam[i] * s.sp[i]["rho2"] % Q)
            show((LEAD, i, "U2"), (LEAD, "U2"), p.all, [[unit(r2, b)] for b in range(NI)], (c0["BU2", i] - s.sp[i]["tU2"]) % Q)
        s.names = {name: s.cl[c][0] for c, name, *_ in s.rel}
        return s.cheat("shows", out)

    @step("replies")
    def shown(s, replies):
        s.turn("showing", "shown")
        base(set(replies) == set(s.names) and all(len(replies[x]) == len(s.names[x]) for x in replies))
        s.g, s.dig = replies, H(s.dig, replies)
        return s.echo("shown")

    @step("name", "echo")
    def coin(s, name, echo):
        """Its part of a coin leaves. The coin itself is ideal."""
        base(name in ("gamma", "rho", "zeta") and s.stage in ("showing", "shown", "kept", "crossing", "crossed"))
        if name == "gamma":
            s.need(first_coin_after_the_replies=s.stage == "shown", echo_before_the_first_coin=s.echoed("shown", echo))
        elif name == "rho":
            base(s.stage == "kept" and s.echoed("kept", echo))
        else:
            s.need(second_coin_after_the_replies=s.stage == "crossed", echo_before_the_second_coin=s.echoed("crossed", echo))
        return vals(s.net.coin(s.id, name), (6,))

    @step("echo")
    def fold(s, echo):
        """Joins the shows into claims, and shows the kept values of one fold, which brings each product to one entry."""
        s.turn("shown", "folding")
        s.need(echo_before_the_first_coin=s.echoed("shown", echo))
        p, gam, out, s.join = s.p, vals(s.net.coin(s.id, "gamma"), (6,)), {}, {}
        for c, (sl, prods) in s.cl.items():
            if c[0] == "hand" and not forms(s.net, "hand-off in the check"):
                continue
            rel = [r for r in s.rel if r[0] == c]
            pw = drawn(gam, c, len(rel))
            j = s.join[c] = dict(K=[s.cp[c[0]][k[0]] for k in prods], Y=[sum(emul(r[3][u], w) for r, w in zip(rel, pw)) % Q for u in range(len(prods))], W=sum(emul(r[4], w) for r, w in zip(rel, pw)) % Q,
                                 g=sum(emul(s.g[r[1]][:, r[2]], w) for r, w in zip(rel, pw)) % Q)
            if prods:
                j["x"] = s.net.random(s.id, p.H, s.me, p.Dw, (len(KEPT), 6), "kept", c)
                out[c] = s.covered(("fold", c), sl, (sum(emul(move(CHUNKS, KEPT, wide(k)), move(CHUNKS, KEPT, wide(y))) for k, y in zip(j["K"], j["Y"])) - j["x"]) % Q)
        s.folds = set(out)
        return out

    @step("replies")
    def keep(s, replies):
        s.turn("folding", "kept")
        base(set(replies) == s.folds and all(replies[c].shape == (len(s.cl[c][0]), len(KEPT), 6) for c in replies))
        s.r, s.dig = replies, H(s.dig, replies)
        return s.echo("kept")

    @step("echo")
    def cross(s, echo):
        s.turn("kept", "crossing")
        base(s.echoed("kept", echo))
        p, rho, out = s.p, vals(s.net.coin(s.id, "rho"), (6,)), {}
        base(rho[1:].any())
        lw = elag(range(1, 8), rho)
        m = np.stack([lw[e - 1] - lw[3] * (e < 4) for e in KEPT]) % Q            # the value at node 4 is formed from the claim
        who, pads = p.S if forms(s.net, "masks of all signers") else p.S[-1:], forms(s.net, "masks on pads")
        for c, j in s.join.items():
            sl, prods = s.cl[c]
            if prods:
                j.update(K=[folded(k, rho) for k in j["K"]], Y=[folded(y, rho) for y in j["Y"]], W=(emul(j["W"], lw[3]) - edot(j["x"], m)) % Q, g=(emul(j["g"], lw[3]) + edot(s.r[c], m)) % Q)
            mask = lambda *x: sum(s.sp[i][x] for i in who) % Q
            j.update(Ks=[mask("K*", c, u) for u in range(len(prods))], Ys=[mask("Y*", c, u) for u in range(len(prods))], W1=mask("W1", c) * pads, W2=mask("W2", c) * pads)
            c1 = sum(edot(a, y) + edot(k, b) for k, y, a, b in zip(j["K"], j["Y"], j["Ks"], j["Ys"])) + j["W1"]
            out[c] = s.covered(("cross", c), sl, np.stack([c1, sum(edot(a, b) for a, b in zip(j["Ks"], j["Ys"])) + j["W2"]]) % Q)
        return out

    @step("replies")
    def crossed(s, replies):
        s.turn("crossing", "crossed")
        base(set(replies) == set(s.join) and all(replies[c].shape == (len(s.cl[c][0]), 2, 6) for c in replies))
        s.c, s.dig = replies, H(s.dig, replies)
        return s.echo("crossed")

    @step("echo")
    def masked(s, echo):
        s.turn("crossed", "listed")
        s.need(echo_before_the_second_coin=s.echoed("crossed", echo))
        z = s.z = vals(s.net.coin(s.id, "zeta"), (6,))
        s.sent = {c: dict(K=[(k + emul(a, z)) % Q for k, a in zip(j["K"], j["Ks"])], Y=[(y + emul(b, z)) % Q for y, b in zip(j["Y"], j["Ys"])], W=(j["W"] + emul(j["W1"] + emul(j["W2"], z), z)) % Q) for c, j in s.join.items()}
        return s.sent

    @step("lists")
    def lock(s, lists):
        s.turn("listed", "checked")
        p = s.p
        base(set(lists) == set(p.H))
        s.need(own_list=H(lists[s.me]) == H(s.sent))
        for c, j in s.join.items():
            sl, prods = s.cl[c]
            col = lambda x, u: np.stack([lists[h][c][x][u] for h in p.H])
            W, slot = np.stack([lists[h][c]["W"] for h in p.H]), lambda y: move(p.H, at(sl), y)
            s.need(fit_of_the_masked_key=all(fits(p.H, col("K", u), k[1]) for u, k in enumerate(prods)), fit_of_the_masked_mask=all(fits(p.H, col("Y", u), k[2]) for u, k in enumerate(prods)),
                   fit_of_the_masked_pad=fits(p.H, W, p.Dw))
            left = (sum(edot(slot(col("K", u)), slot(col("Y", u))) for u in range(len(prods))) + slot(W)) % Q
            s.need(equation=(left == (j["g"] + emul(s.c[c][:, 0] + emul(s.c[c][:, 1], s.z), s.z)) % Q).all())
        s.view = dict(task=s.task, firsts=s.firsts, lists=s.lists, g=s.g, dig=H(s.dig, lists))
        s.dg, s.stage = H(s.view), "locked"
        return s.sign("lock", s.dg)

    @step()
    def ask(s):
        base(s.stage not in ("new", "started", "dropped"))
        s.need(no_ask_after_the_lock=not hasattr(s, "dg"))
        s.stage = "dropped"
        return dict(seed=s.seed, kappa=s.kappa)
