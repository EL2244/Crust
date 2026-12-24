"""Parts of certificates_cheaper_inputs.py: plays by corrupt parties. A play reads what was sent and the state of corrupt parties."""
from _cert_cheap_lead import *

FORM, U6 = ("ext", "wide", "ots"), np.eye(6, dtype=np.int64)


def play(f):
    def run(n, **kw):
        try:
            return f(n, **kw)
        except Halt:
            return False
    return run


def lead(n, B=6, N=5, k=2, NH=5, S=(1, 5), bad=(5, LEAD), f=1, **kw): return Lead(n.setup(N, f, k, FORM, NH, bad), B, S=S, **kw)


def unknown(eqs):
    """Solves equations sum_n coef[n] * x[n] = rhs over the field of six values, for x with five values at each index."""
    x = solve([[emul(co[i], U6[l])[r] for l in range(L) for i in range(NI)] for co, _ in eqs for r in range(6)], [y for _, rhs in eqs for y in rhs])
    return None if x is None else x.reshape(L, NI)


def same(n, x): return x is not None and bool((x % Q == n.s).all())
def over(v, c): return v.reshape(L, NI) % Q * np.array([pow(int(x), -1, Q) for x in c % Q]) % Q
def row2(l, att, M=b"m", **kw): return l.attempt(att, M, upto=2, **kw) and (l.sums[att, 2][5][2], l.msgs[att, 2][1]["body"])
def frames(l, att=0, **more): return l.attempt(att, b"m", upto=1) and Judge(l.net).message(**l.evidence(1, (b"m", 0), att, 1, 1, **more)) == 1
def slot(l, y, s): return move(l.p.H, at((s,)), y)[0]


@play
def fewer_helpers(n):
    l = lead(n, 4, 6, NH=6, S=(1, 2), bad=(2, LEAD), H_=(1, 2, 3, 4, 5)).prepare()
    try:
        l.loads()
    except Halt as e:
        c, w = e.args[1], lag(at(range(4)) + (2,), (e.args[1]["h"],))[0]
        return n.is_key({1: (c["F"] - w[4] * n.rec[2]["col2"][1]) % Q * pow(int(w[:4].sum()), -1, Q) % Q, 2: n.rec[2]["S"]})


@play
def more_helpers(n):
    l = lead(n, 4, 6, H_=range(1, 7)).prepare().loads()
    return Judge(n).slots(j=1, r=l.rows_[1], view=l.view, dk=l.dks[1], dsig=l.ds[1]["sig"]) == 1


def error(l, lists, c):
    j, (sl, prods), col = l.nodes[5].join[c], l.nodes[5].cl[c], lambda x, u: move(l.p.H, at(l.nodes[5].cl[c][0]), np.stack([lists[h][c][x][u] for h in l.p.H]))
    left = sum(edot(col("K", u), col("Y", u)) for u in range(len(prods))) + move(l.p.H, at(sl), np.stack([lists[h][c]["W"] for h in l.p.H]))
    return (j["g"] + emul(l.c[c][:, 0] + emul(l.c[c][:, 1], l.zeta), l.zeta) - left) % Q, col


def mend(l, side, who=(5,)):
    """Corrupt helpers move their own points of one list so that the equations hold. Each helper can mend one slot of a claim."""
    def run(lists):
        for c, (sl, prods) in l.nodes[5].cl.items():
            err, col = error(l, lists, c)
            if err.any():
                hs = who[:len(sl)]
                w = lag(l.p.H, at(sl))[:, [l.p.H.index(h) for h in hs]]
                t = err if side == "W" else np.stack([emul(e, einv(o[0])) for e, o in zip(err, col("Y" if side == "K" else "K", 0))])
                for h, e in zip(hs, np.stack([solve(w, t[:, r]) for r in range(6)], -1)):
                    if side == "W":
                        lists[h][c]["W"] = (lists[h][c]["W"] + e) % Q
                    else:
                        lists[h][c][side][0] = (lists[h][c][side][0] + e) % Q
        return lists
    return run


def key_off_degree(N, f):
    """K_0 is dealt so that a tag in slot 0 reads the masks of slot 1. A helper that does not test the fit of the masked key reads its slots through all points.
    The claim on the second key mask stands on all N - 2f slots, so the f corrupt helpers mend it only if N <= 3f."""
    @play
    def run(n):
        xs, who, w = tuple(range(1, N + 1)), tuple(range(5, 5 + f)), N - 2 * f
        kap, wt = vals(b"k", (NI, 6)), lag(xs, at((0, 1)))
        pts = np.stack([kap * (int(wt[1, u]) * pow(int(wt[0, u]), -1, Q) % Q) % Q for u in range(N)])
        l = lead(n, 4 * w, N, 1, N, (1,) + who, who + (LEAD,), f, lie=dict(skew=lambda d: d | dict(K0=(f, pts))))
        l.lie["last"] = mend(l, "K", who)
        l.prepare().loads()
        lam, eqs = l.p.lam[1], []
        for a in range(0, 4 * w, w):
            b, b2 = row2(l, a)[1], row2(l, a + 1)[1]
            v = residue(n, l.p, l.cd | dict(K0=(f, 0 * pts)), l.g, LEAD, 1, 2, a, b["c"], *b["rows"][2], 0 * l.dsum)
            eqs.append((kap * (8 * lam * ((b["c"] - b2["c"]) % Q) % Q)[:, None] % Q, (v - edot(kap, els(2, b2["rows"][2][0])) + edot(kap, rho_els(8 * lam % Q * b["c"] % Q * l.dks[1] % Q))) % Q))
        return n.is_key({1: unknown(eqs)} | {h: n.rec[h]["S"] for h in who})
    return run


def hand(l, x, s): return slot(l, np.stack([l.pub["points", "g"][h]["hand", x, 2] for h in l.p.H]), s)[:, :L].T


@play
def bare_slots(n):
    l = lead(n, 4).prepare().loads()
    got, w = [row2(l, a) for a in range(3)], lag(at((0, 1)) + (5,), at((2,)))[0]
    psi, c = [m["M"].reshape(L, NI) for m, _ in got], [b["c"] for _, b in got]
    v = psi[2] - w[0] * psi[0] % Q - w[1] * psi[1] % Q - w[2] * n.row(l.id, l.p, 5, 2, 0).reshape(L, NI) % Q + hand(l, (0, 0), 2) - hand(l, (1, 0), 2)
    return same(n, over(v, 8 * (c[2] - w[0] * c[0] % Q - w[1] * c[1] % Q)))


@play
def whole_set(n):
    l = lead(n, 4).prepare().loads()
    (m0, b0), (m3, b3) = row2(l, 0), row2(l, 3)
    return same(n, over((m3["M"] - m0["M"]).reshape(L, NI) - hand(l, (1, 0), 0) + hand(l, (0, 0), 0), 8 * (b3["c"] - b0["c"])))


def listed(l, c, x): return np.stack([l.last[h][c][x][0] for h in l.p.H])


def bare(l, c, x): return (listed(l, c, x) - emul(l.nodes[5].sd[x + "*", c, 0][1], l.zeta)) % Q
def weights_of(l, i): return np.stack(drawn(l.gamma, (i, "U"), NI // l.p.k))
def two_batches(n): return [l.prepare().loads() for l in (lead(n, 2), Lead(n, 2, S=(1, 5)))]


def on_key_mask(l, Y, pw):
    """Y holds, for each slot, the entry to which the fold brings the key mask under the weights pw. Each slot gives six sums on the key."""
    m, eqs = elag(CHUNKS, l.fold_coin)[:NI // l.p.k], []
    for s in l.p.first:
        co = np.zeros((NI, 6), np.int64)
        co[s::l.p.k] = emul(m, pw % Q)
        eqs.append((co, (Y[s] + edot(co, rho_els(l.dsum))) % Q))
    return eqs


@play
def known_mask(n):
    """The masks come from signer 5 alone, so the last lists show the key mask in the claim of each signer."""
    l = lead(n, 2).prepare().loads()
    return same(n, unknown([e for i in l.p.S for e in on_key_mask(l, move(l.p.H, at(l.p.first), bare(l, (i, "U"), "Y"))[:, 0], weights_of(l, i))]))


@play
def bare_pads(n):
    """The last list shows the pad of the claim on the key of signer 5, and so its product."""
    eqs, c = [], (5, "U")
    for l in two_batches(n):
        me, slots = l.nodes[5], lambda y: move(l.p.H, at(l.p.first), y)
        W, K = slots(np.stack([l.last[h][c]["W"] for h in l.p.H])), slots(folded(me.cd["K2"][1], l.fold_coin))[:, 0]
        eqs += on_key_mask(l, np.stack([emul((g - w) % Q, einv(k)) for g, w, k in zip(me.join[c]["g"], W, K)]), weights_of(l, 5))
    return same(n, unknown(eqs))


def free_row_four(l, K, way):
    """K is taken for the product of the key of signer 1 with the elements in way. The coordinator sums truly until the sums of an attempt fail the public test.
    Then it adds to row 3 the first multiple of way that passes it. True if signer 1 sends row 4 of an attempt that fails."""
    psi, moved = {}, []

    def shift(x):
        M, tag, _, att = x
        if public_test(psi[att], M):
            return x
        moved.append(att)
        t = next(t for i in range(99) for t in [vals(b"t", (6,), i)] if public_test(psi[att], M + emul(way, t).T.reshape(-1)))
        return (M + emul(way, t).T.reshape(-1)) % Q, (tag + emul(K, t)) % Q
    l.lie.update({("sum", 2): lambda x: psi.update({x[3]: x[0]}) or x, ("sum", 3): shift})
    for a in range(l.p.B):
        l.attempt(a, b"m", upto=3)
        if moved:
            return "body" in l.msgs[a, 3][1] and not l.net.passes(l.id, a, b"m")


def found_key(own):
    """The last lists show the one element to which the fold brings the key of signer 1."""
    @play
    def run(n):
        l = lead(n).prepare().loads()
        c = lambda i: (i, (0, 1), (0, 1))
        K = bare(l, c(1), "K") - bare(l, c(5), "K") + folded(l.nodes[5].cd["K", (0, 1)][1], l.fold_coin) if own else bare(l, c(1), "K")
        return free_row_four(l, slot(l, K % Q, 0)[0], elag(CHUNKS, l.fold_coin))
    return run


def false_correction(how, when="early"):
    """The correction on row 1 of the honest signer in attempt 2 is false, and the judge names it. A coin is asked for before all replies ("early") or between two views of them ("views")."""
    @play
    def run(n):
        l, x = lead(n), (1, 0)
        c = (LEAD, (2, 0), (2,))
        power = lambda gam, j: drawn(gam, c, 99)[[r[1] for r in l.nodes[5].rel if r[0] == c].index((LEAD, j, x, 1))]

        def shift(g):
            g[LEAD, 1, x, 1] = (g[LEAD, 1, x, 1] + one()) % Q
            if how == "gamma" and l.seen is not None:
                g[LEAD, 5, x, 1] = (g[LEAD, 5, x, 1] - emul(power(l.seen, 1), einv(power(l.seen, 5)))) % Q
            return g

        def cancel(r):
            if l.seen is not None:
                r[c][0, 0] = (r[c][0, 0] - emul(emul(power(l.gamma, 1), elag(range(1, 8), l.fold_coin)[3]), einv(l.seen))) % Q
            return r

        def move_all(lists):
            e = error(l, lists, c)[0][0]
            return {h: y | {c: y[c] | dict(W=(y[c]["W"] + e) % Q)} for h, y in lists.items()}
        l.lie = {"g": shift, when: how} | (dict(c=cancel) if how == "zeta" else dict(last=move_all) if how == "own" else dict(last=mend(l, how)) if how in "KYW" else {})
        return frames(l.prepare().loads(), 2)
    return run


@play
def false_hand_off(n):
    bump = lambda o: o | {("hand", (0, 0), 1): (o["hand", (0, 0), 1] + one()) % Q}
    return named(n, lambda: lead(n, S=(1, 2), bad=(5,), lies={5: dict(shows=bump)}).prepare().loads().attempt(0, b"m")) == LEAD


def second_mask(row, want=LEAD, spoil=None):
    """A corrupt signer deals another second key mask. Its false share then passes K_0, and an honest coordinator is named.
    With spoil, a field of its message is junk, and the play works if the load ends on a certificate that names nobody."""
    @play
    def run(n):
        l, e = lead(n, bad=(5,)), np.eye(L, NI, dtype=np.int64)
        me = l.nodes[5]

        def rows(r):
            c2 = chis(me.chi, l.p)[1]
            true, want = comb(c2, (n.rec[5]["F2"] - me.sd["rho2"][1]) % Q), np.repeat(comb(c2, me.dk[None]), l.p.w, 0)
            xs, ys = (at(l.p.all) + l.p.H, np.concatenate([want, true])) if row == "long" else (at(l.p.all) + (1,), np.concatenate([want, true[:1]]))
            return r if row == "true" else r | dict(row2=move(xs, NODES[:len(xs)], ys))

        def share_(b):
            M, t = b["rows"][2]
            return b | dict(rows=b["rows"] | {2: ((M + 8 * (b["c"] * (l.p.lam[5] * e % Q) % Q).reshape(-1)) % Q, t)})
        me.lie = {"deal": lambda d: d | dict(rho2=(d["rho2"][0], (d["rho2"][1] + e) % Q)), "rows": rows, ("round", 2): share_}
        if spoil is None:
            return named(n, lambda: l.prepare().loads().attempt(0, b"m")) == want
        l.prepare()
        old = getattr(me, spoil[0])
        setattr(me, spoil[0], lambda **m: old(**m) | {spoil[1]: bytes(32)})
        try:
            l.loads()
        except Halt as h:
            return h.args[0] != "silence" and getattr(Judge(n), h.args[0])(**h.args[1]) is None
    return run


def false_load(how, want=None):
    """The coordinator is honest. Signer 5 moves its masked share with the second key mask, or sends junk for its signature on the load.
    With no name wanted, the play works if honest signer 1 refuses to go on and nobody is named."""
    @play
    def run(n):
        l, e = lead(n, bad=(5,)), np.eye(L, NI, dtype=np.int64)
        me = l.nodes[5]
        if how == "share":
            me.lie = {"deal": lambda d: d | dict(rho2=(d["rho2"][0], (d["rho2"][1] + e) % Q)), "delta": lambda dk: (dk - e) % Q}
        else:
            rows = me.rows
            me.rows = lambda **m: rows(**m) | dict(sig=bytes(32))
        return named(n, lambda: l.prepare().loads()) == want and (want is not None or l.pub.get("go", {1: True})[1] is None)
    return run


def other_coin(true, want=None, bad=(5,)):
    """Signer 5 signs its rows on another coin. The rows in true hold on that coin, and the others on the coin of the batch.
    With no name wanted, the play works if the load ends on a certificate that names nobody."""
    @play
    def run(n):
        l, chi = lead(n, bad=bad), bytes(32)
        me = l.nodes[5]
        piece, signed = me.piece, lambda r: r | dict(chi=chi, sig=me.sign("row", me.dg, chi, r["row"], r["row2"]))
        me.piece = lambda **m: signed(piece(**m) | {x: me.rows_on(chi)[x] for x in true})
        try:
            l.prepare().loads()
        except Halt as h:
            return h.args[0] != "silence" and getattr(Judge(n), h.args[0])(**h.args[1]) == want
    return run


@play
def junk_complaint(n):
    """The coordinator is honest. Helper 5 complains with junk for its signature."""
    l = lead(n, bad=(5,), lies={5: dict(complain=1)}).prepare()
    rows = l.nodes[5].rows
    l.nodes[5].rows = lambda **m: dict(complaint=rows(**m)["complaint"] | dict(cs=bytes(32)))
    try:
        l.loads()
    except Halt as h:
        return h.args[0] == "complaint" and Judge(n).complaint(**h.args[1]) is None


@play
def true_load(n):
    """The coordinator is honest. In place of its signature on the load, signer 5 shows the coordinator's signature on the true one."""
    l = lead(n, bad=(5,)).prepare()
    me, rows = l.nodes[5], l.nodes[5].rows
    me.rows = lambda **m: rows(**m) and dict(cert=dict(kind="loaded", view=me.view, load=me.load, sig=m["sig"]))
    try:
        l.loads()
    except Halt as h:
        return h.args[0] == "loaded" and Judge(n).loaded(**h.args[1]) is None


@play
def true_sum(n):
    """The coordinator is honest. In place of row 4, signer 5 sends its seed with the true sum of row 3."""
    l = lead(n, bad=(5,)).prepare().loads()
    me, step_ = l.nodes[5], l.nodes[5].round
    cert = lambda m: dict(kind="sum", kappa=me.kappa, view=me.view, load=me.load, v=5, binding=m["binding"], att=m["att"], a=3, c=me.att[m["att"]]["c"], m=m["sums"][3])
    me.round = lambda **m: dict(cert=cert(m)) if m["rnd"] == 3 else step_(**m)
    try:
        l.attempt(0, b"m")
    except Halt as h:
        return h.args[0] == "sum" and Judge(n).sum(**h.args[1]) is None


@play
def false_points(n):
    lies = {5: dict(complain=1, points=lambda c: c | dict(F=(c["F"] + 1) % Q))}
    return named(n, lambda: lead(n, S=(1, 2), bad=(5,), lies=lies).prepare().loads()) == 1


@play
def told_weights(n):
    """Helper 5 complains on a true second row, and the certificate brings a coin of its own."""
    l = lead(n, S=(1, 2), bad=(5,), lies={5: dict(complain=1)}).prepare()
    try:
        l.loads()
    except Halt as e:
        return Judge(n).complaint(**e.args[1], chi=bytes(32)) == 1


def unequal_layouts(which):
    """A corrupt signer deals its key with other values in one layout. The coordinator is honest."""
    @play
    def run(n):
        l, a = lead(n, 12, bad=(5,)), vals(b"a", (NI, 6)) * (U6[5] if which == "sixth" else 1)
        more = move(at((0, 1)), (1, 2, 3, 4, 5), np.swapaxes(packed(a.T, 2), 1, 2))
        l.nodes[5].lie["skew"] = lambda d: d | (dict(K2=(2, (d["K2"][1] + more) % Q)) if which == "sixth" else {x: (2, (d[x][1] + a) % Q) for x in (("K", (2, 0)), ("K", (1, 2)))})
        l.prepare().loads()
        cd, eqs = deal_checker(l.p, l.nodes[5].kappa, 5)[0], []
        for att in (2, 3, 4, 5, 8):
            m, b = row2(l, att)
            v, co = residue(n, l.p, cd, l.g, 5, None, 2, att, b["c"], m["M"], m["tag"], l.dsum), a * (8 * b["c"] % Q)[:, None] % Q
            eqs.append((co, (v + edot(co, rho_els(l.dsum))) % Q if which == "sixth" else (edot(a, els(2, m["M"])) - v) % Q))
        return same(n, unknown(eqs))
    return run


def unequal_slots(dealt):
    """The key on the tag shares of row 2 differs between slots, by a false dealing or since it has degree f."""
    @play
    def run(n):
        more = move(at((0, 1)), (1, 2, 3, 4, 5), vals(b"a", (2, 2, 6)) * np.array([0, 1])[:, None])
        skew = (lambda d: d | {("Kq", (0, 1)): (2, (d["Kq", (0, 1)][1] + more) % Q)}) if dealt else lambda d: d | dict(Kp=(1, d["Kp"][1] * np.array([0, 1])[:, None]))
        l = lead(n, 12, lie=dict(skew=skew)).prepare().loads()
        me, flat, eqs = l.nodes[5], lambda y: np.swapaxes(unpacked(np.swapaxes(y, 1, 2)), 0, 1), []
        U, K5 = lambda y: flat(move(l.p.H, at((0, 1)), y[1])), slot(l, me.cd["K", (0, 1)][1], 0)
        known = (U(me.cd["BU"]) - U(me.sd["tU", 5]) - flat(l.g[5, "U"]) - emul(K5, rho_els(l.dsum))) % Q
        for att in (2, 3, 4, 5, 8, 9):
            b, (g, _, s, _, _) = row2(l, att)[1], where(l.p, att)
            first, here = (l.cd["Kq", (0, 1)], l.cd["Kq", l.p.set[g]]) if dealt else (l.cd["Kp"],) * 2
            D = np.stack([slot(l, first[1], i % 2)[1] - slot(l, here[1], s)[1] for i in range(NI)]) % Q * (8 * b["c"] % Q)[:, None] % Q
            eqs.append((emul(D, K5), (residue(n, l.p, l.cd, l.g, LEAD, 1, 2, att, b["c"], *b["rows"][2], l.p.lam[1] * l.dks[1] % Q) - edot(D, known)) % Q))
        return same(n, unknown(eqs))
    return run


@play
def one_place(n):
    l = lead(n).prepare().loads()
    b, b2 = row2(l, 0)[1], row2(l, 1, b"n", place=0)[1]
    return n.is_key({1: over(b2["rows"][2][0] - b["rows"][2][0], 8 * l.p.lam[1] * (b2["c"] - b["c"])), 5: n.rec[5]["S"]})


@play
def other_form(n):
    l = lead(n)
    l.dealings()
    return Judge(n).replay(view=dict(task=l.task, firsts=l.firsts), j=1, list=l.dealt[1]["list"], sig=l.dealt[1]["sig"], form=FORM[:2], **l.nodes[1].ask()) == 1


@play
def task_form(n):
    """No holder is corrupt. The task names the form without trees, and a false sum opens the key of signer 1."""
    l = lead(n, bad=(LEAD,), extra=dict(form=FORM[:2]), lie={("sum", 1): lambda x: ((x[0] + 1) % Q, x[1])}).prepare().loads()
    try:
        l.attempt(0, b"m")
    except Halt as h:
        return h.args[0] == "sum" and Judge(n).sum(**h.args[1]) is None


@play
def foreign_step(n):
    l = lead(n, lie={("sum", 1): lambda x: ((x[0] + (x[2] == 5)) % Q, x[1])}).prepare().loads()
    l.attempt(0, b"m", upto=1)
    got = l.nodes[1].dispute(cert=dict(kind="sum", kappa=l.nodes[5].kappa, view=l.view, load=l.load, v=5, binding=(b"m", 0), att=0, a=1, c=np.zeros(NI, np.int64), m=l.sums[0, 1][5][1]))
    return got and n.is_key({1: l.dks[1] + unpacked(move(l.p.H, at(l.p.first), deal_signer(n, l.p, got["key"])["rho"][1])), 5: n.rec[5]["S"]})


other_slot = play(lambda n: frames(lead(n).prepare().loads(), slot=1))


def false_message(l, sign, j=1, t=1, **more):
    """A false message of round 1 in the name of j, under the signature that sign gives."""
    body = dict(c=np.zeros(NI, np.int64), rows={1: (np.full(ROWS[1], t), {v: one() for v in l.p.V})})
    sig = sign(root_of(l.id, H(l.load), j, (b"m", 0), 0, 1, body))
    return sig is not None and Judge(l.net).message(**l.evidence(j, (b"m", 0), 0, 1, 1, dict(body=body, sig=sig), **more)) == j


def signs(t): return lambda m: t.sign(0, t.rnd(0), m)
def tree(l, key): return Tree(flow(32, key, l.id, "tree"), l.p.height)


@play
def tree_from_kappa(n):
    l = lead(n, lie={("sum", 1): lambda x: ((x[0] + 1) % Q, x[1])}).prepare().loads()
    try:
        l.attempt(0, b"m")
    except Halt as e:
        return false_message(l, signs(tree(l, e.args[1]["kappa"])))


def foreign_tree(listed_, j=1):
    @play
    def run(n):
        t = Tree(b"own", 5)
        l = lead(n, lie=dict(lists=lambda x: x | {j: x.get(j, {}) | dict(tree=(t.name, t.root))}) if listed_ else {}).prepare().loads()
        return false_message(l, signs(t), j, tree=(t.name, t.root))
    return run


@play
def opened_seed(n):
    l = lead(n)
    l.lie["last"] = lambda x: setattr(l, "got", l.nodes[1].ask()) or x
    try:
        l.prepare()
    except Halt:
        l.view, l.locks = l.nodes[5].view, {}
        l.load = dict(dg=H(l.view), dks={j: 0 * n.s for j in l.p.S})
        return false_message(l, signs(tree(l, l.got["seed"])))


@play
def late_ask(n):
    """No holder is corrupt. The coordinator asks after the load."""
    l = lead(n, bad=(LEAD,)).prepare().loads()
    got = {j: l.nodes[j].ask() for j in l.p.S}
    rho = lambda j: unpacked(move(l.p.H, at(l.p.first), deal_signer(n, l.p, flow(32, got[j]["seed"], l.id, "deal"))["rho"][1]))
    return all(got.values()) and n.is_key({j: l.dks[j] + rho(j) for j in l.p.S}) and false_message(l, signs(tree(l, got[1]["seed"])))


def other_challenge(j):
    """The coordinator is honest. Signer j sends rows 2 and 3 under another challenge. The judge names the coordinator, or the honest signer refuses the sums while the cheater answers."""
    @play
    def run(n):
        l = lead(n, bad=(j,))
        me = l.nodes[j]

        def other(b):
            c = me.att[0]["c"] = b["c"] % (Q - 1) + 1
            return dict(c=c, rows={a: me.shares(a, 0, c) for a in ROUND[2]})
        me.lie = {("round", 2): other}
        name = named(n, lambda: l.prepare().loads().attempt(0, b"m"))
        return name == LEAD if j == 5 else (0, 3) in l.msgs and l.msgs[0, 3][5] is None and l.msgs[0, 3][1] is not None
    return run


@play
def false_rejection(n):
    """The coordinator is honest. Signer 5 calls each attempt rejected in place of its row 4."""
    l = lead(n, bad=(5,)).prepare().loads()
    step_ = l.nodes[5].round
    l.nodes[5].round = lambda **m: dict(rejected=True) if m["rnd"] == 3 else step_(**m)
    return not any([l.attempt(a, b"m") for a in range(l.p.B)]) and any(n.passes(l.id, a, b"m") for a in range(l.p.B))


def two_signatures(again):
    @play
    def run(n):
        l = lead(n).prepare().loads()
        l.attempt(0, b"m", upto=2)
        ms = [(1, l.msgs[0, 1][1]), (1, l.nodes[1].round(att=0, rnd=1, binding=(b"m", 0), sums={}, sig=l.sign("start", l.dg2, 0, (b"m", 0)))) if again else (2, l.msgs[0, 2][1])]
        seen = [(root_of(l.id, l.dg2, 1, (b"m", 0), 0, r, m["body"]), m["sig"]) for r, m in ms if m["sig"]["leaf"] == 0]
        return false_message(l, lambda m: forge(*l.lists[1]["tree"], 0, seen, m))
    return run


@play
def collision(n):
    """The adversary is told the shares, so it foresees the message and picks the counter. It pairs 2^17 false messages with up to 2^18 counters, which gives eight equal digests of 32 bits in the mean."""
    l = lead(n, 2).prepare().loads()
    zero, (name, root) = np.zeros(NI, np.int64), l.lists[1]["tree"]
    body, cut = dict(c=zero, rows={1: l.nodes[1].shares(1, 0, zero)}), lambda m: G(b"msg", name, root, 0, bytes(24), m)[:DIGITS // 2]
    false = lambda t: root_of(l.id, l.dg2, 1, (b"m", 0), 0, 1, dict(c=zero, rows={1: (np.full(ROWS[1], t), {v: one() for v in l.p.V})}))
    table = {cut(false(t)): t for t in range(TRIES)}
    hit = next(((ctr, table[y]) for ctr in range(2 * TRIES) for y in [cut(root_of(l.id, l.dg2, 1, (b"m", ctr), 0, 1, body))] if y in table), None)
    return hit and l.attempt(0, b"m", ctr=hit[0], upto=1) and false_message(l, lambda m: l.msgs[0, 1][1]["sig"], t=hit[1])


@play
def other_leaf(n):
    l = lead(n).prepare().loads()
    l.attempt(1, b"m", upto=1)
    g = l.msgs[1, 1][1]
    return false_message(l, lambda m: forge(*l.lists[1]["tree"], 3, [(root_of(l.id, l.dg2, 1, (b"m", 0), 1, 1, g["body"]), g["sig"])], m) or g["sig"])
