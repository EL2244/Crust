"""Parts of certificates_cheaper_inputs.py: load, signing, the coordinator and the judge."""
from _cert_cheap_wide import *


def comb(chi, v): return (v.reshape(len(v), 1, -1) * chi[None] % Q).sum(-1) % Q
def chis(coin, p): return weights(coin, (R, L * NI // p.k), "first row"), weights(coin, (R, L * NI), "second row")
def value(row, xs): return move(NODES[:len(row)], xs, row)
def leaf_of(net, att, rnd): return 3 * att + rnd - 1 if forms(net, "leaf of a round") else att
def root_of(bid, dg2, j, binding, att, rnd, body): return H(bid, "round", rnd, att, j, LEAD, binding, dg2, body)
ROUND = {1: (1,), 2: (2, 3), 3: (4,)}


def where(p, att):
    """Group, wide polynomial, slot, part, and the place of the slot in the replies of the part."""
    g, pi, sl = att // p.k, att // p.w, att % p.w
    return g, pi, sl, (g, pi), p.slots[g, pi].index(sl)


def passes(*a, **b): return not residue(*a, **b).any()


def residue(net, p, cd, g, v, j, a, att, c, M, tags, kd, slot=None):
    """The test under the key of checker v: on a sum if j is None, and else on the message of signer j."""
    grp, pi, sl, x, u = where(p, att)
    sl = sl if slot is None else slot
    S, st = lambda name: move(p.H, at((sl,)), cd[name][1])[0], p.set[grp]
    U = lambda name: np.swapaxes(unpacked(np.swapaxes(move(p.H, at(p.first), cd[name][1]), 1, 2)), 0, 1)
    flat = lambda y: np.swapaxes(unpacked(np.swapaxes(y, 1, 2)), 0, 1)
    e = wide(els(a, (M - 8 * (c * kd % Q).reshape(-1)) % Q if a == 2 else M))
    if j is None:
        want, tag = edot(S(("K", st)), e) + S(("B", a))[grp if a == 2 else pi] - g[v, x, a][u, 0], tags
        more = U("BU") - flat(g[v, "U"])
    else:
        Kt = S(("Kq", st)) if a == 2 and forms(net, "constant key on row 2") else S("Kp")
        want, tag = edot(S("K0"), e) + edot(Kt, np.stack([tags[i] for i in p.S])) + S(("B", j, a))[pi] - g[LEAD, j, x, a][u, 0], tags[LEAD]
        more = U(("BU", j)) - flat(g[LEAD, j, "U"]) + S(("BU2", j)) - g[LEAD, j, "U2"][sl]
    return (tag - want - (8 * (c[:, None] * (more % Q) % Q).sum(0) if a == 2 else 0)) % Q


def read_round(s, view, dg2, j, binding, att, rnd, body, sig, lock, told=None):
    """The tests of a reader on a message of rounds 1 to 3."""
    p, m = s.p, root_of(s.id, dg2, j, binding, att, rnd, body)
    if "ots" not in p.form:
        return base(s.valid(j, sig, "round", m))
    s.need(member_of_S=j in p.S, signature_on_dg=s.valid(j, lock, "lock", H(view)))
    name, root = view["lists"].get(j, {}).get("tree", (b"", b"")) if s.keeps("tree from dg") or told is None else told
    leaf, height = (leaf_of(s.net, att, rnd), p.height) if s.keeps("leaf and height at a reader") or s.corrupt else (sig["leaf"], len(sig["path"]))
    base(climbs(name, root, leaf, height, m, sig))


def test_rows(s, p, rows, count=True):
    base(all(len(r["row"]) == p.d + 1 for r in rows.values()))
    s.need(count_of_coefficients=all(len(r["row2"]) == p.Dw + 1 for r in rows.values()))


def misses(p, chi, r, dk):
    """For each row, True if its slots miss the masked share."""
    c1, c2 = chis(chi, p)
    return bool((value(r["row"], at(p.first)) != comb(c1, packed(dk, p.k))).any()), bool((value(r["row2"], at(p.all)) != comb(c2, dk[None])).any())


class Node(Helper):
    @step("locks")
    def delta(s, locks):
        s.turn("locked", "loading")
        p = s.p
        base(all(s.valid(v, locks[v], "lock", s.dg) for v in p.H + (LEAD,)))
        if s.me not in p.S:
            return {}
        s.rho = unpacked(move(p.H, at(p.first), s.sd["rho"][1]))
        s.dk = s.cheat("delta", (s.rec["S"] - s.rho) % Q)
        return dict(dk=s.dk, sig=s.sign("delta", s.dg, s.dk))

    @step("dks", "dsum")
    def piece(s, dks, dsum):
        s.turn("loading", "opened")
        p, s.dks, s.dsum, s.chi = s.p, dks, dsum, H(s.dg, s.net.coin(s.id, "load"))
        if s.me not in p.S:
            return dict(chi=s.chi)
        base((dks[s.me] == s.dk).all())
        r = s.cheat("rows", s.rows_on(s.chi))
        return dict(r, chi=s.chi, sig=s.sign("row", s.dg, s.chi, r["row"], r["row2"]))

    def rows_on(s, chi):
        p = s.p
        c1, c2, hs = *chis(chi, p), [h - 1 for h in p.H]
        return dict(row=move(p.H[:p.d + 1], NODES[:p.d + 1], comb(c1, (s.rec["F"][hs] - s.sd["rho"][1]) % Q)[:p.d + 1]),
                    row2=move(p.H[:p.Dw + 1], NODES[:p.Dw + 1], comb(c2, (s.rec["F2"][hs] - s.sd["rho2"][1]) % Q)[:p.Dw + 1]))

    @step("rows", "sig")
    def rows(s, rows, sig):
        s.turn("opened", "loaded")
        p, (c1, c2) = s.p, chis(s.chi, s.p)
        s.load = dict(dg=s.dg, dks=s.dks, dsum=s.dsum, chi=s.chi, rows={j: (r["row"], r["row2"]) for j, r in rows.items()})
        s.dg2 = H(s.load)
        base(set(rows) == set(p.S) and s.valid(LEAD, sig, "loaded", s.dg2) and all(s.valid(j, r["sig"], "row", s.dg, r["chi"], r["row"], r["row2"]) for j, r in rows.items()))
        s.need(own_coin_at_a_holder=all(r["chi"] == s.chi for r in rows.values()))
        test_rows(s, p, rows)
        for j, r in rows.items():
            base((value(r["row"], (s.me,)) == comb(c1, (s.rec["col"][j] - s.sp[j]["rho"])[None] % Q)).all())
            if s.keeps("second row at a helper") and (value(r["row2"], (s.me,)) != comb(c2, (s.rec["col2"][j] - s.sp[j]["rho2"])[None] % Q)).any() or s.lie.get("complain") == j:
                c = s.cheat("points", dict(F=s.rec["col2"][j], fs=s.rec["salt"][j], rho=s.sp[j]["rho2"], rs=s.rs[j]["rho2"]))
                s.stage = "dropped"
                return dict(complaint=dict(c, j=j, h=s.me, r=r, view=s.view, cs=s.sign("complaint", s.dg, j, r, c)))
        if s.me in p.S and not s.corrupt and (sum(p.lam[j] * value(rows[j]["row"], at(p.first)) for j in p.S) % Q != comb(c1, packed(s.dsum, p.k))).any():
            s.stage = "dropped"
            return dict(cert=dict(kind="loaded", view=s.view, load=s.load, sig=sig))
        return dict(sig=s.sign("loaded", s.dg2))

    @step("sigs")
    def go(s, sigs):
        s.turn("loaded", "signing")
        base(all(s.valid(h, sigs[h], "loaded", s.dg2) for h in s.p.H))
        s.att, s.store, s.ctr, s.sentrow = {}, {}, -1, set()
        return True

    def shares(s, a, att, c):
        p = s.p
        g, pi, sl, _, _ = where(p, att)
        S = lambda name: move(p.H, at((sl,)), s.sd[name][1])[0]
        M, t = S(("R", a))[pi], {v: S(("t", v, a))[g if a == 2 and v != LEAD else pi] for v in p.V}
        if a == 2:
            U = lambda v: unpacked(np.swapaxes(move(p.H, at(p.first), s.sd["tU", v][1]), 1, 2)).T
            M = (M + 8 * (c * (p.lam[s.me] * s.rec["S"] % Q) % Q).reshape(-1)) % Q
            t = {v: (t[v] + 8 * (c[:, None] * ((U(v) + (S("tU2") if v == LEAD else 0)) % Q) % Q).sum(0)) % Q for v in p.V}
        return M, t

    def tested(s, att, a, m):
        """A sum under its own key. A failure publishes the seed and drops the batch."""
        A = s.att[att]
        base(s.valid(LEAD, m["sig"], "sum", s.dg2, s.me, A["binding"], att, a, A["c"], m["M"], m["tag"], m.get("root")))
        if s.corrupt or passes(s.net, s.p, s.cd, s.g, s.me, None, a, A["place"], A["c"], m["M"], m["tag"], s.dsum):
            return True
        s.stage = "dropped"
        s.cert = dict(kind="sum", kappa=s.kappa, view=s.view, load=s.load, v=s.me, binding=A["binding"], att=att, a=a, c=A["c"], m=m)

    def send(s, att, rnd):
        A = s.att[att]
        body = s.cheat(("round", rnd), dict(c=A["c"] * (rnd > 1), rows={a: s.shares(a, A["place"], A["c"]) for a in ROUND[rnd]}))
        m = root_of(s.id, s.dg2, s.me, A["binding"], att, rnd, body)
        if "ots" in s.p.form:
            leaf = leaf_of(s.net, att, rnd)
            sig = s.tree.sign(leaf, bytes(24) if not forms(s.net, "randomizer") else s.tree.rnd(leaf) if forms(s.net, "formed randomizer") else s.fresh(24), m)
        else:
            sig = s.sign("round", m)
        s.sentrow.update((att, a) for a in ROUND[rnd])
        A["at"] = max(A["at"], rnd + 1)
        return dict(body=body, sig=sig)

    @step("att", "rnd", "binding", "sums", "sig", "place?")
    def round(s, att, rnd, binding, sums, sig, place=None):
        """The start carries the binding, which is ideal here: message and counter under the coordinator's signature."""
        base(s.stage == "signing" and s.me in s.p.S)
        ask = H(binding, sums)
        if (att, rnd) in s.store:
            base(s.store[att, rnd][0] == ask)
            return s.store[att, rnd][1] if s.keeps("stored bytes") else s.send(att, rnd)
        if rnd == 1:
            base(att in range(s.p.B) and att not in s.att and binding[0] in s.approved and binding[1] >= s.ctr and s.valid(LEAD, sig, "start", s.dg2, att, binding))
            s.ctr, s.att[att] = binding[1], dict(binding=binding, at=1, c=np.zeros(NI, np.int64), place=att if s.keeps("place of an attempt") or place is None else place, sums={})
        A = s.att.get(att)
        base(A and A["at"] == rnd and A["binding"] == binding and set(sums) == set(ROUND.get(rnd - 1, ())))
        for a, m in sums.items():
            if not s.tested(att, a, m):
                return dict(cert=s.cert)
            A["sums"][a] = m
        if rnd == 2:
            A["c"] = challenge(binding[0], sums[1]["M"])
        if rnd == 3 and not public_test(sums[2]["M"], sums[3]["M"]):
            A["at"] = 9
            return dict(rejected=True)
        if rnd == 4:
            A["at"] = 9
            return s.finish(att, A)
        s.store[att, rnd] = ask, s.send(att, rnd)
        return s.store[att, rnd][1]

    def finish(s, att, A): return dict(z=respond(A["sums"][2]["M"], A["sums"][4]["M"]), c=A["c"])

    @step("cert")
    def dispute(s, cert):
        """Without this bar it opens the key behind its masks of rows 1 and 3."""
        s.need(steps_of_the_own_form="clear" in s.p.form)
        base(s.stage == "signing" and cert["load"]["dg"] == s.dg and Judge(s.net).sum(**cert) == LEAD)
        s.stage = "dropped"
        return dict(key=s.dealkey)


class Judge(Helper):
    def __init__(s, net): Party.__init__(s, net, "judge"); s.file = net.file

    def opens(s, view, form=None):
        base(view["task"].get("form", s.file["form"]) == s.file["form"])
        s.p = Shape(s.file, view["task"], None if s.keeps("form at the judge") else form)
        base(s.p.ok() and view["task"]["file"] == H(s.file))
        if "wide" in s.file["form"]:
            s.need(count_at_the_judge=s.p.n == s.file["NH"])
        s.id = H(view["task"], view["firsts"])
        return s.p

    def key(s, view, load, kappa, v):
        base(load["dg"] == H(view))
        cd, leaves = deal_checker(s.p, kappa, v)
        base(H(leaves) == view["lists"][v]["root"])
        return cd

    @step("kind", "kappa", "view", "load", "j", "binding", "att", "rnd", "a", "m", "lock", "tree?", "slot?", "form?")
    def message(s, kind, kappa, view, load, j, binding, att, rnd, a, m, lock, tree=None, slot=None, form=None):
        p = s.opens(view, form)
        read_round(s, view, H(load), j, binding, att, rnd, m["body"], m["sig"], lock, tree)
        base(j in p.S and a in ROUND[rnd] and att in range(p.B))
        M, t = m["body"]["rows"][a]
        return None if passes(s.net, p, s.key(view, load, kappa, LEAD), view["g"], LEAD, j, a, att, m["body"]["c"], M, t, p.lam[j] * load["dks"][j] % Q, None if s.keeps("slot at the judge") else slot) else j

    @step("kind", "kappa", "view", "load", "v", "binding", "att", "a", "c", "m")
    def sum(s, kind, kappa, view, load, v, binding, att, a, c, m):
        p = s.opens(view)
        base(v in p.S and s.valid(LEAD, m["sig"], "sum", H(load), v, binding, att, a, c, m["M"], m["tag"], m.get("root")))
        return None if passes(s.net, p, s.key(view, load, kappa, v), view["g"], v, None, a, att, c, m["M"], m["tag"], load["dsum"]) else LEAD

    @step("j", "h", "r", "view", "cs", "F", "fs", "rho", "rs", "chi?")
    def complaint(s, j, h, r, view, cs, F, fs, rho, rs, chi=None):
        p, dg = s.opens(view), H(view)
        base(s.valid(j, r["sig"], "row", dg, r["chi"], r["row"], r["row2"]) and s.valid(h, cs, "complaint", dg, j, r, dict(F=F, fs=fs, rho=rho, rs=rs)))
        if s.keeps("hashes of the second points") and (H(F, fs, 2) != s.file["leaf2"][j, h] or H(s.id, "rho2", rho, rs) != view["lists"][j]["rho2"][p.H.index(h)]):
            return h
        chi = r["chi"] if s.keeps("second weights from the signed coin") or chi is None else chi
        return h if (value(r["row2"], (h,)) == comb(chis(chi, p)[1], (F - rho)[None] % Q)).all() else j

    @step("j", "r", "view", "dk", "dsig")
    def slots(s, j, r, view, dk, dsig):
        p, dg = s.opens(view), H(view)
        base(s.valid(j, r["sig"], "row", dg, r["chi"], r["row"], r["row2"]) and s.valid(j, dsig, "delta", dg, dk))
        return j if any(misses(p, r["chi"], r, dk)) else None

    @step("j", "r", "view")
    def other_coin(s, j, r, view):
        """The pieces are ideal, so the judge takes the coin from the engine."""
        s.opens(view)
        base(s.valid(j, r["sig"], "row", H(view), r["chi"], r["row"], r["row2"]))
        return j if r["chi"] != H(H(view), s.net.coin(s.id, "load")) else None

    @step("kind", "view", "load", "sig")
    def loaded(s, kind, view, load, sig):
        """The digest of the load that the coordinator signed, with its own rows, masked shares, sum and coin."""
        p = s.opens(view)
        base(load["dg"] == H(view) and s.valid(LEAD, sig, "loaded", H(load)) and set(load["rows"]) == set(load["dks"]) == set(p.S))
        off = any(any(misses(p, load["chi"], dict(row=a, row2=b), load["dks"][j])) for j, (a, b) in load["rows"].items())
        return LEAD if off or (load["dsum"] != sum(p.lam[j] * load["dks"][j] for j in p.S) % Q).any() else None

    @step("view", "j", "seed", "kappa", "list", "sig", "form?")
    def replay(s, view, j, seed, kappa, list, sig, form=None):
        p, x = s.opens(view, form), view["firsts"][j]
        base(x["seed"] == H(j, x["nonce"], seed) and x["kappa"] == H(j, x["nonce"], kappa) and s.valid(j, sig, "list", j, list))
        return j if H(list) != H(listing(s.net, p, s.id, j, seed, kappa, deal_signer(s.net, p, flow(32, seed, s.id, "deal"), s.keeps("own masks")))) else None
