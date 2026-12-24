"""The steps of a place from the tests of degree to the store, for certificates_keys_inputs.py."""
from _cert_keys_place import *


def xor_all(xs):
    out = bytes(32)
    for x in xs:
        out = xor(out, x)
    return out


def tie_coin(net, rid, pieces, width): return nums(net.r * width, "tie", rid, pieces).reshape(net.r, width)
def load_coin(net, dg, pieces, width): return nums(net.r * width, "load", dg, pieces).reshape(net.r, width)
def lam(S): return lag(sorted(set(S)), 0)


def sides(net, t, old, V):
    """Both sides of the tie for each signer, row and old slot, from the opened lists."""
    o, c = old["com"], t["com"]
    a = {j: unpack({p[1]: x[j] for p, x in V["H"]["tie"].items()}, o["k"], deg(o)) for j in t["S"]}
    b = {j: total([at({p[1]: x[j] for p, x in V["new"]["tie"].items()}, s, deg(c) + c["k"] - 1) for s in slots(c["k"])]) for j in t["S"]}
    return a, b


def opened_value(net, t, V, g, name):
    c = t["com"]
    pts = {spot(net, t, g, p): x for p, x in V[g][name].items()}
    return at(pts, 0, c["f"]) if g == "base" else unpack(pts, c["k"], deg(c))


def shift_at(F, h):
    k = F["com"]["k"]
    return at(lane(pad_to(F["shift"], k * blocks(NV, k)), k), h)


def row_slots(row, o): return unpack(row, o["k"], deg(o))
def slot_sums(chi, v, k): return np.stack([weigh(chi, x) for x in lane(v, k).values()], 1).reshape(-1)


class Place(Start):
    def echoes(s, ms, name, who, dig, to=None):
        return sorted(ms) == sorted(who) and all(signed(s.net, key_of(s.t, s.old, p), s.id, m, step=name, by=p, to=to, dig=dig or m["dig"]) for p, m in ms.items())

    @stage("echoes")
    def dealt(s, echoes):
        s.turn("dealt", "degree")
        s.mix = {}
        for g in filter(s.classes, s.gd):
            must(s.corrupt or s.echoes(echoes[g], "dealt", s.grp[g], s.gd[g], g))
            s.mix[g] = {}
            for x, (_, _, names) in s.classes(g).items():
                v = np.concatenate([y[n] for _, y in sorted(s.got.items()) for n in names if n in y])
                w = s.net.coin(s.net.r * len(v), s.id, g, x, s.gd[g]).reshape(s.net.r, -1)
                s.mix[g][x] = weigh(w, v) + total([y["blind", g, x] for y in s.got.values() if ("blind", g, x) in y])
        return {g: s.out("degree", v, s.gd[g], g) for g, v in s.mix.items()}

    def group_lists(s, name, g, m, mine):
        body = s.hear(m, reply_step(s.net, name), s.gd[g], g)
        must(s.corrupt or sorted(body) == sorted(s.grp[g]))
        s.test(own_point=repr(body[s.me]) == repr(mine))
        s.gd[g] = H(s.gd[g], name, body)
        return body

    @stage("replies")
    def degree(s, replies):
        s.turn("degree", "wait")
        for g in s.mix:
            body = s.group_lists("degree", g, replies[g], s.mix[g])
            s.test(degree=all(fits({spot(s.net, s.t, g, p): v[x] for p, v in body.items()}, d) for x, (d, _, _) in s.classes(g).items()))
        return {g: s.out("degrees", None, s.gd[g], g) for g in s.mix}

    @stage("echoes")
    def wait(s, echoes):
        s.turn("wait", "pieces")
        for g in {"base", "H"} & set(s.gd):
            must(s.corrupt or s.echoes(echoes[g], "degrees", s.grp[g], s.gd[g], g))
        if "H" in s.gd:
            new = echoes.get("new", {})
            s.need(wait_echoes=lambda: s.echoes(new, "degrees", s.grp["new"], None, "new") and len({m["dig"] for m in new.values()}) == 1)
            return s.out("piece", s.piece("tie"), s.gd["H"], "H")
        return s.out("piece", s.piece("rho"), s.gd["new"], "new") if s.t["kind"] == "make" and s.me[0] == "new" else {}

    def take_pieces(s, body, use, who, count, hashes):
        tests = sorted(body) == sorted(who), all(marks(s.net, s.lists, p)[use] == s.mark(p, use, x) for p, x in body.items())
        s.need(**dict(zip((count, hashes), tests))) if count else must(s.corrupt or all(tests))
        return [x for _, x in sorted(body.items())]

    @stage("reply")
    def pieces(s, reply):
        s.turn("pieces", "opened")
        t, c, n, me, out = s.t, s.t["com"], s.net, s.me[1], {}
        body = s.hear(reply, "pieces", s.dl)
        try:
            got = s.take_pieces(body, *(("rho", s.grp["new"], "all_pieces", "piece_hash") if t["kind"] == "make" else ("tie", s.grp["H"], "all_tie_pieces", "tie_piece_hash")))
        except Refused:
            s.opening()
            raise
        s.gd = {g: H(d, "pieces", body) for g, d in s.gd.items()}
        if t["kind"] == "make":
            s.pub = xor_all(got)
            if "base" in s.gd:
                s.share = n.engine(s.id, c["f"])["pts"][spot(n, t, "base", s.me)]
                g = unpack(s.row, c["k"], deg(c))[:NV]
                out["base"] = dict(shift=s.share[:NV] - g, hand=mul(matrix(s.pub), s.share[:NV]) + s.share[NV:] - total([y["R"] for y in s.got.values() if "R" in y]))
                if not n.quiet:      # a replay ends before the lock, and no message before it holds the corrections
                    s.vals["check"] = n.corrections(s.id, matrix(s.pub))
        else:
            o, k = s.old["com"], c["k"]
            chi, by = tie_coin(n, s.id, got, s.L // o["k"]), {j: s.got["old", j] for j in t["S"] if ("old", j) in s.got}
            if "H" in s.gd:
                out["H"] = dict(tie={j: weigh(chi, y["rho"]) + y["mu"] for j, y in by.items()})
            if "new" in s.gd:
                w, used = lag(slots(k), me), s.L if s.has("spare carried") else NV
                W = np.zeros((n.r, o["k"], blocks(s.L, k)), np.int64)      # the public polynomials at this point
                for i in range(used):
                    W[:, i % o["k"], i // k] += chi[:, i // o["k"]] * w[-(i % k)]
                B = blocks(NV, k)
                out["new"] = dict(tie={j: weigh(W.reshape(-1, W.shape[2]) % P, y["rho"]) + y["masks"] for j, y in by.items()},
                                  gamma=at(s.col, 0, c["f"]) - total([y["rho"][:B] * lam(t["S"])[j] for j, y in by.items()]))
        s.sent = out
        return {g: s.out("opened", v, s.gd[g], g) for g, v in out.items()}

    @stage("replies")
    def opened(s, replies):
        s.turn("opened", "lock")
        c = s.t["com"]
        for g, mine in s.sent.items():
            body = s.group_lists("opened", g, replies[g], mine)
            V = s.vals[g] = {x: {p: v[x] for p, v in body.items()} for x in mine}
            fit = lambda x, d, j=None: fits({spot(s.net, s.t, g, p): v if j is None else v[j] for p, v in V[x].items()}, d)
            if g == "base":
                s.test(fit_shift=fit("shift", c["f"]), fit_hand=fit("hand", c["f"]))
            elif g == "H":
                s.test(fit_old_tie=all(fit("tie", deg(s.old["com"]), j) for j in s.t["S"]))
            else:
                s.test(fit_new_tie=all(fit("tie", deg(c) + c["k"] - 1, j) for j in s.t["S"]), fit_gamma=fit("gamma", deg(c)))
        return s.out("passed", None, s.dl)

    @stage("reply")
    def lock(s, reply):
        s.turn("lock", "go")
        D = s.hear(reply, "dg", s.dl)
        must(s.corrupt or D["dl"] == s.dl and s.echoes(D["echoes"], "passed", s.all, s.dl))
        s.test(own_value=all(repr(D["vals"][g]) == repr(v) for g, v in s.vals.items()))
        if s.t["kind"] == "move":
            s.test(tie_equal=lambda: all(same(a, b) for a, b in zip(*(x.values() for x in sides(s.net, s.t, s.old, D["vals"])))))
        s.D, s.dg = D, H("dg", s.id, D["dl"], D["vals"], sorted(D["echoes"]))
        return s.out("lock", None, s.dg)

    @stage("reply")
    def ask(s, reply):
        must(s.at not in ("join", "hashes", "nonces", "gone", "done"))
        s.hear(reply, "ask", None)
        s.need(no_ask_after_lock=s.dg is None)
        return s.opening()

    @stage("sigs")
    def go(s, sigs):
        s.need(locked=s.at == "go")
        must(s.at not in ("gone", "done"))
        good = {p for p, m in sigs.items() if s.dg and p in s.all and signed(s.net, key_of(s.t, s.old, p), s.id, m | dict(by=p), step="lock", to=None, dig=s.dg)}
        if s.at == "go":
            (s.need if s.keeps("no opening at go") else s.test)(lock_parties=all(p in good for p in s.all if p[0] != "lead"), lock_leads=all(p in good for p in s.all if p[0] == "lead"))
            s.at = "after"
        if hasattr(s, "R"):
            lead = ("lead", s.t["lead"])
            return s.out("share", dict(R=s.R, tau={v: x for v, x in s.tau.items() if v != lead}, tag=s.tau[lead]), s.dg)
        if hasattr(s, "rho"):
            o = s.old["com"]
            s.F = {h: v + shift_at(s.old, h) for h, v in s.mine["row"].items()}
            return s.out("delta", row_slots(s.F, o) - s.rho[:s.L], s.dg)
        return {}

    @stage("reply")
    def take(s, reply):
        must(s.at == "after")
        m = s.hear(reply, "sum", s.dg, s.me)
        K, B = s.net.mac(s.kappa, [0], NT)
        if s.keeps("own key test") and not same(m["tag"], mul(K, m["t"]) + B[0] - s.D["vals"]["check"][0][s.me]):
            out = s.net.show(dict(kappa=s.kappa, accused=reply))
            s.drop(word="failed")
            return out
        return s.keep(s.pub, m["t"], opened_value(s.net, s.t, s.D["vals"], "base", "shift"))

    def form_file(s, rho, t, shift):
        return dict(com=s.t["com"], leads=s.t["leads"], epoch=s.old["epoch"] + 1 if s.old else 0, old=s.t["old"], first=first(s.net, s.old) if s.old else None, id=s.id, pairs=s.lists["pairs"], rho=rho, t=t, shift=shift)

    def gives(s, t): return s.dg and fid(s.net, s.form_file(s.pub, t, opened_value(s.net, s.t, s.D["vals"], "base", "shift")))      # the file of a key generation that waits for t

    def keep(s, rho, t, shift):
        F, peers = s.form_file(rho, t, shift), [q for q in s.lists["pairs"][s.me] if q[0] != "pieces"]
        rec = dict(file=F, me=s.me, keys={q: s.pairkey(q) for q in peers})
        if s.me[0] == "new":
            rec |= dict(row=s.row, col=s.col, salts={q: (s.salt("cell", s.me, q), s.salt("cell", q, s.me)) for q in peers if q[0] == "new"})
        sig = s.box.keep(rec)
        s.erase()
        return dict(file=F, sig=sig)

    def erase(s):
        keep = {x: s.__dict__[x] for x in ("net", "name", "corrupt", "box", "me", "lie", "t", "id")}
        s.__dict__.clear()
        s.__dict__.update(keep, at="done")

    @stage("word")
    def drop(s, word):
        if s.keeps("drop erases"):
            s.erase()
        s.at = "done"

    @stage("reply")
    def open_load(s, reply):
        must(s.at == "after" and "H" in s.gd)
        body = s.hear(reply, "set", s.dg)
        s.need(open_once=getattr(s, "set", repr(body)) == repr(body))
        s.set = repr(body)
        return s.out("load piece", s.piece("load"), s.dg)

    def coin(s, pieces, count, hashes): return load_coin(s.net, s.dg, s.take_pieces(pieces, "load", s.grp["H"], count, hashes), s.L // s.old["com"]["k"])

    @stage("pieces")
    def load_row(s, pieces):
        must(s.at == "after" and hasattr(s, "F"))
        chi = s.coin(pieces, None, None)
        return s.out("row", dict(chi=chi, row={h: weigh(chi, s.F[h] - s.rho_pts[h]) for h in sorted(s.rho_pts)[:deg(s.old["com"]) + 1]}), s.dg)

    def loaded(s, m, chi):
        dg2 = H("dg2", s.dg, m["deltas"], m["delta"], chi, {j: x["body"]["row"] for j, x in m["rows"].items()})
        must(sorted(m["rows"]) == sorted(set(s.t["S"])) and all(len(x["body"]["row"]) == deg(s.old["com"]) + 1 for x in m["rows"].values()))
        must(s.corrupt or signed(s.net, s.t["leads"][s.t["lead"]], s.id, m["sig"], step="loaded", to=None, dig=dg2))
        return dg2

    @stage("pieces", "deltas", "delta", "rows", "sig")
    def watch(s, **m):
        must(s.at == "after" and hasattr(s, "set") and not hasattr(s, "said"))
        chi = s.coin(m["pieces"], None, None)
        s.need(open_once=s.set == repr((m["deltas"], m["delta"])))
        dg2, h = s.loaded(m, chi), s.me[1]
        for j, x in sorted(m["rows"].items()):
            must(s.corrupt or signed(s.net, key_of(s.t, s.old, ("old", j)), s.id, x, step="row", by=("old", j), to=None, dig=s.dg) and (x["body"]["chi"] == chi).all())
            point = s.mine["col"][j] + shift_at(s.mine["file"], h) - s.got["old", j]["rho"]
            if j in s.lie.get("accuse", ()) or s.keeps("row test") and not same(at(x["body"]["row"], h), weigh(chi, point)):
                s.said = "complaint"
                return s.out("complaint", dict(j=j, row=x, cell=s.mine["col"][j], salt=j != h and s.mine["salts"]["new", j][1], told=s.got["old", j], tsalt=s.salt("deal", ("old", j), s.me)), s.dg)
        s.said = dg2
        return s.out("loaded", None, dg2)

    @stage("pieces", "deltas", "delta", "rows", "sig", "sigs", "t?")
    def load(s, **m):
        must(s.at == "after" and s.me[0] == "new")
        o, w = s.old["com"], lam(s.t["S"])
        chi = s.coin(m["pieces"], "all_load_pieces", "load_piece_hash")
        dg2 = s.loaded(m, chi)
        s.need(weighted_slots=lambda: same(total([row_slots(x["body"]["row"], o) * w[j] for j, x in m["rows"].items()]), slot_sums(chi, m["delta"], o["k"])),
               all_watchers=lambda: all(p in m["sigs"] and signed(s.net, key_of(s.t, s.old, p), s.id, m["sigs"][p], step="loaded", by=p, to=None, dig=dg2) for p in s.grp["H"]))
        return s.keep(s.old["rho"], s.old["t"] if s.keeps("form t") or "t" not in m else m["t"], m["delta"][:NV] - opened_value(s.net, s.t, s.D["vals"], "new", "gamma")[:NV])

    @stage("t", "shift", "sigs")
    def serve(s, t, shift, sigs):
        """The store of a coordinator that the file names."""
        must(s.at == "after" and s.me[0] == "lead")
        rho = s.old["rho"] if s.old else s.pub
        name = fid(s.net, s.form_file(rho, t, shift))
        s.need(lead_store=len(set(signers(s.net, s.t["com"], name, sigs))) > s.t["com"]["f"])
        return s.keep(rho, t, shift)
