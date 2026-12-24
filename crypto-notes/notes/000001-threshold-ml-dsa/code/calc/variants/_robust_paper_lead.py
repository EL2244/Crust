"""The coordinator. With no move it is honest, tests what it gets and raises an Event. With a move it lies and judges nothing."""
from _robust_paper_keys import *


class Event(Exception):
    def __init__(s, named=(), late=(), at=""): s.named, s.late, s.at = set(named), set(late), at


class Lead:
    def __init__(c, n, N=4, C=(4,), origin="names", lever=0, cap=9, setup=True):
        c.n, c.N, c.f, c.C, c.all = n, N, (N - 1) // 3, C, tuple(range(1, N + 1))
        c.H = {j: Holder(n, j, j in C) for j in c.all}
        c.prof = dict(N=N, f=c.f, claims=tuple(c.H[j].vk for j in c.all), origin=origin, lever=lever, cap=cap)
        c.dealer = Dealer(n, c.prof)
        for h in c.H.values(): h.caller(c.prof, c.dealer.vk)
        c.named, c.late, c.events, c.truth, c.pub, c.certs, c.tallies, c.stock, c.runs = set(), set(), [], {}, {}, [], False, [], 0
        c.queue, c.ever, c.under, c.on, c.kept = [], set(), [], [], None
        if setup: c.setup()

    def forms(c, rule): c.n.met.add(rule); return rule not in c.n.drop
    def ask(c, who, step_, /, **m): return c.n.show(getattr(c.H[who], step_)(**m))
    def active(c): return tuple(j for j in c.all if j not in c.named | c.late)
    def honest(c): return [j for j in c.all if j not in c.C]

    def setup(c, admit=True):
        k = {U: c.n.rng.bytes(32) for U in combinations(c.all, c.f)}; su = setup_name(c.prof, "own", c.n.rng.bytes(32))
        for j, h in c.H.items(): h.ideal_setup(su, {U: x for U, x in k.items() if j not in U})
        return c.adopt(su, k, admit)

    def adopt(c, su, k, admit=True, origin="own"):
        c.su, c.J = su, Seeds(c.n, 0, c.N, c.f, su, k, c.forms); c.n.tell(*[x for U, x in k.items() if set(c.C) - set(U)])
        for h in c.H.values() if admit else (): h.admit(origin, su)
        return su

    def value(c, w, s=1):
        """For the judge of a play and the ideal verifier: the value of a wire."""
        return lsum((k * (c.truth[a[1]][a[2]] if a[0] == "key" else c.J.atom(a, slot(s))) for a, k in w[1]), Lin(w[0]))

    def settle(c):
        """Reports on the set-up go from holder to holder, in two rounds. It gives the holders that say that they keep the result."""
        if c.prof["origin"] != "names": return set(c.all)
        if c.kept is None:
            for _ in range(2):
                words = {l: {j: x for j in c.all if (x := c.ask(j, "stored", su=c.su, to=l))} for l in c.all}
                for l in [l for l in c.all if not words[l].get(l, [0])[0]]: c.ask(l, "gather", su=c.su, words=words[l])
            c.kept = {j for j in c.all if (c.ask(j, "stored", su=c.su, to=0) or [0])[0]}
        return c.kept

    def request(c, kind, kid, prep, **more):
        if kind == "keygen": c.settle()
        salts = {j: c.ask(j, "draw", kid=kid, su=c.su) for j in set(prep)}; salts = tuple(salts[j] for j in prep)
        return dict(kind=kind, kid=kid, su=c.su, prep=prep, salts=salts, lock=True, fam=("all",), carried=()) | more

    def total(c, v, sent, panel=None):
        val, out = c.n.val, {}
        for pl in v.now:
            got = {j: sent[j][pl.name] for j in pl.panel if j in sent}
            if pl.kind == "note": out[pl.name] = got.get(pl.panel[0])
            elif pl.kind == "sum": out[pl.name] = sum(map(val, got.values())) % P
            elif pl.kind == "pack": out[pl.name] = tuple(at(slot(s), {j: val(x) for j, x in got.items()}) for s in pl.sigma)
            else: out[pl.name] = at(slot(1), {j: val(got[j]) for j in panel or list(got)[:c.f + 1]})
        return out

    def drive(c, req, first="join", move=None, who=None, **more):
        """Gives the public view, with the messages in v.sent, the entries in v.entries and the ends in v.ends."""
        n, v = c.n, View(c.prof, req, c.forms, c.pub.get(req["kid"])); v.sent, v.entries, v.ends = {j: {} for j in v.P}, {}, {}
        sent = {j: c.ask(j, first, req=req, **more) for j in who or v.P}

        def turn(stage, x, true):
            reply = {j: true[j] if stage == "verdict" else true for j in sent}
            if move: reply = move(stage, x, v, {j: m[1] for j, m in sent.items()}, reply)
            new = {j: c.ask(j, "go", name=v.name, reply=r) for j, r in reply.items()}
            sent.clear(); sent.update(new)

        def got(stage):
            for j, m in list(sent.items()):
                if m is None or m[0] == "over": v.ends[j] = m and m[1]; del sent[j]
            if not move and (miss := set(v.P) - set(sent)):
                if not (said := {j for j in miss if req.get("mode") == "verdict" and v.ends[j] == "check"}): raise Event(late=miss, at="silent at " + stage)
                c.tallies = c.forms("back to tallies")
                if miss - said or stage != "release" or len(sent) <= c.f: [c.ask(j, "close", name=v.name) for j in sent]; raise Event(late=miss - said if c.forms("a failure names nobody") else miss, at="Verdict")
            return {j: m[1] for j, m in sent.items()}

        for stage, x in v.stages:
            if stage == "close": continue
            m = got(stage)
            if not m: return v
            if stage in ("round", "release"):
                if not move and (odd := [j for j in m if set(m[j]) != {pl.name for pl in v.now if j in pl.panel}]): raise Event(odd, at="form")
                for j in m: v.sent[j].update({k: y if isinstance(y, bytes) else n.val(y) for k, y in m[j].items()})
                if stage == "release": v.release = m; return v
                true = c.total(v, m); turn(stage, None, true); v.take(getattr(v, "as_told", None) or true); v.as_told = None
            elif stage == "lock":
                if not move and (bad := [j for j in m if H("lock", v.name, j, m[j]) != v.e["lock", j]]): raise Event(bad, at="lock")
                turn(stage, None, m)
            elif req.get("mode") == "verdict" and x.name != "audit": turn("verdict", x, {t: sum(n.val(m[j][t]) for j in m if j != t) % P for t in v.P})
            else:
                turn("commit", x, H("root", [m.get(j) for j in v.P])); e = got("reveal"); v.entries[x.name] = {j: n.val(y[0]) for j, y in e.items()}
                if not move and (bad := [j for j in e if H("commit", v.name, x.name, x.g, j, n.val(e[j][0]), e[j][1]) != m[j]]): raise Event(bad, at="commit")
                turn("reveal", x, e)
                if not move and sum(v.entries[x.name].values()) % P: c.dispute(v, x); raise Event(at="no name")
        got("end") if move else None
        v.ends |= {j: m and m[1] for j, m in sent.items()}
        return v

    # ---- disputes
    def accounts(c, v, what, rows, attest=False):
        n, kid, fam, named = c.n, v.req["kid"], masks(v.fam), set()
        for j in rows:
            a = c.ask(j, "give", name=v.name, what=what[j] if isinstance(what, dict) else what)
            if a is None: raise Event(late=[j], at="no account")
            named |= c.decide(kid, j, fam, rows[j], *a, attest)
        if named: raise Event(named, at="account")

    def decide(c, kid, j, fam, rows, ins, parts, auth, attest=False):
        n, sm = c.n, H("sm", kid, j, fam, rows, ins, parts)
        for signed in (False, True)[not isinstance(auth, dict):]:
            if signed and isinstance(auth, dict): auth = c.ask(j, "vouch", kid=kid, sm=sm)
            if signed and not n.valid(c.prof["claims"][j - 1], auth, kid, "summary", j, sm): raise Event(late=[j], at="signature")
            who = [l for l in c.all if l != j and l not in c.named and (fam[0] != "derived" or l in fam[2])]
            got = {l: c.ask(l, "answer", kid=kid, j=j, fam=fam, rows=rows, ins=ins, parts=parts, auth=auth if signed else auth[l], certs=tuple(c.certs), attest=attest) for l in who}
            if not signed and not c.forms("a failed tag is not late"): c.event(Event(late={l for l in got if isinstance(got[l], str)}, at="tag"))
            got = {l: x for l, x in got.items() if x is not None and not isinstance(x, str)}
            found = fit(c.f, {l: n.val(x[0] if attest else x) for l, x in got.items()} | {j: 0}, 2 * c.f + 1 if c.forms("2f + 1 values fit") else c.f + 1)
            if found:
                if attest and j in found[1]: c.under.append(kid); c.certs.append((j, sm, auth, tuple((l, n.val(x), g) for l, (x, g) in sorted(got.items()))))
                return found[1]
        return set()

    def each(c, v, who, **m):
        got = {j: c.ask(j, "claim", name=v.name, **m) for j in who}
        if (miss := [j for j in got if got[j] is None]): raise Event(late=miss, at="claim")
        return got

    def dispute(c, v, x):
        n, val = c.n, c.n.val
        if v.run: return c.accounts(v, x.name, {j: statement(v, x, j, v.sent[j], v.entries[x.name][j])[0] for j in v.P}, c.prof["lever"] == 5 or c.attest)
        if x.name == "join": return c.accounts(v, "join", {j: entry_rows(v, x, j, v.entries["join"][j])[0] for j in v.P}, c.attest)
        if (miss := [j for j in v.P if not c.ask(j, "open", name=v.name)]): raise Event(late=miss, at="Open")
        on = lambda claims: c.accounts(v, {j: [y] for j, y in claims.items()}, {j: [([], sub(*y))] for j, y in claims.items()}, c.attest)
        w = {j: val(y) for j, y in c.each(v, v.P, ask="tally", at=x.g).items()}
        if sum(L(j, 1, v.P) * w[j] for j in w) % P: on({j: (v.tallyword(x, j), w[j]) for j in w})
        basic = sorted(Base.basic(None, Box(v=v)), key=repr); ghost = c.replay(v, on) if v.fam[0] == "batch" else None
        ask = tuple(a for a in basic if not ghost or a[1] != v.fam)
        pts = {j: {a: val(y) for a, y in m.items()} for j, m in c.each(v, v.P, ask="points", at=ask).items()}
        for a in ask:
            if not fit(c.f, {j: pts[j][a] for j in v.P}, len(v.P)): on({j: (W(a), pts[j][a]) for j in v.P})
        pt = lambda j, y: (y[0] + sum(k * (pts[j][a] if a in pts[j] else val(ghost.atom(a, j))) for a, k in y[1])) % P
        ev = lambda j, ps, lin: (sum(pt(j, a) * pt(j, b) for a, b in ps) + pt(j, lin)) % P
        for pl in [pl for pl in v.places.values() if pl.kind == "sum"]:
            rest = {j: (v.sent[j][pl.name] - ev(j, *v.form(pl, j))) % P for j in pl.panel}; spot = (pl.name, pl.g)
            if ghost: a = {j: {l: n.x(ghost.kB(v.fam, v.name, tuple(sorted((j, l)))), ("pad", pl.r, pl.g), pl.i) for l in pl.panel if l != j} for j in pl.panel}
            else: a = c.each(v, pl.panel, ask="place", at=spot)
            hid = {j: L(j, 1, pl.panel) * val(a[j]) % P if v.words else sum(val(y) if j < l else -val(y) for l, y in a[j].items()) % P for j in pl.panel}
            if (bad := [j for j in rest if (not v.words and set(a[j]) != set(pl.panel) - {j}) or rest[j] != hid[j]]): raise Event(bad, at="place")
            if v.words and sum(hid.values()) % P: on({j: (v.wordof(pl, j), val(a[j])) for j in pl.panel})
            for j, l in () if v.words else combinations(pl.panel, 2):
                if val(a[j][l]) != val(a[l][j]): c.keys(v, pl, spot, j, l, a)
        bad = [j for j in v.P if (v.entries[x.name][j] - L(j, 1, v.P) * w[j] - sum(L(j, s, v.P) * pt(j, b) * ev(j, ps, lin) for s, b, ps, lin in x.tested)) % P]
        if bad: raise Event(bad, at="entry")
    attest = False

    def keys(c, v, pl, spot, j, l, claims):
        n, kid, D = c.n, v.req["kid"], H("D", v.name, spot, (j, l)); one, two = c.ask(j, "spot", name=v.name, at=spot, peer=l), c.ask(l, "spot", name=v.name, at=spot, peer=j)
        both = (j, l, one), (l, j, two)
        if (miss := [h for h, _, y in both if y is None]): raise Event(late=miss, at="no signed claim")
        torn = [h for h, _, (x, g) in both if not n.valid(c.prof["claims"][h - 1], g, kid, "claim", h, D, x)] if c.forms("signatures in a key dispute") else []
        other = [h for h, p, (x, _) in both if x != n.val(claims[h][p])] if c.forms("a signed value is the claim") else []
        if torn + other: raise Event(torn + other, at="signed claim")
        got = {h: c.ask(h, "keypoint", kid=kid, name=v.name, at=spot, pair=(j, l), one=one, two=two) for h in c.all if h not in c.named}
        miss = [h for h in got if got[h] is None]
        if not (found := fit(c.f, {h: n.val(y) for h, y in got.items() if y is not None}, 2 * c.f + 1)): raise Event(late=miss, at="no name")
        pts, off = found
        true = n.val(n.x(H("element", at(0, pts)), ("pad", pl.r, pl.g), pl.i))
        raise Event(off | {h for h, y in ((j, one), (l, two)) if y[0] != true}, miss, at="key")

    def replay(c, v, on):
        """Each set has one sender of its batch key, and each preparer a hash of all its own."""
        n, sets = c.n, list(combinations(c.all, c.f)); by = lambda U: [j for j in v.P if j not in U][-1]
        got = {j: c.ask(j, "claim", name=v.name, ask="keys", at=tuple(U for U in sets if by(U) == j)) for j in v.P}
        if (miss := [j for j in got if got[j] is None]): raise Event(late=miss, at="keys")
        b = {U: got[by(U)][0][U] for U in sets}
        for j in v.P if c.forms("keys meet all hashes") else ():
            if got[j][1] != H("keys", v.name, j, sorted((U, n.val(x)) for U, x in b.items() if j not in U)):
                mine = c.ask(j, "claim", name=v.name, ask="keys", at=tuple(sets))[0]; U = next((U for U in mine if n.val(mine[U]) != n.val(b[U])), None)
                if U is None: raise Event([j], at="hash")
                on({l: (W(("bkey", v.name, U)), n.val(x) * phi(U, 1, l) % P) for l, x in ((j, mine[U]), (by(U), b[U]))})
        return c.ghost(0, v.fam, b)

    def ghost(c, j, fam, b):
        """The streams under batch keys that were shown, and no seed."""
        g = Seeds(c.n, j, c.N, c.f, c.su, {}, c.forms); g.memo[fam] = [(H("element", c.n.val(x)), U, U) for U, x in b.items()]
        return g

    # ---- tasks
    def event(c, e):
        """The queue of late holders keeps at most f less the named ones, and the oldest leaves first."""
        c.named |= e.named; c.events.append(e); c.ever |= e.named | e.late
        queue = [j for j in c.queue + sorted(c.late | e.late) if j not in c.named]; queue = list(dict.fromkeys(queue))
        c.queue = queue[max(0, len(queue) - max(0, c.f - len(c.named))):]; c.late = set(c.queue)

    def generate(c, prep=None, move=None, **more):
        """One run of key generation. It gives the view, with v.kid."""
        req = c.request("keygen", kid0(c.prof, c.su), prep or c.active(), **{"lock": c.prof["origin"] == "names"} | more); c.runs += 1
        v = c.drive(req, move=move, certs=()); v.kid = H("keyname", v.g)
        if v.out: c.truth[v.kid] = [c.value(w) for w in v.out["key"]]; c.pub[v.kid] = dict(rho=v.out["rho"], t=(v.out["t"] // 8, v.out["t"] % 8))
        return v

    def spread(c, v, who=None):
        sigs = [(j, g) for j in v.P if c.n.valid(c.prof["claims"][j - 1], g := c.ask(j, "sign_ready", kid=v.kid), v.req["kid"], "ready", j, v.g)][:c.f + 1]
        for j in who or [j for j in c.all if j not in c.named]: c.ask(j, "repair", req=v.req, replies=v.replies, sigs=sigs)
        return sigs

    def reports(c, kid, who=None): return [(j, r) for j in who or c.all if (r := c.ask(j, "report", kid=kid))]

    def key(c, tries=14, **more):
        """Runs until a key stands, and has all holders store it."""
        for _ in range(tries):
            ready = tuple(j for j in more.get("prep") or c.active() if j in c.settle() or not c.forms("preparers keep the result"))
            if len(ready) <= 2 * c.f: return
            try: v = c.generate(**more | dict(prep=ready))
            except Event as e: c.event(e); continue
            if not v.void:
                if v.req["lock"]: c.spread(v)
                c.kid = v.kid
                return v

    def deal(c):
        key, out = c.dealer.key(c.su); kid = next(filter(None, [c.ask(j, "take_key", **out[j]) if j in c.C else c.H[j].take_key(**out[j]) for j in c.all]), None)
        for j in c.C: c.n.show(out[j])
        c.kid, c.truth[kid], c.pub[kid] = kid, key, dict(rho=out[1]["rho"], t=out[1]["t"])
        return out

    def family(c, prep):
        lever, out = c.prof["lever"], set(c.all) - set(prep)
        if lever == 2 and out and (out <= c.named or not c.forms("derived seeds beside named holders")): return ("derived", c.kid, prep)
        if lever == 5 and (E := {x for y in c.certs for x in certificate(c.n, c.prof, c.kid, y)} & out): return ("low", tuple(sorted(E)))
        return ("batch",) if lever == 6 else ("all",)

    def batch(c, prep=None, count=2, move=None, **more):
        prep = prep or c.active()
        return c.drive(c.request("nonces", c.kid, prep, **dict(count=count, fam=c.family(prep)) | more), move=move, certs=tuple(c.certs))

    def order(c, msg, a, g, O, approve=None, **more):
        for j in approve or O: c.H[j].approved.add((c.kid, msg))
        mode = "verdict" if c.prof["lever"] == 4 and len(O) == c.N and not c.tallies else "tally"
        return dict(kind="signing", kid=c.kid, msg=msg, prep=O, attempt=a, gate=g, fam=masks(fam_of(a)), mode=mode) | more

    def passing(c, v, mark=0): return [a for a in v.out["attempts"] if c.n.val(c.value(a["mark"])) == mark]

    def release(c, v):
        """The ideal verifier takes z only if it is the nonce plus c times the key."""
        n, m = c.n, v.release; good = lambda z: all(x == n.val(c.value(w)) for x, w in zip(z, v.z))
        if good([c.total(v, m)["z", i] for i in range(2)]): return True
        x = Box(places=v.now, tested=[])
        try: c.accounts(v, "release", {j: statement(v, x, j, v.sent[j], None)[0] for j in m}, c.prof["lever"] == 5)
        except Event as e: c.event(e)
        left = [j for j in m if j not in c.named]
        return v.now[0].kind == "bare" and len(left) > c.f and good([c.total(v, m, left[:c.f + 1])["z", i] for i in range(2)])

    def carry(c, parts, prep): return tuple(x for x in parts if x["prep"] == prep and (c.prof["lever"] == 6 or fam_of(x) == c.family(prep) or not c.forms("items of one family")))

    def pick(c):
        """The oldest attempt that has a gate."""
        both = lambda a, g: tuple(j for j in c.active() if j in a["prep"] and j in g["prep"])
        return next(((a, g, both(a, g)) for a in c.stock for g in c.stock if "y" in a and "w" in g and len(both(a, g)) > 2 * c.f and (masks(fam_of(a)) == masks(fam_of(g)) or not c.forms("items of one family"))), None)

    def sign(c, msg, tries=24):
        for _ in range(tries):
            if len(c.active()) <= 2 * c.f: return False
            try:
                if not c.pick(): v = c.batch(); c.stock += [] if v.void else v.out["attempts"] + v.out["gates"]
                if not c.pick(): continue
                a, g, O = c.pick(); c.stock.remove(a); c.stock.remove(g); v = c.drive(c.order(msg, a, g, O), "start")
                if hasattr(v, "release") and c.release(v): c.on.append(v.fam); return True
            except Event as e: c.event(e)
        return False
