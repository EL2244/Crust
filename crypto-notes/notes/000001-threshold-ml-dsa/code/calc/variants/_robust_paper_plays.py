"""Plays on Tables A and B. Unless a play says otherwise there are four holders, holder 4 is corrupt, and the coordinator lies."""
import numpy as np

from _robust_paper_lead import *

NONE = [(4, dict(kid=0, tr=0, prof=0, origin=0))]      # in place of an empty list of reports
still = lambda stage, x, v, sent, reply: reply


def hold(at_, name, who):
    """Keeps the reply of one stage from some parties."""
    return lambda stage, x, v, sent, reply: {j: r for j, r in reply.items() if not (stage == at_ and getattr(x, "name", None) == name and j in who)}


def made(c, **more):
    """Runs key generation until the outputs are not void."""
    for _ in range(8):
        v = c.generate(**{"move": still} | more)
        if not v.void: return v


def holds(c, kid): return [j for j in c.honest() if kid in c.H[j].disk["keys"]]
def stolen(c, kid): return bool(holds(c, kid)) and c.n.learns(c.truth[kid][0])
def sources(v): return tuple(a for w in v.out["key"] for a, _ in w[1])
def opened(c, v, l): c.ask(l, "open", name=v.name); c.ask(l, "claim", name=v.name, ask="points", at=sources(v))
def taker(c, origin=None): return Taker(c.n, c.prof, origin or (c.prof["origin"], "own"))
def published(c, kid, reports, origin=None): return taker(c, origin).publish(rho=c.pub[kid]["rho"], t=c.pub[kid]["t"], reports=reports)


def forged(c, kid, j, rows, sk, who, fam=("all",), certs=()):
    """A summary on linear rows, signed under sk in the name of j, and the answers."""
    sm = H("sm", kid, j, fam, rows, (), ())
    return [c.ask(l, "answer", kid=kid, j=j, fam=fam, rows=rows, ins=(), parts=(), auth=c.n.sign(sk, kid, "summary", j, sm), certs=certs, attest=False) for l in who]


def torn(c, j, l):
    """A run fails beside the false points of l. Then l answers on the account of the honest j, whose true polynomial the others fix."""
    for _ in range(6):
        b = c.batch(c.all, move=still)
        for a in [] if b.void else c.passing(b)[:1]:
            v = c.drive(c.order(b"m", a, b.out["gates"][0], c.all), "start", still)
            ins, parts, sig = c.ask(j, "give", name=v.name, what=1); rows = statement(v, v.checks[0], j, v.sent[j], v.entries[1][j])[0]
            for h in c.honest(): h != j and c.ask(h, "answer", kid=c.kid, j=j, fam=("all",), rows=rows, ins=ins, parts=parts, auth=sig, certs=(), attest=False)
            true = account(("all",), j, H("st", c.kid, j, ("all",), rows), rows, ins, parts)
            c.n.show(c.H[j].point(c.su, true))      # this value is zero, as the account shows
            return c.n.learns(c.truth[c.kid][0])


def rogue(c, named, admit, who=None, **copy):
    """A corrupt dealer hands out seeds. It is the dealer that the callers name at this time, for another key, or a stranger."""
    d = Dealer(c.n, c.prof, True); k, out = d.seeds()
    for j in who or c.all:
        h = c.H[j]; was = h.dealer; h.dealer = d.vk if named else was
        su = h.take_seeds(**out[j] | copy)
        if admit and su: h.admit(d.vk, su)      # for the key of this dealer, or for key generation
        h.dealer = was
        if su is None: return
    return d, k, su


def unfit(c, who, **more):
    """These holders also sit in a list that is not fit, and now act under its profile. The list copies the ML-KEM keys, so their callers admit the set-up for it, while the adversary has its other keys for claims and links."""
    keys = {j: c.n.pair("sig") for j in c.all}; prof = c.prof | dict(claims=tuple(keys[j][1] for j in c.all)) | more
    for j in who: c.H[j].prof, c.H[j].sk = prof, keys[j][0]; c.H[j].admit("own", c.su)
    return prof, {j: k for j, (k, _) in keys.items() if j not in who or j in c.C}


def viewed(c, prof, req, replies):
    w, rest = View(prof, req, c.forms), list(replies); [w.take(rest.pop(0)) for stage, _ in w.stages if stage == "round"]
    return w


# ---- Table A
def false_claim_key(n):
    """A list with a false key at place 2 comes in a message, before the set-up, to the dealer and the holders. Holder 2 misses its own key there."""
    c = Lead(n, origin="dealer", setup=False); sk, vk = n.pair("sig")
    for x in (c.dealer, c.H[1], c.H[2], c.H[3]): x.offer(claims=tuple(vk if i == 1 else y for i, y in enumerate(c.prof["claims"])))
    c.H[4].prof = c.dealer.prof; k, out = c.dealer.seeds(); c.adopt([c.H[j].take_seeds(**out[j]) for j in c.all][3], k, origin=c.dealer.vk); c.deal()
    forged(c, c.kid, 2, [([], keyw(c.kid, 0))], sk, [1]); return stolen(c, c.kid)


def on_rogue(admit, then, origin="names"):
    def play(n):
        c = Lead(n, origin=origin, setup=False); x = rogue(c, True, admit)
        c.adopt(x[2], x[1], False); v = made(c)
        return bool(v and v.out) and then(c, v)
    return play


def rogue_published(c, v): c.spread(v); return bool(published(c, v.kid, c.reports(v.kid))) and stolen(c, v.kid)


def read_key(c): forged(c, c.kid, 4, [([], keyw(c.kid, 0))], c.H[4].sk, [1]); return stolen(c, c.kid)


def taken_back(n):
    """The seeds of another dealer are admitted, all report, the admission is taken back, and a run follows."""
    c = Lead(n, setup=False); x = rogue(c, True, True); c.adopt(x[2], x[1], False); c.settle()
    for j in c.honest(): c.H[j].admitted.clear()
    v = made(c); return bool(v and v.out) and stolen(c, v.kid)


def copied_setup(named, admit=False):
    """Other seeds reach holder 1 first. The dealer of another key copies the name of the true deal, or a stranger copies its salt."""
    def play(n):
        c = Lead(n, origin="dealer", setup=False); k, out = c.dealer.seeds(); su = c.H[4].take_seeds(**n.show(out[4]))
        rogue(c, named, admit, [1], **dict(name=su) if named else dict(salt=out[4]["salt"]))
        for j in (1, 2, 3): c.H[j].take_seeds(**out[j])
        c.adopt(su, k, origin=c.dealer.vk); c.deal(); return read_key(c)
    return play


def unadmitted(n):
    """The honest dealer is told to deal its key on seeds that another dealer dealt and no caller admits."""
    c = Lead(n, origin="dealer", setup=False); _, k, su = rogue(c, True, False); c.adopt(su, k, False); c.deal(); return read_key(c)


def own_list(n):
    c = Lead(n, origin="dealer", setup=False); k, out = c.dealer.seeds(); sk, vk = n.pair("sig")
    c.H[1].prof = c.prof | dict(claims=tuple(vk if i == 1 else x for i, x in enumerate(c.prof["claims"])))
    su = [c.H[j].take_seeds(**out[j]) for j in c.all][1]; c.adopt(su, k, origin=c.dealer.vk); key, out = c.dealer.key(su); n.show(out[4])
    kid = c.H[1].take_key(**out[1])
    if kid: forged(c, kid, 2, [([], keyw(kid, 0))], sk, [1])
    return n.learns(key[0])


def key_again(n):
    """The honest dealer's string comes twice."""
    c = Lead(n, origin="dealer"); c.H[1].take_key(**c.deal()[1]); return read_key(c) or not c.sign(b"m")


def planted(named):
    """False points reach holder 1 first, with all public fields of the true deal, from the dealer of another key or from a stranger."""
    def play(n):
        c = Lead(n, origin="dealer"); key, out = c.dealer.key(c.su); n.show(out[4]); h = c.H[1]; other = n.pair("sig")[1]
        if named: h.dealer = other; h.admit("own", c.su)
        h.take_key(**out[4] | dict(link=other, name=c.dealer.vk, points={k: Lin(7) for k in out[4]["points"]})); h.dealer = c.dealer.vk
        c.kid = [c.H[j].take_key(**out[j]) for j in c.all][1]; c.truth[c.kid], c.pub[c.kid] = key, dict(rho=out[4]["rho"], t=out[4]["t"])
        forged(c, c.kid, 4, [([], keyw(c.kid, 0))], c.H[4].sk, [1, 2]); return stolen(c, c.kid)
    return play


def other_origin(first):
    """A key of the other origin is stored, and is offered to a publisher."""
    def play(n):
        c = Lead(n, origin=first)
        if first == "dealer": v = made(c, lock=False); kid = v.out and v.kid
        else: c.deal(); kid = c.kid
        r = c.reports(kid) if kid else []
        return bool(r) and (n.learns(c.truth[kid][0]) or bool(published(c, kid, r, (c.dealer.vk, "own") if first == "dealer" else None)))
    return play


def two_deals(n):
    c = Lead(n, origin="dealer"); a, x = c.dealer.key(c.su); b, y = c.dealer.key(c.su, c.dealer.last); n.show([x[4], y[4]])
    return n.learns(a[0] - b[0])


def one_polynomial(n): c = Lead(n, origin="dealer"); c.deal(); return n.learns(c.truth[c.kid][0] - c.truth[c.kid][1])


def small_pieces(n, count=2816, q=8380417, p=1021):
    """A dealer forms the points of coefficients in [-4, 4], in two slots modulo q and p, from pieces. Holder 4 searches its three pieces among small ones."""
    d, rng = Party(n, "dealer"), n.rng; s = rng.integers(-4, 5, count)
    pts = lambda x, m: np.stack([(x @ [pow(u + a, -1, m) * (u - 4) % m for u in (1, 2, 3)] - 34) % m for a in (0, 1)], 1)      # the factors of the sets {u} at the point 4
    if d.keeps("uniform pieces"): xq, xp = rng.integers(0, q, (count, 3)), rng.integers(0, p, (count, 3))
    else:
        xq = xp = np.zeros((count, 3), np.int64)
        for i in range(count):
            while not 0 <= s[i] + 34 - (x := rng.integers(0, 16, 3)).sum() < 16: pass
            xq[i] = x
    seen = wire(dict(q=pts(xq, q), p=pts(xp, p))); grid = np.stack(np.meshgrid(*[np.arange(16)] * 3), -1).reshape(-1, 3); table, sure = {}, []
    for x, a, b in zip(grid, pts(grid, q), pts(grid, p)): table.setdefault((*a, *b), set()).add(x.sum())
    for i in range(count):
        left = {v for t in table.get((*seen["q"][i], *seen["p"][i]), ()) for v in range(-4, 5) if 0 <= v + 34 - t < 16}
        if len(left) == 1: sure.append(left.pop() == s[i])
    return len(sure) >= 3 and all(sure)


def early_reports(n):
    c = Lead(n, origin="base"); v = made(c, move=hold("reveal", "last", c.all))
    return bool(published(c, v.kid, [(j, r) for j in c.all if (r := c.ask(j, "report", kid=v.kid))] or NONE)) and not holds(c, v.kid)


def own_key(times_):
    def play(n):
        c = Lead(n); r = dict(kid=H("own"), tr=tr(5, (6, 7)), prof=H(c.prof), origin=("names", "own"), su=c.su, rho=5, t=(6, 7))
        return taker(c).publish(rho=5, t=(6, 7), reports=[(4, r)] * times_) == r["kid"]
    return play


def hostile_list(n):
    c, x = Lead(n), Lead(n, C=(3, 4)); v = x.key(); r = dict(x.reports(v.kid))
    return bool(taker(c).publish(rho=x.pub[v.kid]["rho"], t=x.pub[v.kid]["t"], reports=[(j, r[j]) for j in (1, 2)] + [(4, r[4] | dict(prof=H(c.prof)))])) and n.learns(x.truth[v.kid][0])


def base_on_few(n):
    c = Lead(n, origin="base"); v = made(c, move=hold("reveal", "last", [3])); ok = published(c, v.kid, c.reports(v.kid)); c.kid, c.named = v.kid, {4}
    return bool(ok) and len(holds(c, v.kid)) < 3 and not c.sign(b"m")


def false_t(order):
    """A new honest coordinator takes a key from reports, among them a false one of the cheater."""
    def play(n):
        c = Lead(n); v = c.key(); r = dict(c.reports(v.kid)); t = r[4]["t"]; r[4] = r[4] | dict(t=(t[0], t[1] ^ 1))
        if not (got := taker(c).take(reports=[(j, r[j]) for j in order])): return False
        c.pub[v.kid] = dict(rho=got["rho"], t=got["t"]); c.sign(b"m")
        return bool(c.named - {4})
    return play


# ---- Table B
def rho_runs(lists, cap=2):
    """Only the panel of rho goes on after Join, or a lone honest preparer, which then opens. A cap at each holder should admit under twice as many runs."""
    def play(n):
        c, shown = Lead(n, C=(1,), cap=cap), 0
        for Q in lists * 2 * cap:
            req = c.request("keygen", kid0(c.prof, c.su), Q); view = View(c.prof, req, c.forms); h = [j for j in Q if j != 1]
            if len(set(h)) == 1: c.H[1].lie = lambda name, x: -L(h[0], 1, Q) * c.H[1].S(c.su).form(view.tallyword(Box(name="join", g=view.name), h[0])[1][0][0], h[0]) if name == ("entry", "join") else x
            v = c.drive(req, move=lambda stage, x, v, sent, reply: {j: r for j, r in reply.items() if stage != "round" or j in Q[:2] or len(set(h)) == 1}, who=sorted(set(Q)), certs=())
            if len(set(h)) == 1 and c.ask(h[0], "open", name=v.name): c.ask(h[0], "claim", name=v.name, ask="points", at=(v.draw("rho")[1][0][0],))
            shown += n.learns(c.value(v.draw("rho")))
        return shown >= 2 * cap
    return play


def lone_open(n, cap=2):
    """Each honest holder in turn is the only one to join a run. It gets no root, opens and claims its point of rho."""
    c, shown = Lead(n, C=(1,), cap=cap), 0
    for h in (2, 3, 4) * cap:
        v = c.drive(c.request("keygen", kid0(c.prof, c.su), c.all), move=lambda *x: {}, who=(h,), certs=())
        if c.ask(h, "open", name=v.name): c.ask(h, "claim", name=v.name, ask="points", at=(v.draw("rho")[1][0][0],))
        shown += n.learns(c.value(v.draw("rho")))
    return shown >= 2 * cap


def listed_twice(n, runs=2000, Q=(1, 2, 4, 4)):
    """Holder 4 stands twice in the list, so three holders check with no fold. On the replies (3 * true - own point) / 2 the hidden part of the blind cancels between holders 1 and 2.
    The entry that cancels the rest reads the signs of the four candidates, which the cheater guesses. It gives up a run whose false squares have no root."""
    c = Lead(n, cap=runs); h = c.H[4]; S, val = h.S(c.su), n.val
    for _ in range(runs):
        at0 = {}      # the values at slot 1 that the cheater has seen or guessed
        mine = lambda w: val(h.point(c.su, w))
        pt = lambda w, j: w[0] + sum(k * at(j, {0: at0[a], 4: mine(W(a))}) for a, k in w[1])
        known = lambda w, j: val(S.form(w[1][0][0], j))      # the part of a point of j that the seeds of the cheater give

        def lie(name, x):
            if name[0] != "entry": return x
            v = h.live[H("name", req)].v; ck = Box(name="join", g=v.name, tested=[]) if name[1] == "join" else v.checks[-1]
            return Lin(-sum(L(j, 1, Q) * (known(v.tallyword(ck, j), j) + sum(known(b, j) * (sum(pt(p, j) * pt(q, j) for p, q in ps) + pt(lin, j)) for _, b, ps, lin in ck.tested)) for j in (1, 2)))

        def move(stage, x, v, sent, reply):
            if stage != "round": return reply
            v.as_told = dict(reply[1])
            for pl in [pl for pl in v.now if pl.kind == "sum"]:
                true, w = reply[1][pl.name], pl.prods[0][0] if pl.prods else pl.lin
                if pl.name != "t": at0[w[1][0][0]] = root(true) or 0 if pl.prods else true
                v.as_told[pl.name] = (3 * true - mine(w) ** (1 + len(pl.prods))) * inv(2) % P
            return {} if v.void else dict.fromkeys(reply, v.as_told)
        req = c.request("keygen", kid0(c.prof, c.su), Q); h.lie = lie; v = c.drive(req, move=move, who=(1, 2, 4), certs=()); v.kid = H("keyname", v.g)
        if 1 in v.ends and not v.r: return False      # the honest holders refuse the list
        if holds(c, v.kid):
            c.pub[v.kid] = dict(rho=v.out["rho"], t=divmod(v.out["t"], 8)); c.spread(v)
            return all(v.e[k] != val(c.value(v.places[k].lin)) for k in ("rho", "t")) and published(c, v.kid, c.reports(v.kid) or NONE) == v.kid


def no_root(n):
    c = Lead(n, C=(2,))
    c.H[2].lie = lambda name, x: x + 1 if name[0] == "square" else x
    return not c.key() or bool(c.ever - {2})


def second_profile(name, N=4, C=(4,), who=(1,), **more):
    """Under the profile of a list that is not fit, holder 1 is asked on the set-up of the fit list, under a name that the move gives."""
    def play(n):
        c = Lead(n, N, C); v = c.key(); prof, keys = unfit(c, who, **more)
        if (kid := name(c, v, prof, keys)): forged(c, kid, 2, [([], v.out["key"][0])], keys[2], [1])
        return stolen(c, v.kid)
    return play


def its_deal(c, v, prof, keys): d = Dealer(c.n, prof, True); c.H[1].dealer = d.vk; c.H[1].admit("own", c.su); return c.H[1].take_key(**d.key(c.su)[1][1])


def its_view(c, v, prof, keys):
    req = v.req | dict(kid=kid0(prof, c.su)); g = viewed(c, prof, req, v.replies).g
    return c.ask(1, "repair", req=req, replies=v.replies, sigs=[(j, c.n.sign(keys[j], req["kid"], "ready", j, g)) for j in (2, 3)])


def its_run(c, v, prof, keys): c.prof = prof; w = made(c, prep=(1, 3, 4)); return w and w.out and w.kid


def to_some(N, C, some, lost):
    """Beside an honest coordinator, cheaters report the set-up to some holders only, and then lie in key generation."""
    def play(n):
        c = Lead(n, N, C, cap=20)
        for j in C: c.H[j].lie = lambda name, x: (x if name[1] in (0, *some, *C) else None) if name[0] == "stored" else x + 1 if name == "t" else x
        v = c.key(); return not v if lost else bool(c.ever - set(C))
    return play


def no_seeds(N, C, out, how=""):
    """The set-up ended at some holders only, their callers drop it after the reports, or they do not admit it. The others make a key and report it, and the cheaters fall silent."""
    def play(n):
        c = Lead(n, N, C, setup=how != "again"); origin = None
        if how == "late": c.settle()
        if how == "again":      # the seeds are dealt, and their string comes again after the reports, which writes the set-up anew with no mark of B1'
            k, got = c.dealer.seeds(); c.adopt([c.H[j].take_seeds(**got[j]) for j in c.all][0], k, origin=c.dealer.vk); c.settle(); origin = "names", c.dealer.vk
            for j in out: c.H[j].take_seeds(**got[j])
        for j in out: c.H[j].admitted.clear() if how == "not admitted" else c.H[j].drop(c.su)
        for j in set(c.honest()) - set(out) if how == "unfit" else ():      # reports on the set-up come under the profile of a list that is not fit
            h = c.H[j]; was = h.prof, h.sk; prof, keys = unfit(c, [j])
            c.ask(j, "gather", su=c.su, words={l: (True, n.sign(k, "link", "stored", l, j, kid0(prof, c.su), True)) for l, k in keys.items()}); h.prof, h.sk = was
        v = made(c, prep=tuple(j for j in c.all if j not in out))
        if not v.out: return False
        c.spread(v); ok = published(c, v.kid, c.reports(v.kid) or NONE, origin); c.kid, c.named = v.kid, set(C)
        return bool(ok) and len(holds(c, v.kid)) <= 2 * c.f and not c.sign(b"m")
    return play


def held_back(origin, then=lambda c, v: None, prep=None):
    """Holder 1 gets no list of the last tally, and opens."""
    def play(n):
        c = Lead(n, origin=origin); v = made(c, prep=prep, move=hold("reveal", "last", [1])); opened(c, v, 1); then(c, v)
        return stolen(c, v.kid)
    return play


def after_lock(ask):
    def play(n):
        c = Lead(n); v = made(c); ask(c, v); return stolen(c, v.kid)
    return play


def other_wires(c, v):
    w = made(c, move=hold("reveal", "last", c.all)); c.ask(1, "open", name=w.name); c.ask(1, "claim", name=w.name, ask="points", at=sources(v))


def void_key(then):
    def play(n):
        c = Lead(n, cap=99)
        for _ in range(40):
            v = c.generate(move=still)
            if v.void: return bool(then(c, v)) and n.learns(c.truth[v.kid][2])
    return play


def void_published(c, v): c.spread(v); return published(c, v.kid, c.reports(v.kid) or NONE)


def false_view(sigs):
    """The adversary puts the public key of its own choice into the replies of a true run."""
    def play(n):
        c = Lead(n); v = made(c, prep=(1, 2, 4)); replies = v.replies[:2] + [dict(t=5)] + v.replies[3:]
        w = viewed(c, c.prof, v.req, replies)
        kid, own = H("keyname", w.g), c.H[4].sign(v.req["kid"], "ready", 4, w.g)
        for j in c.all: c.ask(j, "repair", req=v.req, replies=replies, sigs=sigs(c, v, own))
        return taker(c).publish(rho=v.out["rho"], t=(0, 5), reports=c.reports(kid) or NONE) == kid
    return play


def false_root(n):
    c = Lead(n); v = made(c, prep=(2, 3, 4)); sigs = c.spread(v, (2, 3, 4)); i = next(a[3] for a, _ in v.out["key"][0][1])
    first = v.replies[0] | {("square", i): v.replies[0]["square", i] * 4 % P}
    c.ask(1, "repair", req=v.req, replies=[first] + v.replies[1:], sigs=sigs, g=v.g); c.kid = v.kid
    return bool(c.H[1].disk["keys"].get(v.kid)) and torn(c, 2, 1)


def repaired(then, prep=(2, 3, 4), restart=()):
    def play(n):
        c = Lead(n); v = made(c, prep=prep); [c.H[j].restart() for j in restart]; c.spread(v); return then(c, v)
    return play


def reopened(l, restart=()):
    """The signed view reaches all, and l is asked to open: holder 1 was absent, and holder 2 prepared and may have restarted."""
    return repaired(lambda c, v: opened(c, v, l) or stolen(c, v.kid), restart=restart)


def resigned(c, v):
    """A repaired holder signs too, and its signature serves a further repair."""
    c.kid = v.kid; g = c.ask(1, "sign_ready", kid=v.kid); del c.H[3].disk["keys"][v.kid]
    c.ask(3, "repair", req=v.req, replies=v.replies, sigs=[(1, g), (4, c.ask(4, "sign_ready", kid=v.kid))]); c.spread(v)
    return c.n.learns(c.truth[v.kid][0]) or not c.sign(b"m")


def no_view(n):
    c = Lead(n); v = made(c, prep=(1, 2, 4)); c.spread(v, [4]); ok = published(c, v.kid, c.reports(v.kid))
    for h in c.H.values(): h.restart()
    return bool(ok) and len(holds(c, v.kid)) < 3 and all(c.ask(j, "show_view", kid=v.kid) is None for j in c.honest())


def other_form(origin):
    def play(n):
        c = Lead(n, origin=origin); v = made(c, prep=(1, 2, 4), lock=origin == "base", move=hold("reveal", "last", [1]))
        if not v.out: return False
        opened(c, v, 1); c.spread(v); r = c.reports(v.kid)
        c.kid, c.named = v.kid, {4}
        return stolen(c, v.kid) or bool(r and published(c, v.kid, r)) and not c.sign(b"m")
    return play


def disputed(c, v):
    """Holder 2 claims a false pad toward holder 1 in a dead batch, and the key dispute runs."""
    pl = v.places["square", 0]; spot = (pl.name, pl.g); c.H[2].lie = lambda name, x: {t: y + 1 for t, y in x.items()} if name[:2] == ("claim", "place") else x
    claims = {j: c.ask(j, "open", name=v.name) and c.ask(j, "claim", name=v.name, ask="place", at=spot) for j in (1, 2)}
    if None in claims.values(): return False
    try: c.keys(v, pl, spot, 1, 2, claims)
    except Event as e: return 1 in e.named


def false_pad(how, origin):
    """Beside an honest coordinator, holder 2 shifts a message and its claim on the pad toward holder 1. In the key dispute it signs the true pad, or sends a signature that fails."""
    def lie(name, x):
        if name[:2] == ("spot", how): return x + 5 if how == "value" else H(x)
        return x + 5 if name == ("square", 0) else x | {1: x[1] - 5} if name[:3] == ("claim", "place", ("square", 0)) else x
    def play(n):
        c = Lead(n, 4, (2,), origin, cap=20); c.H[2].lie = lie
        c.key() if origin == "names" else c.deal() and c.sign(b"m", 12)
        return bool(c.ever - {2})
    return play


def other_name(n):
    """A request of key generation names a stored key."""
    c = Lead(n, C=(2,)); c.key(); v = c.drive(c.request("keygen", c.kid, c.all), move=hold("reveal", "last", c.all), certs=()); return bool(v.out) and disputed(c, v)


def late_view(n):
    """All operators take back the admission at holder 1 after the reports, and the signed view reaches it."""
    c = Lead(n); c.settle(); c.H[1].admitted.clear(); v = made(c, prep=(2, 3, 4)); c.spread(v); c.kid = v.kid
    return stolen(c, v.kid) or not c.sign(b"m")


true_sigs = lambda c, v: [(j, c.ask(j, "sign_ready", kid=v.kid)) for j in v.P]
KEY, SUM, OWN, LOST, NAMED, RUNS = "the key", "a sum on keys", "a key of the adversary was published", "a published key cannot sign", "an honest holder was named or late", "rho showed in twice as many runs as the cap"
TABLE_A = [
    ("keys for claims from the caller", "A1", KEY, [false_claim_key] * 2), ("fresh bytes for a deal", "A3", SUM, [two_deals] * 2), ("sharings apart", "A3", SUM, [one_polynomial] * 2),
    ("uniform pieces", "A3", "coefficients of the key", [small_pieces] * 2), ("name of a dealt set-up, origin in an admission", "A5, (S1)", KEY, [copied_setup(True)] * 2), ("link of the dealer", "A5", KEY, [copied_setup(False)] * 2),
    ("seeds once", "A5", LOST, [no_seeds(4, (4,), (3,), "again"), no_seeds(7, (1, 2), (6, 7), "again")]), ("admitted for a deal", "A6", KEY, [unadmitted] * 2),
    ("keys for claims at a deal", "A6", KEY, [second_profile(its_deal, origin="dealer")] * 2), ("link of the key", "A7", KEY, [planted(False)] * 2), ("dealer in a dealt name", "A7", KEY, [planted(True)] * 2), ("report after the store", "A8", LOST, [early_reports] * 2),
    ("distinct reporters", "A9", OWN, [own_key(3)]), ("count of reports", "A9", OWN, [own_key(1)]), ("profile in reports", "A9", OWN, [hostile_list] * 2), ("origin in reports", "A9", OWN, [on_rogue(True, rogue_published)] * 2),
    ("count follows the profile", "A9", LOST, [base_on_few] * 2), ("reports on one key", "A10", NAMED, [false_t((4, 1))] * 2), ("all of t in reports", "A10", NAMED, [false_t((4, 1))] * 2), ("reports to a coordinator", "A10", NAMED, [false_t((4,))] * 2),
    ("admitted in the base", "(S1)", KEY, [on_rogue(False, lambda c, v: stolen(c, v.kid), "base")] * 2), ("stored profile in an answer", "section 2", KEY, [second_profile(lambda c, v, *_: v.kid), second_profile(lambda c, v, *_: v.kid, 7, (6, 7))]),
    ("Open needs a lock", "section 3", KEY, [held_back("base")] * 2), ("Open after Join", "section 3", RUNS, [lone_open] * 2),
    ("signatures in a key dispute", "section 3", NAMED, [false_pad("signature", x) for x in ("dealer", "names")]),
    ("a signed value is the claim", "section 3", NAMED, [false_pad("value", x) for x in ("dealer", "names")])]
TABLE_B = [
    ("admitted for a run", "B1", KEY, [taken_back] * 2), ("keys for claims before a run", "B1", LOST, [no_seeds(4, (4,), (3,), "unfit"), no_seeds(7, (1, 2), (6, 7), "unfit")]),
    ("keys for claims before a run, keys for claims at the store", "B1, section 1", KEY, [second_profile(its_run, who=(1, 3, 4))] * 2), ("admitted for a report", "B1'", LOST, [no_seeds(4, (4,), (3,), "not admitted"), no_seeds(7, (1, 2), (6, 7), "not admitted")]), ("reports on the set up", "B1", LOST, [no_seeds(4, (4,), (3,)), no_seeds(7, (1, 2), (6, 7))]), ("holders that keep the result", "B1", "no key, beside an honest coordinator", [to_some(4, (1,), (2, 3), True), to_some(7, (1, 2), (3, 4, 5), True)]),
    ("no drop after the report", "B1'", LOST, [no_seeds(4, (4,), (3,), "late"), no_seeds(7, (1, 2), (6, 7), "late")]), ("preparers keep the result", "B17", NAMED, [to_some(4, (1,), (2,), False)] * 2), ("name for kid", "B2", NAMED, [other_name] * 2), ("enough preparers", "B3", RUNS, [rho_runs([(1, 2), (1, 3), (1, 4)])]),
    ("each preparer once", "B3", "a key with false rho and t was published, on a guess of four signs", [listed_twice] * 2),
    ("count at Join", "B5", RUNS, [rho_runs([(1, 2, 3), (1, 3, 4)])]), ("cap on runs", "B5", RUNS, [rho_runs([(1, 2, 3)])]), ("run on", "B6", NAMED, [no_root] * 3),
    ("Open before the lock", "B7", KEY, [after_lock(lambda c, v: opened(c, v, 1))] * 2), ("claims after Open", "B7", KEY, [after_lock(lambda c, v: opened(c, v, 1))] * 2), ("own wires", "B7", KEY, [after_lock(other_wires)] * 2),
    ("signature on the summary", "B8", KEY, [after_lock(lambda c, v: forged(c, v.req["kid"], 2, [([], v.out["key"][0])], c.H[4].sk, [1]))] * 2),
    ("keys for claims of the set-up", "B8", KEY, [second_profile(lambda c, v, prof, keys: kid0(prof, c.su)), second_profile(lambda c, v, prof, keys: kid0(prof, c.su), 7, (6, 7))]), ("store at ready", "B9", KEY, [held_back("names")] * 2), ("void outputs", "B9", "honest holders stored a key with a known coefficient", [void_key(lambda c, v: holds(c, v.kid))] * 2),
    ("void outputs, void view", "B9, B12", "a key with a known coefficient was published", [void_key(void_published)] * 2),
    ("sign at ready", "B10", KEY, [held_back("names", lambda c, v: c.spread(v, (2, 3, 4)), (1, 2, 4))] * 2), ("keys for claims at a repair", "B11", KEY, [second_profile(its_view)] * 2), ("digest from the view", "B12", KEY, [false_root] * 2),
    ("signatures on the digest", "B13", OWN, [false_view(lambda c, v, own: true_sigs(c, v))] * 2), ("distinct signers", "B13", OWN, [false_view(lambda c, v, own: [(4, own)] * 2)] * 2), ("enough signers", "B13", OWN, [false_view(lambda c, v, own: [(4, own)])] * 2),
    ("a repair keeps no batch, Open after Join", "B14, section 3", KEY, [reopened(2, (2,))] * 2), ("report with the view", "B15", LOST, [no_view] * 2)]
IDLE_AB = [
    ("origin in the profile", "A6, B1", [other_origin("dealer"), other_origin("names")]), ("copies in a deal", "A4", [own_list]), ("key once", "A7", [key_again]),
    ("form from the profile", "B2", [other_form("names"), other_form("base")]), ("preparers in order", "B3", [rho_runs([(1, 3, 2), (1, 4, 3), (1, 4, 2)])]), ("signs for its own batch", "B10", [repaired(resigned)]), ("signers prepared", "B13", [repaired(resigned)]),
    ("admitted for a repair", "B11", [late_view]), ("repair once", "B14", [repaired(lambda c, v: c.spread(v) and (setattr(c, "kid", v.kid) or not c.sign(b"m")))]),
    ("keys for claims at the store", "section 1", [second_profile(its_run, who=(1, 3, 4))]), ("name of a dealt set-up", "A5", [copied_setup(True), copied_setup(True, True)]), ("origin in an admission", "(S1)", [copied_setup(True)]),
    ("void view", "B12", [void_key(void_published)]), ("a repair keeps no batch", "B14", [reopened(1), reopened(2, (2,)), reopened(2)])]
