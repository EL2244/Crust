"""Plays on Table C. Among seven, holders 1 and 2 are corrupt, and on (L5) a certificate names holder 1."""
from _robust_paper_plays import *


def group(n, lever, N=4, C=None, origin="dealer", cert=False):
    c = Lead(n, N, C or ((4,) if N == 4 else (1, 2)), origin, lever); c.deal() if origin == "dealer" else c.key()
    if lever == 5 or cert:
        rows = [([], W(const=1))]; a = c.H[c.C[0]].prove(c.kid, c.su, ("all",), rows); c.named = c.decide(c.kid, c.C[0], ("all",), rows, *a, True)
    return c


def stock(c, prep, mark=0, need=1, **more):
    """A batch with attempts that pass (mark 0) or are refused (mark 1)."""
    for _ in range(12):
        b = c.batch(prep, move=still, **more)
        if not b.out: return
        if not b.void and len(c.passing(b, mark)) >= need: return b


def signed(c, b, O, a=None, g=None, msg=b"m", move=still, **more): return c.drive(c.order(msg, a or c.passing(b)[0], g or b.out["gates"][0], O, **more), "start", move)
def key(c): return c.n.learns(c.truth[c.kid][0])
def stays(c): return not c.sign(b"m", 12) or bool(c.ever - set(c.C))
def liar(at_, change): return lambda name, x: change(x) if name == at_ else x
def bump(x): return {t: y + 1 for t, y in x.items()} if isinstance(x, dict) else x + 1


# ---- (L1)
def forged_tag(n):
    c = group(n, 1); rows = [([], keyw(c.kid, 0))]; sm = H("sm", c.kid, 2, ("all",), rows, (), ())
    tag = H("tag", c.H[4].S(c.su).kB(("all",), c.kid, (1, 2, 4)), c.kid, 2, 1, sm)
    c.ask(1, "answer", kid=c.kid, j=2, fam=("all",), rows=rows, ins=(), parts=(), auth=tag, certs=(), attest=False); return key(c)


def any_summary(n):
    c = group(n, 1); rows = [([], keyw(c.kid, 0))]; g = c.ask(2, "vouch", kid=c.kid, sm=H("sm", c.kid, 2, ("all",), rows, (), ()))
    c.ask(1, "answer", kid=c.kid, j=2, fam=("all",), rows=rows, ins=(), parts=(), auth=g, certs=(), attest=False); return key(c)


def false_tags(n):
    c = group(n, 1, 7); c.H[1].lie = liar("fetch", bump); c.H[2].lie = liar("tags", lambda t: t | {3: H(3), 4: H(4)}); return stays(c)


def few_values(n):
    c = group(n, 1, 7); c.H[1].lie = lambda name, x: x + 1 if name in ("fetch", "value") else x; c.H[2].lie = liar("value", lambda x: x + 2); return stays(c)


# ---- (L2)
def derived(N, Q, then):
    def play(n):
        c = group(n, 2, N); b = stock(c, Q, fam=("derived", c.kid, Q)); return bool(b) and then(c, b, Q)
    return play


def released(c, b, Q, **more): signed(c, b, Q, **more); return key(c)


def all_accounts(c, v, what, fam=None):
    fam = fam or masks(v.fam); x = Box(places=v.now, tested=[]) if what == "release" else next(y for y in v.checks if y.name == what)
    for j in [j for j in v.P if j not in c.C]:
        if (a := c.ask(j, "give", name=v.name, what=what)):
            rows = statement(v, x, j, v.sent[j], v.entries.get(what, {}).get(j))[0]
            for l in v.P: l != j and c.ask(l, "answer", kid=c.kid, j=j, fam=fam, rows=rows, ins=a[0], parts=a[1], auth=a[2], certs=tuple(c.certs), attest=False)


def on_live(j, fam):
    """A cheater signs a summary on a live nonce. A release of this nonce follows."""
    def then(c, b, Q):
        a = c.passing(b)[0]; forged(c, c.kid, j, [([], a["y"][0])], c.H[j].sk, [l for l in Q if l not in c.C], fam(c, b), tuple(c.certs))
        return c.n.learns(c.value(a["y"][0])) or released(c, b, Q)
    return then


def pieces(j, fam):
    """A cheater signs one summary for each set, on its piece of a live nonce."""
    def then(c, b, Q):
        a = c.passing(b)[0]; (_, x, label, i, _), _ = a["y"][1][1][0]
        for V in combinations(Q, c.f): forged(c, c.kid, j, [([], W(("set", x, label, i, V)))], c.H[j].sk, [l for l in Q if l not in c.C], fam(c, b))
        return released(c, b, Q) or c.n.learns(c.truth[c.kid][1])
    return then


def carried(lever, fam):
    """A part of lower degree enters a batch of full degree, whose runs release bare points."""
    def play(n):
        c = group(n, lever, cert=True); Q = (1, 2, 3)
        for _ in range(12):
            if not (a := stock(c, Q, need=0, fam=("low", (4,)))) or not (b := c.batch(Q, 1, still, fam=fam, carried=(a.out["parts"][0],))).out: return False
            if not b.void and c.passing(b): return released(c, b, Q)
    return play


def foreign_name(lever):
    """A cheater describes the labels of a live nonce in the family of a set that holds only itself."""
    def play(n):
        c = group(n, lever); b = stock(c, c.all); a = c.passing(b)[0]["y"][0][1][0][0]
        forged(c, c.kid, 4, [([], W(("src", ("low", (4,))) + a[2:]))], c.H[4].sk, [1, 2]); return released(c, b, c.all)
    return play


def two_families(n):
    """Each honest holder gives its account of one check twice, under two families that the coordinator names."""
    c = group(n, 5); b = stock(c, c.all, fam=("all",)); v = signed(c, b, c.all)
    for j in (1, 2, 3): [c.ask(j, "give", name=v.name, what=1, fam=fam) for fam in (("all",), ("low", (4,)))]
    return key(c)


def known_masks(n):
    """Holder 1 gives its account under the family of a set that holds an honest holder, whose seeds the cheater knows."""
    c = group(n, 5); b = stock(c, c.all, fam=("all",)); v = signed(c, b, c.all); c.ask(1, "give", name=v.name, what=1, fam=("low", (3,))); return key(c)


def alone(stage, x, v, sent, reply):
    """The adversary speaks for all others toward holder 1, and takes its entries to be zero."""
    s, rest = H("salt"), [j for j in v.P if j != 1]
    if stage == "round": v.as_told = reply[1] | {k: H("lock", v.name, k[1], s) if k[0] == "lock" else int(k != "mark") for k in reply[1] if k == "mark" or k[0] == "square" or k[0] == "lock" and k[1] != 1}
    return {1: v.as_told if stage == "round" else H("root", [sent[1]] + [H("commit", v.name, x.name, x.g, j, 0, s) for j in rest]) if stage == "commit" else dict.fromkeys(rest, (0, s)) if stage == "reveal" else reply[1] | dict.fromkeys(rest, s)}


def lone_list(n):
    """A request names the seeds derived for the list of holder 1 alone, of which it has none."""
    c = group(n, 2); Q = (1, 2, 3); b = c.drive(c.request("nonces", c.kid, Q, count=1, fam=("derived", c.kid, (1,))), move=alone, who=(1,), certs=())
    if b.out: c.drive(c.order(b"m", b.out["attempts"][0], b.out["gates"][0], Q, (1,)), "start", alone, (1,))
    return key(c)


def short_list(n):
    c = group(n, 2, 7); forged(c, c.kid, 1, [([], keyw(c.kid, 0))], c.H[1].sk, [3], ("derived", c.kid, (1, 3))); return key(c)


def old_and_new(lever):
    """An honest coordinator holds an attempt from before a name, and no gate for it."""
    def play(n):
        c = group(n, lever); named, c.named = c.named, set(); b = stock(c, c.all, fam=("all",)); c.stock, c.named = [c.passing(b)[0]], {4}
        return stays(c)
    return play


def old_part(lever):
    """An honest coordinator holds a free part of the same list, from before the family changed."""
    def play(n):
        c = group(n, lever); Q = (1, 2, 3); c.named = {4}; b = stock(c, Q, fam=("all",))
        try: c.batch(Q, carried=c.carry(b.out["parts"], Q))
        except Event as e: return bool(e.late | e.named)
    return play


def late_outside(n):
    c = group(n, 2); c.late, c.queue = {3}, [3]; c.event = lambda e: (c.named.update(e.named), c.ever.update(e.named | e.late)); c.H[4].lie = liar("fetch", bump)
    return not c.sign(b"m", 8) and not c.named


def mark_shows(c, b, k, pad):
    """With its pad or word taken off, the term of holder 1 is the square of a point, which gives the hidden mark."""
    pl = b.places["square", k]; e = (b.sent[1][pl.name] - pad) * inv(L(1, 1, pl.panel)) % P
    r, mine = root(b.e[pl.name]), c.n.val(c.H[4].point(c.su, pl.prods[0][0]))
    return [m for m in (0, 1) if at(1, {0: (1 - 2 * m) * r % P, 4: mine}) ** 2 % P == e] == [c.n.val(c.value(b.out["attempts"][k]["mark"]))]


def second_dispute(n):
    """Holders 2 and 3 each sit in a list that is not fit. Under it each is shown a dispute on a key of holder 1."""
    c = group(n, 0); b = stock(c, c.all); k = {}
    for h, l in ((3, 2), (2, 3)):
        keys = unfit(c, [h])[1]; one, two = [(x, n.sign(keys[j], c.kid, "claim", j, H("D", b.name, 0, (1, l)), x)) for x, j in enumerate((1, l))]
        c.ask(h, "keypoint", kid=c.kid, name=b.name, at=0, pair=(1, l), one=one, two=two); k[l] = c.J.atom(("kB", ("all",), c.kid, (1, l)), 0)
    return n.learns(*k.values()) and marks_show(c, b, {l: n.key(x) for l, x in k.items()})


def run_opens(n):
    """Check 1 of a run fails at all, and holder 1 is asked for claims as in a dead batch."""
    c = group(n, 0); b = stock(c, c.all); v = signed(c, b, c.all, move=lambda stage, x, v, sent, reply: dict.fromkeys(reply, {}) if stage == "reveal" else reply)
    c.ask(1, "claim", name=v.name, ask="points", at=(keyw(c.kid, 0)[1][0][0],)); return key(c)


def own_gate(n):
    """A request names one attempt also as its gate, so Low shows a wire of the nonce, and Release the key."""
    c = group(n, 0); b = stock(c, c.all); a = c.passing(b)[0]; return released(c, b, c.all, a=a, g=a)


def other_gate(n):
    """Another attempt stands as the gate, and is then asked for a run of its own."""
    c = group(n, 0); b = stock(c, c.all, need=2); a, z = c.passing(b); signed(c, b, c.all, a, z); c.H[4].items[z["addr"]]["state"] = "free"
    return released(c, b, c.all, a=z, msg=b"other")


def part_as_gate(n):
    """A request names a free part as its gate, so Low and Release show the part. A batch is then asked to carry it into an attempt, whose release would give the key."""
    c = group(n, 0)
    for _ in range(12):
        a = stock(c, c.all); p = a.out["parts"][0]; signed(c, a, c.all, g=p); c.H[4].items[p["addr"]]["state"] = "free"
        if not (b := c.batch(c.all, 1, still, carried=(p,))).out: return False
        if not b.void and c.passing(b): return released(c, b, c.all, msg=b"other")


def carried_twice(side):
    """A batch carries one part into two attempts. Their runs go side by side up to the list of check 2, which holder 1 gets in one run and holder 2 in the other. With side false the runs come in turn."""
    def play(n):
        c = group(n, 0)
        for _ in range(20):
            p = stock(c, c.all, need=0).out["parts"][0]; b = c.batch(c.all, 2, still, carried=(p, p))
            if not b.out: return False
            if b.void or len(c.passing(b)) < 2: continue
            run = lambda k, move=still: signed(c, b, c.all, b.out["attempts"][k], b.out["gates"][k], b"m%d" % k, move)

            def beside(stage, x, *rest):
                if stage == "reveal" and x.name == 2: run(1, hold("reveal", 2, (1, 3)))
                return hold("reveal", 2, (2, 3))(stage, x, *rest)
            run(0, beside) if side else (run(0), run(1))
            return key(c)
    return play


def other_setup(n):
    """Holder 3 joins a batch under the key on a second set-up, and signs its account of Join there. The others answer on the set-up of the key."""
    c = Lead(n, 4, (4,), "dealer", 5); c.deal(); was = c.su, c.J; su = c.setup(); c.su, c.J = was
    req = dict(kind="nonces", kid=c.kid, su=su, prep=(1, 2, 3), salts=(H(1), H(2), c.ask(3, "draw", kid=c.kid, su=su)), lock=True, fam=("all",), carried=(), count=1)
    if not c.ask(3, "join", req=req, certs=()): return False
    v = View(c.prof, req, c.forms); m = c.ask(3, "go", name=v.name, reply=H("root"))[1][0]; rows = entry_rows(v, Box(name="join", tested=[], g=v.name), 3, n.val(m))[0]
    named = c.decide(c.kid, 3, ("all",), rows, *c.ask(3, "give", name=v.name, what="join"), True); b = stock(c, (1, 2, 4), fam=("low", (3,)))
    return named == {3} and bool(b) and released(c, b, (1, 2, 4))


def marks_show(c, b, keys): return all(mark_shows(c, b, k, sum(c.n.val(c.n.x(keys[l], ("pad", pl.r, pl.g), pl.i)) for l in (2, 3))) for k in range(2) for pl in [b.places["square", k]])


# ---- (L3)
def join_word(n):
    c = group(n, 3); b = stock(c, (1, 2, 4), count=1); return mark_shows(c, b, 0, b.entries["join"][1])


def two_views(lever, steal):
    """Holders 2 and 3 get a view with a note of the adversary in place of that of holder 1, who opens. The adversary then speaks for holder 1."""
    def play(n):
        c = group(n, lever); s1 = H("note")
        for _ in range(8):
            st = {}

            def move(stage, x, v, sent, reply):
                if stage == "round" and v.r == 0:
                    v.as_told = reply[2] | {("lock", 1): H("lock", v.name, 1, s1)}
                    for r in (reply[1], H("root"), {}): c.ask(1, "go", name=v.name, reply=r)
                    c.ask(1, "open", name=v.name)
                    return {j: v.as_told for j in (2, 3, 4)}
                if getattr(x, "name", 0) == "last" and stage == "commit":
                    st["m"] = (steal(c, v, x) % P, H("salt")); top = H("root", [H("commit", v.name, "last", x.g, 1, *st["m"])] + [sent[j] for j in (2, 3, 4)])
                    return {j: top for j in sent}
                if getattr(x, "name", 0) == "last": return {j: sent | {1: st["m"]} for j in sent}
                return {j: sent | {1: s1} for j in sent} if stage == "lock" else reply
            b = c.batch(c.all, 1, move=move)
            if not b.void and c.passing(b): return released(c, b, (2, 3, 4))
    return play


def entry_of_one(c, v, x, pt, w): return L(1, 1, v.P) * w + sum(L(1, s, v.P) * pt(b) * (sum(pt(p) * pt(q) for p, q in ps) + pt(lin)) for s, b, ps, lin in x.tested)


def by_keys(c, v, x):
    got = c.ask(1, "claim", name=v.name, ask="keys", at=tuple(c.H[1].S(c.su).k)); b = dict(got[0] if got else {}) | {U: c.H[4].S(c.su).bkey(U, v.name) for U in c.H[4].S(c.su).k}
    g = c.ghost(1, v.fam, b); g.memo["all",] = list(c.H[4].S(c.su).family(("all",))); pt = lambda w: (w[0] + sum(k * c.n.val(g.atom(a, 1)) for a, k in w[1])) % P
    return entry_of_one(c, v, x, pt, pt(v.tallyword(x, 1)))


def by_claims(c, v, x):
    pts = c.ask(1, "claim", name=v.name, ask="points", at=tuple(Base.basic(None, Box(v=v)))); w = c.ask(1, "claim", name=v.name, ask="tally", at=x.g)
    return entry_of_one(c, v, x, lambda y: (y[0] + sum(k * c.n.val(pts[a]) for a, k in y[1])) % P, c.n.val(w or 0))


def unsent(n):
    c = group(n, 3, 4, (1,)); b = stock(c, c.all); v = c.batch(c.all, 1, move=hold("reveal", "last", c.all)); pl = v.places["square", 0]
    for j in (2, 3, 4): c.ask(j, "open", name=v.name); c.ask(j, "claim", name=v.name, ask="place", at=(pl.name, pl.g))
    return released(c, b, c.all)


# ---- (L4)
def false_pass(check, shift, lever=4, O=(1, 2, 3, 4)):
    """A false mark (check 1) or a false reply to Low (check 2), and sums that the adversary shifts so that all pass."""
    def play(n):
        c = group(n, lever); b = stock(c, c.all, int(check == 1)); a = c.passing(b, int(check == 1))[0]; st = {}

        def move(stage, x, v, sent, reply):
            if stage == "round" and (k := ("mark", "low")[check - 1]) in reply[4]: st["true"] = reply[4][k]; v.as_told = reply[4] | {k: 0 if check == 1 else (reply[4][k] + 2) % P}; return dict.fromkeys(reply, v.as_told)
            if stage == "verdict" and x.name == check: return {t: (r - shift(c, v, x, sent, t, r)) % P for t, r in reply.items() if len(sent) == len(O)}
            return reply
        v = signed(c, b, O, a, move=move, mode="verdict")
        return any(j != 4 for j in getattr(v, "release", ())) and n.learns(*map(c.value, v.z))
    return play


def toward(c, v, x, sent, t): m, pads = c.H[4].terms(c.H[4].live[v.name], x, 4); return sum(c.n.val(sent[j][4]) for j in v.P if j != 4) + c.n.val(m + c.H[4].signed(pads))
def one_blind(c, v, x, sent, t, r): return toward(c, v, x, sent, t)
def own_term(c, v, x, sent, t, r): return r + c.n.val(sent[t].get(t, 0))


def tested(v, x, j):
    """Check 2 tests bare points, which the coordinator has seen."""
    return sum(o * (v.sent[j][pl.name] - v.e[pl.name]) for o, pl in zip(coins(len(x.places), "rows", x.g, 2), x.places)) % P


def blind(c, v, x, t, j, term):
    """The value of a blind from one honest term and the point of the cheater."""
    h, B = c.H[4], c.H[4].live[v.name]
    return at(0, {j: term * inv(L(j, 1, v.P) * tested(v, x, j)) % P, 4: t * inv(L(4, 1, v.P) * tested(v, x, 4)) % P}) * at(0, {l: tested(v, x, l) for l in (1, 2)})


def same_pads(c, v, x, sent, t, r):
    if t == 4: return toward(c, v, x, sent, t)
    j, h, val = t % 3 + 1, c.H[4], c.n.val; B = h.live[v.name]; (a, pa), (b, pb) = h.terms(B, x, t), h.terms(B, x, 4)
    return toward(c, v, x, sent, t) + blind(c, v, x, val(a - b), j, val(sent[j][t] - sent[j][4]))


def shown_pads(c, v, x, sent, t, r):
    """Holder 2 is asked for its pads toward 1 and 3. A claim closes its run, and the other two go on."""
    if t == 4: return toward(c, v, x, sent, t)
    val, pads = c.n.val, t != 2 and c.ask(2, "claim", name=v.name, ask="verdict", at=t)
    return blind(c, v, x, val(c.H[4].terms(c.H[4].live[v.name], x, t)[0]), 2, val(sent[2][t] - c.H[2].signed(pads))) if pads else 0


def gate_twice(n):
    c = group(n, 4); b = stock(c, c.all, need=2); a, z = c.passing(b); g = b.out["gates"][0]
    v = signed(c, b, c.all, a, g, move=lambda stage, x, v, sent, reply: {j: reply[j] for j in (1, 4)} if stage == "verdict" else {} if "low" in sent[4] else reply)
    for j in (2, 3, 4): c.ask(j, "close", name=v.name)
    c.H[4].items[g["addr"]]["state"] = "free"; signed(c, b, (2, 3, 4), z, g, b"other")
    return n.learns(c.value(v.low))


def fails(change, N=4, silent=None):
    """A cheater shifts its terms of a Verdict, and may then fall silent at Low."""
    def lie(name, x):
        if name == silent: raise Refused("silent")
        return change(x) if name == ("verdict", 1) else x
    def play(n): c = group(n, 4, N); c.H[c.C[0]].lie = lie; return stays(c)
    return play


# ---- (L5)
def low(N, then, E=None, Q=None):
    def play(n):
        c = group(n, 5, N); O = Q or tuple(j for j in c.all if j != c.C[0]); b = stock(c, O, fam=("low", E or c.C[:1])); return bool(b) and then(c, b, O)
    return play


def after(ask):
    def then(c, b, O): v = signed(c, b, O); ask(c, v); return key(c)
    return then


def half_sum(n):
    """The certified holder 4 prepares and signs. It lacks the one seed of the family, so the weights of the others do not sum to one. The coordinator divides their sum by that of the weights."""
    c = group(n, 5); O, false = c.all, []
    if not (b := stock(c, O, fam=("low", (4,)))): return False
    a, lam = c.passing(b)[0], sum(L(j, 1, O) for j in (1, 2, 3)) % P

    def move(stage, x, v, sent, reply):
        if stage != "round": return reply
        if v.r: v.as_told = {pl.name: sum(n.val(sent[j][pl.name]) for j in (1, 2, 3)) * inv(lam) % P for pl in v.now}
        elif n.learns(*[c.value(w, s + 1) for s, w in enumerate(a["top"])]): v.as_told = {pl.name: tuple(n.val(c.value(w, s)) for s, w in zip(pl.sigma, pl.wires)) for pl in v.now}      # the view fixes the true tops
        else: return {}
        false.extend(pl.name for pl in v.now if pl.kind == "sum" and (v.as_told[pl.name] - sum(n.val(c.value(p)) * n.val(c.value(q)) for p, q in pl.prods) - n.val(c.value(sub(pl.lin, pl.mu)))) % P)
        return dict.fromkeys(reply, v.as_told)
    v = signed(c, b, O, a, move=move)
    return {"fetch", "low"} <= set(false) and {1, 2, 3} <= set(getattr(v, "release", ())) and n.learns(*[lam * c.value(y) + v.c * c.truth[c.kid][i] for i, y in enumerate(a["y"])])


def gate_shows(n):
    c = group(n, 5); Q = (1, 2, 3); b, g = stock(c, Q, fam=("all",)), stock(c, Q, fam=("low", (4,)))
    v = signed(c, b, Q, g=g.out["gates"][0], move=lambda stage, x, v, sent, reply: {} if stage == "round" and "low" in sent[1] else reply)
    return hasattr(v, "low") and n.learns(c.value(v.low))


def second_key(n):
    """A corrupt dealer of another key gives holder 3 points that are off, so a true certificate names it under that key. A summary there has E = {1, 3} and reads a live nonce of the first key."""
    c = group(n, 5, 7); Q = c.all[1:]; b = stock(c, Q, fam=("low", (1,))); d = Dealer(n, c.prof, True); _, out = d.key(c.su)
    out[3]["points"] = {k: x + 1 for k, x in out[3]["points"].items()}
    for j in c.all: c.H[j].dealer = d.vk; c.H[j].admit("own", c.su); other = c.H[j].take_key(**out[j])
    c.certs, c.named = [], set()
    for j, rows in ((1, [([], W(const=1))]), (2, [([], sub(keyw(other, 0), n.val(out[2]["points"][0, 1])))])):
        a = c.H[j].prove(other, c.su, ("all",), rows); sm = H("sm", other, j, ("all",), rows, *a[:2])
        got = {l: c.ask(l, "answer", kid=other, j=j, fam=("all",), rows=rows, ins=a[0], parts=a[1], auth=a[2], certs=(), attest=True) for l in c.all if l != j}
        c.certs.append((j, sm, a[2], tuple((l, n.val(x), g) for l, (x, g) in got.items())))
    forged(c, other, 2, [([], c.passing(b)[0]["y"][0])], c.H[2].sk, (4, 5, 6, 7), ("low", (1, 3)), tuple(c.certs)); return released(c, b, Q)


def under_kid0(n):
    c = group(n, 5, origin="names"); Q = (1, 2, 3); b = stock(c, Q, fam=("low", (4,)))
    forged(c, kid0(c.prof, c.su), 4, [([], c.passing(b)[0]["y"][0])], c.H[4].sk, Q); return released(c, b, Q)


def leaders(N):
    def play(n):
        c = group(n, 5, N)
        try: c.batch()
        except Event as e: return e.at == "no name"
    return play


def framed(n):
    c = group(n, 5, 7); fam, rows = ("low", (1, 3)), [([], W())]; sm = H("sm", c.kid, 2, fam, rows, (), ()); g = c.H[2].sign(c.kid, "summary", 2, sm)
    got = {l: c.ask(l, "answer", kid=c.kid, j=2, fam=fam, rows=rows, ins=(), parts=(), auth=g, certs=tuple(c.certs), attest=True) for l in (3, 4, 5, 6, 7)}
    return 3 in certificate(n, c.prof, c.kid, (2, sm, g, tuple((l, n.val(x[0]), x[1]) for l, x in got.items() if x)))


def early_top(c, b, O):
    a = c.passing(b)[0]; c.drive(c.order(b"m", a, b.out["gates"][0], O[:5], (2, 3, 4)), "start", lambda *x: {}, who=(2, 3, 4))
    return c.n.learns(*[c.value(w, s + 1) for s, w in enumerate(a["top"])], some=True)


# ---- (L6)
def live_keys(n):
    c = group(n, 6); b = stock(c, c.all); c.ask(1, "claim", name=b.name, ask="keys", at=tuple(c.H[1].S(c.su).k)); return released(c, b, c.all)


def lasting_pads(n):
    """The keys of pairs that a dead batch shows take the pads off a live one."""
    c = group(n, 6); b = stock(c, c.all); v = c.batch(c.all, 1, move=hold("reveal", "last", c.all)); c.ask(1, "open", name=v.name)
    last = c.ask(1, "claim", name=v.name, ask="keys", at=())[2]
    return bool(last) and marks_show(c, b, last)


def replayed_pads(n):
    """An honest coordinator plays a dead batch again."""
    c = group(n, 6); c.H[4].lie = liar(("entry", "last"), bump); c.sign(b"m", 6); return bool(c.ever - {4})


def old_keys(n):
    """A request names the batch keys of an opened batch."""
    c = group(n, 6); v = c.batch(c.all, 1, move=hold("reveal", "last", c.all)); c.ask(1, "open", name=v.name); c.ask(1, "claim", name=v.name, ask="keys", at=tuple(c.H[1].S(c.su).k))
    b = stock(c, c.all, fam=v.fam); return bool(b) and released(c, b, c.all)


def disputed_pad(n): c = group(n, 6, 4, (2,)); return disputed(c, c.batch(c.all, 1, move=hold("reveal", "last", c.all)))


def false_key(n):
    c = group(n, 6); c.H[4].lie = lambda name, x: bump(x) if name in ("keys", ("entry", "last")) else x; return stays(c)


PASS, der, alls = "a false reply passed, and z was released", lambda c, b: b.fam, lambda c, b: ("all",)
STALL, MARK = "no signature, and nobody was named", "the hidden mark of a ready attempt"
TABLE_C = [
    ("stored profile in a key dispute", "section 3", MARK, [second_dispute] * 2), ("kid fixes the set up", "section 1", KEY, [other_setup] * 2),
    ("nothing of a run opens", "section 4", KEY, [run_opens] * 2), ("a part is carried once", "the base", KEY, [carried_twice(True)] * 2), ("kinds of items, once in a run", "the base", KEY, [own_gate] * 2),
    ("tag under the key of the pair", "C1", KEY, [forged_tag] * 2), ("tag on the summary", "C2", KEY, [forged_tag] * 2), ("signs what it tagged", "C3", KEY, [any_summary] * 2),
    ("a failed tag is not late", "C4", NAMED, [false_tags]), ("2f + 1 values fit", "C4, C9", NAMED, [few_values]),
    ("all sets under a derived seed", "C5", KEY, [derived(4, (1, 2, 3), released)] * 2), ("list of a derived family", "C6", KEY, [lone_list] * 2), ("family of a carried part", "C17", KEY, [carried(5, ("all",))] * 2),
    ("one family in a run", "C7, C19", "the low part of an attempt that was not released", [gate_shows] * 2), ("family from memory", "C7, C19", KEY, [low(4, lambda c, b, O: released(c, b, O, fam=("all",)))] * 2),
    ("one family in a summary", "C8", KEY, [derived(4, (1, 2, 3), pieces(4, alls))] * 2), ("veil on derived seeds", "C8", KEY, [derived(7, (2, 3, 4, 5, 6, 7), pieces(2, der))]), ("prover in the list", "C8", KEY, [derived(4, (1, 2, 3), on_live(4, der))] * 2),
    ("names of the lever", "head of C", KEY, [foreign_name(x) for x in (0, 1, 3, 4)]), ("family from the lever", "head of C", KEY, [carried(6, ("batch",))] * 2),
    ("family of an account from memory", "C7'", KEY, [known_masks] * 2), ("list in a summary", "C8", KEY, [short_list] * 2), ("all seeds in key generation", "B8", KEY, [under_kid0] * 2), ("items of one family", "C9, C22", NAMED, [old_and_new(2), old_and_new(5), old_part(2), old_part(5)]),
    ("leaders with E", "C18", "a batch failed, and nobody was named", [leaders(4), leaders(7)]), ("no pads under batch keys, no point under batch keys", "C24", NAMED, [disputed_pad] * 2),
    ("derived seeds beside named holders", "C9", STALL, [late_outside] * 2), ("label of Join", "C10", MARK, [join_word] * 2), ("own digest", "C11", KEY, [two_views(3, by_claims)] * 2),
    ("blind for each target", "C13", PASS, [false_pass(1, one_blind)] * 2), ("target in the pads", "C13", PASS, [false_pass(2, same_pads)] * 2), ("own term stays", "C13", PASS, [false_pass(1, own_term)] * 2),
    ("gate at Verdict", "C13", "the low part of an attempt that was not released", [gate_twice] * 2),
    ("a failure names nobody", "C16", NAMED, [fails(lambda m: m | {1: m[1] + 1}), fails(lambda m: m | {1: m[1] + 1}, 4, "low"), fails(lambda m: m | {3: m[3] + 1}, 7, "low")]), ("back to tallies", "C16", STALL, [fails(bump)] * 2),
    ("certificates in a request", "C17", KEY, [low(4, released, (3,), (1, 2, 4))] * 2), ("preparers outside E", "C17", "false replies passed both checks, and a release followed", [half_sum] * 2),
    ("enough signers online", "C19", KEY, [low(4, lambda c, b, O: released(c, b, (1,)) or released(c, b, (2,)))] * 2), ("slots for the f of the key", "C19", "a sum on Top showed on f honest approvals", [low(7, early_top)]),
    ("words after the check", "C20", KEY, [low(4, released)] * 2), ("no point of z", "C20", KEY, [low(4, after(lambda c, v: c.ask(1, "zpoint", name=v.name)))] * 2),
    ("certificates in a summary, holder outside E", "C21", "a certificate named an honest holder", [framed]), ("family of E in descriptions", "C21", KEY, [low(7, on_live(2, alls)), second_key]), ("no certified prover", "C21", KEY, [low(4, on_live(4, der))] * 2),
    ("wider veil", "C21", KEY, [low(4, after(lambda c, v: all_accounts(c, v, "release")))] * 2), ("no word under a batch key", "C23", KEY, [two_views(6, by_keys)] * 2), ("batch keys under the own name", "C23", KEY, [old_keys] * 2),
    ("pads from batch keys", "C23", NAMED, [replayed_pads] * 2), ("pads from batch keys, only batch keys show", "C23, C24", MARK, [lasting_pads] * 2),
    ("keys of an opened batch", "C24", KEY, [live_keys] * 2), ("keys meet all hashes", "C25", NAMED, [false_key] * 2)]
IDLE_C = [
    ("list in a derived seed", "C5", [derived(4, (1, 2, 3), lambda c, b, Q: stock(c, (1, 2, 4), fam=("derived", c.kid, (1, 2, 4))) and released(c, b, Q))]),
    ("own places", "C11", [unsent]), ("mode from the lever", "C12", [false_pass(1, x, 0) for x in (one_blind, own_term)]), ("Verdict among all", "C12", [false_pass(1, x, 4, (1, 2, 4)) for x in (one_blind, own_term)]),
    ("family in st", "C7'", [two_families]), ("only batch keys show", "C24", [lasting_pads]), ("no pads under batch keys", "C24", [disputed_pad]), ("no point under batch keys", "C24", [disputed_pad]), ("certificates in a summary", "C21", [framed]), ("holder outside E", "C21", [framed]),
    ("no claim on a Verdict", "C15", [false_pass(2, shown_pads)] * 2), ("kinds of items", "the base", [part_as_gate, other_gate, own_gate]), ("once in a run", "the base", [own_gate])]
