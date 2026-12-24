"""Four helpers for stored_forms_inputs.py: parties, honest runs and plays.

Piece i is held by all helpers but i. Pair keys and the seeds of a signer are named by pairs of helpers. The roles of a request give three pairs and three pieces,
which are laid under the numbers that the steps of the base read. Key generation is ideal. No party moves the key, and no signer holds dealt shares.
"""
import itertools

from _stored_forms_plays import *

PAIRS, MADE4 = tuple(itertools.combinations(range(4), 2)), []
mark = lambda k: flow(64, "print", k)
six = lambda seeds: tuple(mark(seeds[p]) for p in PAIRS)
peer = lambda p, i: p[0] + p[1] - i


def pairs_of(roles):
    D0, E1, E2 = roles
    return tuple(tuple(sorted(p)) for p in ((D0, E1), (D0, E2), (E1, E2)))


def pieces_of(roles): return (roles[2],), (roles[1],), (roles[0],) + tuple(sorted(set(range(4)) - set(roles)))


def formed(s, req, what, rule):
    """Pairs or pieces of the letters A, B, C. A copy in the plan is dropped while the rule is kept."""
    return dict(pairs=pairs_of, pieces=pieces_of)[what](req["roles"]) if s.keeps(rule) or what not in req else req[what]


def entry(seeds, roles, pairs=None):
    """The fingerprints of three pairs, under the numbers that the roles give."""
    got = {i: mark(seeds[p]) for i, p in zip(abc(roles), pairs or pairs_of(roles)) if p in seeds}
    return tuple(got.get(i) for i in range(4))


class Fourth(Keeper):
    def __init__(s, net, num, T, corrupt=False):
        super().__init__(net, num, T, corrupt)
        s.lasting = {p: net.pair("kem") for p in PAIRS if num in p}

    @step("run", "rho", "t", "pairs", "parts", "sown", "trio", "job")
    def take_up(s, pairs, parts, sown, **share):
        s.pairs, s.parts, s.sown = pairs, parts, sown
        return Helper.take_up.__wrapped__(s, move=False, pair={}, s1={}, **share)

    def save(s):
        x = super().save()[0] | dict(pairs=s.pairs, parts=s.parts, sown=s.sown, pair={}, s1={})
        return x, H("stored", s.disk, x)

    def echo(s, p, sender, *m): return H("echo", s.pairs[p], s.run, sender, peer(p, sender), p, m)

    @step("name", "od", "boxes", "sig")
    def take(s, name, od, boxes, sig):
        mine, keys = held(s.tries, name)
        if len(boxes) != 3:
            raise Refused("shape")
        s.need(link_of_a_reply=s.net.valid(s.record[name], sig, "reply", to(s.net, s.vk), od, boxes), reply_names_the_offer=od == mine)
        del s.tries[name]
        s.taken[name] = {p: xor(box, pad(s.net, s.net.decaps(keys[p][0], ct), mine, p)) for p, (ct, box) in zip(sorted(keys), boxes)}
        return {p: s.echo(p, s.num, "register", name, mark(k)) for p, k in s.taken[name].items()}

    @step("name", "echoes")
    def enter(s, name, echoes):
        seeds = held(s.taken, name)
        s.need(three_echoes=set(echoes) == set(seeds), echo=all(x == s.echo(p, peer(p, s.num), "register", name, mark(held(seeds, p))) for p, x in echoes.items()))
        s.list[name] = s.taken.pop(name)
        s.ever.add((name, s.record[name])), s.net.note(s.num, name)
        return True

    def view(s, req, role):
        N, pairs, pieces = abc(req["roles"]), formed(s, req, "pairs", "pairs from the roles"), formed(s, req, "pieces", "pieces from the roles")
        s.pair = {N[i]: held(s.pairs, pairs[i]) if s.net.keeps("pair keys apart from pieces") else held(s.sown, N[i]) for i in HOLD[role]}
        s.s1 = {N[i]: sum(held(s.parts, x) for x in pieces[i]) % Q for i in HOLD[role]}
        return {N[i]: pairs[i] for i in HOLD[role]}

    def check(s, req, *roles, kind=None):
        names = [j for j, _ in req["S"]]
        if kind or req["form"] not in ALL or len(req["roles"]) != 3 or not set(req["roles"]) <= set(range(4)) or s.num not in req["roles"] or req["roles"].index(s.num) not in roles:
            raise Refused("plan")
        numbers(s, req | dict(form="plain"), None)
        s.need(form_of_its_settings=req["form"] in s.forms, early_plan_at_a_helper=single(req), own_rho=req["rho"] == s.rho, own_t=same(req["t"], s.t), own_run=req["run"] == s.run,
               distinct_roles_at_a_helper=len(set(req["roles"])) == 3, T_names=len(names) >= s.T, rising_at_a_helper=rising(names), hash_of_d_at_a_helper=req["hd"] is None, own_stage=req["stage"] is None)
        role = req["roles"].index(s.num)
        mine = s.view(req, role)
        seeds = [{i: held(held(s.list, j), p) for i, p in mine.items()} for j in names]
        s.need(prints_at_a_helper=all(h[i] == mark(k[i]) for (_, h), k in zip(req["S"], seeds) for i in k))
        return seeds, role

    @step("rid", "body")
    def exchange(s, rid, body):
        w = held(s.work, rid)
        s.view(w["req"], w["role"])
        return Keeper.exchange.__wrapped__(s, rid=rid, body=body)


class Member(Holder):
    """A signer with six seeds, under their pairs. The numbers 0 to 3 hold the three seeds of the request in hand."""

    @step("offers")
    def reply(s, offers):
        if s.hello is None or len(offers) != 4:
            raise Refused("not held")
        got = [(i, x) for i, x in enumerate(offers) if x]
        if any(len(b[4]) != 3 for _, (b, _) in got):
            raise Refused("shape")
        s.need(four_offers=len(got) == 4, link_of_an_offer=all(s.net.valid(s.trio[i], sig, "offer", dear(s.net, s.vk), b) and b[1] == i for i, (b, sig) in got),
               offer_names_the_signer=all(b[2] == s.name for _, (b, _) in got), offer_names_the_try=all(b[3] == s.hello for _, (b, _) in got), one_run=len({b[0] for _, (b, _) in got}) == 1)
        s.seeds, s.hello, out = s.seeds or {p: s.fresh() for p in PAIRS}, None, {}
        for i, (b, _) in got:
            boxes = tuple((ct, xor(s.seeds[p], pad(s.net, ss, H(b), p))) for p, ek in zip([p for p in PAIRS if i in p], b[4], strict=True) for ct, ss in [s.net.encaps(ek, s.fresh())])
            out[i] = dict(od=H(b), boxes=boxes, sig=s.net.sign(s.sk, "reply", to(s.net, s.trio[i]), H(b), boxes))
        return out

    @step("d")
    def part(s, d):
        s.need(four_take_no_part=False)
        return Signer.part.__wrapped__(s, d=d)

    def view(s, req):
        s.seeds = {p: s.seeds[p] for p in PAIRS}
        s.seeds |= {i: held(s.seeds, p) for i, p in zip(abc(req["roles"]), pairs_of(req["roles"]))}

    def save(s):
        s.seeds = {p: s.seeds[p] for p in PAIRS}
        return super().save()

    def check(s, plan, kind=None):
        names = [j for j, _ in plan["S"]]
        if kind or plan["form"] not in ALL or s.name not in names or len(plan["roles"]) != 3 or not set(plan["roles"]) <= set(range(4)):
            raise Refused("plan")
        shaped(plan["t"], (6, 256)), numbers(s, plan | dict(form="plain"), None)
        s.need(no_part_at_a_signer=plan["hd"] is None, stage_at_a_signer=plan["stage"] is None, early_plan_at_a_signer=single(plan), distinct_roles_at_a_signer=len(set(plan["roles"])) == 3)
        s.view(plan)
        s.need(own_prints=(s.name, entry(s.seeds, plan["roles"])) in plan["S"], rising_at_a_signer=rising(names))

    @step("req", "verdicts", "shown")
    def accept(s, req, verdicts, shown):
        s.view(req)
        return Holder.accept.__wrapped__(s, req=req, verdicts=verdicts, shown=shown)

    def at(s, rid, a, form=None, steps=None):
        b, r = super().at(rid, a, form, steps)
        s.view(b["req"])
        return b, r

    @step("rid", "a", "appr")
    def first(s, rid, a, appr):
        (b, r), ap = s.at(rid, a), held(s.appr, appr)
        s.need(approval_names_the_key=ap["pk"] == b["pk"], approval_names_six_fingerprints=ap["prints"] == six(s.seeds), approval_ends=not ap["ended"], unused_attempt=r["step"] == 0,
               free_nonce=s.state(r)[0] == "free")
        if s.keeps("step 1 closes the others"):
            for o in (o for c in s.batch.values() for o in c["rec"] if o["n"] == r["n"] and o["step"]):
                o["step"] = 9
        r.update(step=1, ap=appr)
        if b["form"] == "early" and s.keeps("step 1 marks the nonce"):
            s.spend_it(b, r, rid, a)
        return s.sum(b, rid, "e", a) % 64 if b["form"] == "plain" else np.array([F(s.seeds[J], rid, "Re", a) for J in abc(b["req"]["roles"])])


class Reader4(Reader):
    @step("reports")
    def take(s, reports):
        s.need(four_reports=sorted(b[0] for b, _ in reports) == [0, 1, 2, 3], link_of_a_report=all(s.net.valid(s.trio[b[0]], sig, "report", b) for b, sig in reports),
               fresh_string=all(b[5] == s.asked for b, _ in reports), trio_in_a_report=all(b[6] == s.trio for b, _ in reports), job_in_a_report=all(b[7] == s.job for b, _ in reports),
               key_and_run=all(b[1:3] == reports[0][0][1:3] for b, _ in reports), least_T=min(b[3] for b, _ in reports) >= s.T,
               all_names=all({j for j, _ in b[4]} <= {j for j, _ in s.names} for b, _ in reports), keys_of_the_names=all(x in s.names or x[0] not in dict(s.names) for b, _ in reports for x in b[4]))
        return reports[0][0][1]


class Quad(Trio):
    """Four helpers on one key, of which bad is corrupt."""

    def __init__(g, net, T, good, evil, bad=None, key=KEY):
        g.net, g.T, g.bad, g.key, g.pk, g.S, g.old, g.n = net, T, bad, key, public(key.rho, key.t), {}, {}, 0
        g.H, r = [Fourth(net, i, T, i == bad) for i in range(4)], net.rng
        g.trio = tuple(h.vk for h in g.H)
        part, sown, pair, run = {i: r.integers(0, Q, (5, 256)) for i in range(3)}, {i: r.bytes(32) for i in range(4)}, {p: r.bytes(32) for p in PAIRS}, r.bytes(32)
        part[3] = (key.s1 - sum(part.values())) % Q
        for h in g.H:
            but = lambda x: {i: v for i, v in x.items() if i != h.num}
            h.take_up(run=run, rho=key.rho, t=key.t, pairs={p: k for p, k in pair.items() if h.num in p}, parts=but(part), sown=but(sown), trio=g.trio, job="made")
        for j in ["c%02d" % i for i in range(evil)] + ["h%02d" % i for i in range(good)]:
            g.join(j)

    def join(g, j, to=range(4), admit=True):
        """Admission and registration. Echoes reach the helpers in to only. Gives the helpers that list the new seeds."""
        p = g.S[j] = g.S.get(j) or Member(g.net, j, g.trio, j[0] == "c")
        [h.admit(name=j, vk=p.vk) for h in g.H if admit]
        hello = p.greet(trio=g.trio, replaces=False)
        got = p.reply(offers=[h.offer(name=j, hello=hello) for h in g.H]) or {}
        echoes = {i: g.H[i].take(name=j, **x) for i, x in got.items()}
        return [i for i in to if i in echoes and g.H[i].enter(name=j, echoes={q: echoes[peer(q, i)][q] for q in PAIRS if i in q and echoes.get(peer(q, i))})]

    def remove(g, j, at): g.removed = {(j, i) for i in at if g.H[i].remove(name=j)}

    def plan(g, names, nonces, roles=(0, 1, 2), form="plain", seeds=None, **more):
        S = tuple((j, entry((seeds or {}).get(j) or g.S[j].seeds, roles, more.get("pairs"))) for j in names)
        return dict(rho=g.key.rho, t=g.key.t, run=g.H[roles[0]].run, roles=roles, S=S, form=form, hd=None, stage=None,
                    new=1 + max([k for k in nonces if isinstance(k, int)], default=-1), plan=tuple((None, k) if isinstance(k, int) else k for k in nonces)) | more

    def approve(g, names, msg, pk=None): return {j: g.S[j].approve(ctx=b"", msg=msg, pk=pk or g.pk, prints=six(g.S[j].seeds)) for j in names}


class Try4(Try):
    def opened(t, seeds):
        """Are these the seeds of the piece whose pair lacks the corrupt helper? Where it is absent, this is C."""
        J = abc(t.req["roles"]).index(t.g.bad) if t.g.bad in t.req["roles"] else 2
        return seeds is not None and same(seeds[J, 0], sum(F(t.g.S[j].seeds[pairs_of(t.req["roles"])[J]], t.rid, "Rm", t.a) for j in t.names) % Q)


def until4(g, make, judge, tries=25):
    for _ in range(tries):
        B = make()
        if not B:
            return False
        if any(judge(Try4(g, B, a, b"m")) for a in range(len(B["req"]["plan"]))):
            return True
        if g.net.refused:
            return False


def alone(g, seeds, roles, form="late", pairs=None):
    """D answers alone. seeds holds what the adversary knows of each name. The first row then gives the piece that the corrupt helper lacks, at the place of B."""
    req = fresh_less(g.plan(sorted(seeds), [0], roles=roles, form=form, seeds=seeds, **(dict(pairs=pairs) if pairs else {})))
    got, pairs, mine = g.H[roles[0]].deal(req=req, olds={}), pairs or pairs_of(roles), g.H[g.bad].parts
    if not got or not all(p in k for k in seeds.values() for p in pairs[:2]):
        return False
    x = got[1]["s"] + sum(F(k[p], g.net.name(req), "s") for k in seeds.values() for p in pairs[:2])
    x = x * pow(2, -1, Q) if roles[1] == roles[2] else x - mine[roles[2]]
    return is_key(x + sum(mine.values()))


def repeated(net, D0, bad, form):
    """The corrupt helper stands at both places of an evaluator."""
    g = Quad(net, 2, 1, 1, bad)
    return alone(g, g.H[bad].list, (D0, bad, bad), form)


def told_pairs(net, D0, bad, E2, form):
    """The plan names the pair of D and the corrupt helper for both A and B."""
    g, p = Quad(net, 2, 1, 1, bad), tuple(sorted((D0, bad)))
    return alone(g, g.H[bad].list, (D0, bad, E2), form, (p, p, tuple(sorted((bad, E2)))))


def told_pieces(net, form):
    """The plan leaves the piece of the absent helper out of C. D is corrupt and holds this piece."""
    g = Quad(net, 2, 1, 1, 0)
    return until4(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form, pieces=((2,), (1,), (0,))), through)


def sown_keys(net, form, roles):
    """The absent helper is corrupt. It forms the values that pair keys give from the seeds of its pieces, and solves V for the masks."""
    bad = ({0, 1, 2, 3} - set(roles)).pop()
    g = Quad(net, 2, 1, 1, bad)

    def run(t):
        psi, low = t.start(g.approve(TWO, b"m")) and t.both(test=False)
        draw = lambda use, lo, hi: sum(stream(g.H[bad].sown[i], t.rid, t.a, use).integers(lo, hi, (6, 256)) for i in roles)
        V = low - t.A2(psi) + 16 * mul(t.c, KEY.t) - pg(KEY.rho, t.B["g"][t.n])
        z = (psi + t.B["g"][t.n] - centre(t.halve((16 * draw("m2", -9, 9) + draw("u2", 0, 16) - V) % Q))) // 8 - G
        return same(z % Q, (net.truth[t.rid, t.a, "y"] + mul(t.c, KEY.s1)) % Q) and not g.stock(t.rid, t.a, t.w1, t.c)
    return until4(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form, roles=roles), run, 4)


def stale(net, away, bad, E2):
    """The seeds of an honest signer are read. The removal misses one helper, and the signer registers again. The callers count it as new once three helpers list it,
    where the stricter rule waits for the removal at all four, and they admit a corrupt name."""
    g = Quad(net, 2, 1, 0, bad)
    old = {p: g.S["h00"].seeds[p] for p in PAIRS}
    [h.remove(name="h00") for h in g.H if h.num != away]
    if len(g.join("h00")) < 3:
        return False
    g.join("c00")
    return alone(g, dict(c00=g.S["c00"].seeds, h00=old), (away, bad, E2))


def freed(g, name):
    """A duty of the callers, outside the protocol: the place of a name is free once its removal is stored at all four helpers. Three is the count of the base."""
    gone = sum(j in g.removed for j in [(name, i) for i in range(4)])
    return gone == 4 or gone == 3 and not g.net.keeps("removal at all four")


def swapped(net, away, bad, E2, how):
    """A corrupt name gives its place to another. One helper still lists it, or it lists itself again by a try with no word of a caller."""
    g = Quad(net, 2, 1, 1, bad)
    g.remove("c00", [i for i in range(4) if how == "try" or i != away])
    if not freed(g, "c00"):
        return False
    g.join("c01")
    if how == "try":
        g.join("c00", admit=False)
    return alone(g, {j: g.S[j].seeds for j in PAIR}, (away, bad, E2))


def false_part(net, bad):
    """The coordinator hands out a part, on a key that has none. Only the plain form reads it."""
    g = Quad(net, 2, 1, 1, bad)
    d = net.rng.integers(0, Q, (5, 256))
    [g.S[j].part(d=d) for j in TWO]
    judge = lambda t: (x := t.upto(g.approve(TWO, b"m"))) is not None and Try4.opened(t, x) and not g.stock(t.rid, t.a, t.w1, t.c)
    return until(g, lambda: g.batch(TWO, [0, 1, 2, 3], form="plain"), 12, judge=judge)


def unseen(net, away, bad, E2, how):
    """The fourth helper holds a lower T, or lists one more name, and the key is read there. A reader then takes the key from three reports."""
    g = Quad(net, 2, 1, 1, bad)
    r = Reader4(net, g.trio, "made", 2, g.pairs())
    if how == "T":
        g.H[away].settings(T=1, forms=ALL)
    else:
        g.join("c01", to=(away,))
    read = alone(g, {j: g.S[j].seeds for j in (["c00"] if how == "T" else PAIR)}, (away, bad, E2))
    asked = r.ask()
    three = [h.report(asked=asked) for h in g.H if h.num != away]
    return read and any(r.take(reports=x) == g.pk for x in (three, three + three[:1]))


def other_approval(net, form):
    """An approval that was given for another registration signs."""
    g = Quad(net, 2, 1, 1, 2)
    ap = {j: g.S[j].approve(ctx=b"", msg=b"m", pk=g.pk, prints=six({p: net.rng.bytes(32) for p in PAIRS})) for j in TWO}
    return until4(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form, roles=(3, 0, 1)), lambda t: (x := t.run(ap)) is not None and g.verifies(t.finish(t.psi, x), b"m"))


def other_three(net, form):
    """A nonce is named under another dealer, which is corrupt. Both evaluators stay, so their tokens hold, on a rounding that no longer fits pieces A and B."""
    g = Quad(net, 2, 1, 1, 3)

    def make():
        B = g.batch(TWO, [0, 1, 2, 3], form=form)
        return g.batch(TWO, [(B["rid"], k) for k in range(4)], form=form, roles=(3, 1, 2))
    return until4(g, make, functools.partial(through, on="rounding"))


def bared4(net, roles, form):
    """A plan with a repeated role at an honest signer, and verdicts from the seeds that the corrupt helper holds."""
    g = Quad(net, 2, 1, 1, 1)
    h, seeds, shown, R = g.S["h00"], g.H[1].list["h00"], [np.zeros((6, 256), np.int64)], np.zeros((3, 11), np.int64)
    plan = g.plan(TWO, [0], roles=roles, form=form)
    f = h.open(plan=plan)
    if f is None:
        return False
    req = plan | dict(fresh=(f,) * 2, ev=(b"", b""))
    k = [seeds.get(p, bytes(32)) for p in pairs_of(roles)]
    return bool(h.accept(req=req, verdicts=tuple(verdict(net, k[i], k[2], net.name(req), i + 1, shown) for i in (0, 1)), shown=shown))


def signs4(net, T, form, orders, again=False):
    """Two signatures on each order of roles, under one key."""
    g = Quad(net, T, T + 1, 0)
    names = sorted(g.S)[1:]
    for roles in orders:
        MADE4.extend(bool(sign(g, names, b"m%d" % i, roles=roles) if form == "plain" else signed(g, names, b"m%d" % i, form, roles=roles)) for i in range(2))
        if again:
            [restart(p) for p in g.H + list(g.S.values())]
            g.free = {}
    return all(MADE4) and not net.refused


def relied4(net):
    """A reader takes the key from four reports, and a removed name registers again."""
    g = Quad(net, 2, 3, 0)
    r = Reader4(net, g.trio, "made", 2, g.pairs())
    [restart(h) for h in g.H], g.remove("h00", range(4))
    asked = r.ask()
    return r.take(reports=[h.report(asked=asked) for h in g.H]) == g.pk and freed(g, "h00") and len(g.join("h00")) == 4 and not net.refused


ORDERS, use = ((0, 1, 2), (3, 0, 1), (2, 3, 0), (1, 3, 2)), functools.partial
HONEST = [use(signs4, T=T, form=f, orders=ORDERS, again=a) for T, f, a in ((3, "late", False), (3, "none", True), (5, "three", False), (3, "early", False), (3, "plain", False))] + [relied4]
AT = ((3, 1, 0), (0, 2, 3))
late_join, free_place = [use(stale, away=a, bad=b, E2=e) for a, b, e in AT], lambda how: [use(swapped, away=a, bad=b, E2=e, how=how) for a, b, e in AT]
moved = [use(other_three, form=f) for f in ("late", "none", "three")]

TABLE = (
    ("distinct roles at a helper", "four, distinct roles at a helper: the key", [use(repeated, D0=d, bad=b, form=f) for d, b, f in ((0, 1, "late"), (3, 2, "early"), (2, 0, "plain"))]),
    ("pairs from the roles", "four, pairs from the roles: the key", [use(told_pairs, D0=d, bad=b, E2=e, form=f) for d, b, e, f in ((0, 1, 2, "none"), (3, 0, 1, "three"))]),
    ("pieces from the roles", "four, pieces from the roles: a false release", [use(told_pieces, form=f) for f in ("late", "early")]),
    ("pair keys apart from pieces", "four, pair keys apart from seeds of pieces: the response of a refused attempt", [use(sown_keys, form=f, roles=r) for f, r in zip(OURS, ORDERS)]),
    ("four offers, three echoes", "four offers and three echoes, with callers that count a name as new once three helpers list it: the key", late_join),
    ("removal at all four", "four, removal at all four: the key", free_place("three")), ("removal ends the admission", "four, a removal ends the admission: the key", free_place("try")),
    ("four take no part", "four, a signer takes no part, plain form: a false release", [use(false_part, bad=b) for b in (2, 0, 3)]),
    ("four reports", "four reports: a reader took a key that was read", [use(unseen, away=a, bad=b, E2=e, how=h) for (a, b, e), h in zip(AT, ("T", "names"))]),
    ("approval names six fingerprints", "four, an approval names the registration: a forgery", [use(other_approval, form=f) for f in ("none", "early")]),
    ("same pool at an evaluator, same pool at a signer", "four, a named nonce keeps its helpers: a release on a false rounding of the nonce", moved))

IDLE = (
    ("distinct roles at a signer", "four, distinct roles at a signer", [use(bared4, roles=r, form="early") for r in ((0, 1, 1), (1, 0, 1), (1, 1, 0))]),
    ("four offers", "four offers alone", late_join), ("three echoes", "three echoes alone", late_join),
    ("same pool at an evaluator", "four, the pool at an evaluator alone", moved), ("same pool at a signer", "four, the pool at a signer alone", moved))
