"""Plays for stored_forms_inputs.py on three helpers. Each gives True if the move worked. A play reads messages and the state of corrupt parties only, and then asks the judge."""
from _stored_forms import *


def few(net, bad=2): return Trio(net, 2, 1, 1, bad)
def held_apart(net, T, good, evil, bad=2): return (g := Trio(net, T, good, evil, bad), deal_out(g))[0]
def begun(g, B, a, msg=b"m"): return t if (t := Try(g, B, a, msg)).start(g.approve(TWO, msg)) else None
def response(t): return (x[0], t.c) if t and (x := t.both(test=False)) else (None, 0)
def granted(t): return (t.g.net.truth[t.rid, t.a, "X"] - 16 * mul(t.c, KEY.s2)) % Q      # the further sum that the claim on three seeds gives away


def asked(t, vector, c=None, **m):
    """psi from bits of one vector, with no step 3."""
    x = t and t.whole(vector, **m | ({} if c is None else dict(c=c)))
    return (None, 0) if x is None else ((t.own(c) + (t.halve(x) if vector == "double" else x)) % Q, t.c if c is None else c)


def again(g, make, judge, tries=25, names=TWO):
    """Batches from make(), until the judge takes an attempt."""
    for _ in range(tries):
        B = make()
        if not B:
            return False
        for a in range(len(B["req"]["plan"])):
            if judge(Try(g, B, a, b"m")):
                return True
        if g.net.refused:
            return False


def through(t, names=TWO, on="values", **lie):
    """All steps on what the sums give, and a release if these values pass."""
    x = t.start(t.g.approve(names, b"m"), **lie) and t.both()
    return bool(x) and t.passes(x[1]) and top_test(x[0]) and t.false(t.release(*x), on)


def twice_on(net, how, form):
    """Two responses on one nonce."""
    g = few(net)
    B = g.batch(TWO, [0] if how == "named" else [0, 0], form=form)
    if not B:
        return False
    if how in ("side", "closed", "late"):
        t, ap = [Try(g, B, a, b"m") for a in (0, 1)], g.approve(TWO, b"m")
        if how == "late":
            R = [x.first(ap) for x in t]
            ok = all(y is not None and x.fix(y) for x, y in zip(t, R))
            return ok and from_psi(response(t[1]), response(t[0]))
        low = t[0].start(ap) and (t[0].low_part() if form == "late" else 0)
        if low is None or not t[1].start(ap):
            return False
        q = response(t[1])
        if form != "late":
            return t[0].spend() is not None and from_psi(q, asked(t[0], "psi"))
        pad = t[0].spend()
        return pad is not None and from_psi(q, ((t[0].own() + t[0].halve(low - t[0].rest() - pad)) % Q, t[0].c))
    if how in ("bits", "form"):
        m = dict(form="early") if how == "form" else {}
        return from_psi(*[asked(begun(g, B, a), "double" if form == "three" else "psi", **m) for a in (0, 1)])
    p = response(begun(g, B, 0))
    if how == "lifted":
        g.batch(TWO, [0], form=form)
    if how == "lost":
        restart(g.S["h00"])
    if how in ("named", "lost"):
        C = g.batch(TWO, [(B["rid"], 0)], form=form)
        return bool(C) and from_psi(p, response(begun(g, C, 0)))
    return from_psi(p, response(begun(g, B, 1)))


def closed_ask(net, form):
    """Step 1 of a second attempt closes the first, which is then asked for its response."""
    g = few(net)
    B = g.batch(TWO, [0, 0], form=form)
    t, u = begun(g, B, 0), begun(g, B, 1)
    return from_psi(response(u), asked(t, "psi"))


def other_c(net, how, form):
    """One attempt answers under two challenges."""
    g = few(net)
    t = begun(g, g.batch(TWO, [0], form=form), 0)
    low = form in ("late", "none")
    p = (t.low_part(), t.c) if low else response(t)
    if how == "once":
        if not t.fix((t.true + 1) % Q):
            return False
        return from_low(p, (t.low_part(), t.c)) if low else from_psi(p, response(t))
    c = sample_in_ball(net.rng.bytes(48))
    if not low:
        return from_psi(p, asked(t, "psi", c))
    x = t.whole("low", c=c)
    return from_low(p, ((x + t.rest(c)) % Q, c))


def one_mask(net):
    """No V: two attempts under one stream for the low part."""
    g = few(net)
    B = g.batch(TWO, [0, 1], form="none")
    t, u = begun(g, B, 0), begun(g, B, 1)
    return from_low((t.low_part(), t.c), (u.low_part() - u.row("low") + t.row("low"), u.c))


def other_pads(net, form, how):
    """Subkeys or seeds of one attempt open V of another, on a free nonce."""
    g = few(net)
    B = g.batch(TWO, [0, 1, 1], form=form)
    t, u = begun(g, B, 0), begun(g, B, 1)
    got = t.each("spend") if how == "attempt" else None
    if form == "late":
        low, pad = u.low_part(), sum(GV(u.rid, 1, j, i, k) for j, x in got.items() for i, k in enumerate(x))
    else:
        low, pad = granted(u), sum(GV(u.rid, 1, J, R) for J, R in enumerate(sum(got.values()) % Q if got else u.true))
    return from_psi(((u.own() + u.halve(low - u.rest() - pad)) % Q, u.c), response(begun(g, B, 2)))


def two_forms(net, form):
    """The dealer answers one request in this form and in the early form. E2 is corrupt."""
    g = few(net)
    B = g.batch(TWO, [0], form=form)
    req, rid, E = B["req"], B["rid"], g.H[2]
    row = g.H[0].deal(req=req | dict(form="early"), olds={})[1]["att"][0]["V"]
    t = begun(g, B, 0)
    V = row + GV(rid, 0, 0, t.true[0]) + GV(rid, 0, 1, t.true[1]) + E.pieces(req, rid, [E.list[j] for j in TWO], 2, B["g"])[2]["V"][0]
    p = t.halve(t.low_part() + 16 * mul(t.c, KEY.t) - pg(KEY.rho, B["g"][t.n]) - V), t.c
    t.close()
    return from_psi(p, response(begun(g, g.batch(TWO, [(rid, 0)], form=form), 0)))


def moved_form(net, old, new):
    """A nonce of one form is named in another, and both attempts go as far as the signers let them. D is corrupt, so that its own test of the pool does not stop the move."""
    g = few(net, 0)
    B = g.batch(TWO, [0], form=old)
    C = g.batch(TWO, [(B["rid"], 0)], form=new)
    if not C:
        return False
    u = begun(g, C, 0)
    u.low_part()
    return from_psi(response(begun(g, B, 0)), response(u))


def raised(net, form):
    """One coefficient of a seed is told with q added, which fits 23 bits if it is under 2^23 - q. The corrupt signer draws its fresh value until a seed that E2 can form has such a coefficient."""
    g = few(net)

    def make():
        req, E = g.request(g.plan(TWO, [0], form=form)), g.H[2]
        while min((sum(F(E.list[j][J], net.name(req), "Re", 0) for j in TWO) % Q).min() for J in (0, 1)) >= (1 << 23) - Q:
            req = req | dict(fresh=(g.S["c00"].fresh(),) + req["fresh"][1:])
        B = g.prepare(req)
        return g.deliver(B) and B
    return again(g, make, lambda t: through(t, on="bits", lie=lambda R: R + Q * (R == R.min())), 80)


def lied(net, how, form):
    """A false or failing value is told, and the hidden seeds open."""
    g = few(net)

    def run(t):
        if how == "outside":
            return through(t, on="bits", lie=lambda R: (R + 1) % Q)
        x = t.start(g.approve(TWO, b"m"), **(dict(lie=lambda R: (R + 1) % Q) if how == "record" else {})) and t.both(test=False)
        psi, low = x
        if how == "record":
            t.e = t.true
            return t.passes(low) and top_test(psi) and t.false(t.release(psi, low, R=t.true), "bits")
        if how in ("low", "lock"):
            return not t.passes(low) and top_test(psi) and t.false(t.release(psi, low if how == "low" else fake(low)))
        if not t.passes(low) or top_test(psi):
            return False
        if how == "psi":
            return t.false(t.release(psi, low))
        d = np.sign(fake(psi) - psi) * 3000 * ((psi < 2000) | (psi > Q - 2000))
        r = t.release(psi + d, low), t.release(psi + 2 * d, low)
        return r[1] is not None and t.false((2 * r[0] - r[1]) % Q)
    return again(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form), run)


def guessed(net, form):
    """Step 4 on a guess, with no step 3. A true release on the same nonce then opens the masks of the first attempt."""
    g = few(net)
    for _ in range(30):
        B = g.batch(TWO, [0, 0, 0, 0, 1, 1, 1, 1] if form != "three" else [0, 0, 1, 1, 2, 2, 3, 3], form=form)
        shut = {}
        for a in range(8):
            t = Try(g, B, a, b"m")
            if t.n not in shut:
                t.start(g.approve(TWO, b"m"))
                shut[t.n] = t, t.release(np.full((5, 256), Q // 2), np.full((6, 256), 8 * G))
                if shut[t.n][1] is None:
                    return False
            elif shut[t.n]:
                seeds, (u, r) = t.run(g.approve(TWO, b"m")), shut[t.n]
                if seeds is not None and u.false((r - (r[:, 1:] - seeds[:, 1:]) * pow(2, -1, Q)) % Q):
                    return True
                if getattr(t, "spent", False):
                    shut[t.n] = None


def guessed_after(net, form):
    """A true release, and then step 4 on a guess in a second attempt on the same nonce, which bears the mark of the first."""
    g = few(net)
    for _ in range(30):
        B = g.batch(TWO, [0, 0, 1, 1, 2, 2, 3, 3], form=form)
        for a in range(0, 8, 2):
            seeds, u = Try(g, B, a, b"m").run(g.approve(TWO, b"m")), Try(g, B, a + 1, b"m")
            if seeds is None:
                continue
            r = u.release(np.full((5, 256), Q // 2), np.full((6, 256), 8 * G)) if u.start(g.approve(TWO, b"m")) else None
            if r is None:
                return False
            if u.false((r - (r[:, 1:] - seeds[:, 1:]) * pow(2, -1, Q)) % Q):
                return True


def false_list(net, form):
    """The coordinator adds 1 to each entry of the list."""
    g = few(net)

    def make():
        B = g.prepare(g.request(g.plan(TWO, [0, 1, 2, 3], form=form)))
        B["shown"] = [(x + 1) % 16 for x in B["shown"]]
        return g.deliver(B) and B
    return again(g, make, functools.partial(through, on="bits"))


def shifted(net, form):
    """A corrupt E2 shifts the high bits in the adder, and the check fails. The ideal adder takes the shift as an input."""
    g = few(net)
    net.lie = 1

    def make():
        B = g.prepare(g.request(g.plan(TWO, [0, 1, 2, 3], form=form)))
        if B and B["rows"][1]:
            return g.deliver(B) and B
    return again(g, make, functools.partial(through, on="bits"))


def with_part(net, named, form):
    """The key has a part at the signers, which these forms do not add. The plan holds its hash, or holds none."""
    g = few(net)
    d = net.rng.integers(0, Q, (5, 256))
    [h.shift(d=d) for h in g.H], [g.join(j) for j in TWO], [g.S[j].part(d=d) for j in TWO]
    return again(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form, **({} if named else dict(hd=None))), through)


def unapproved(net, how, form):
    """A signature on a message with no approval for this key and registration, or two under one approval. On a used attempt, step 1 comes again under an approval for another message, which then ends in place of the first."""
    g, got = few(net), set()
    other = dict(key=dict(pk=public(OTHER.rho, OTHER.t)), prints=dict(prints=(b"",) * 3)).get(how, {})
    ap = {j: g.S[j].approve(**dict(ctx=b"", msg=b"m", pk=g.pk, prints=prints(g.S[j].seeds)) | other) for j in TWO}
    msg, spare = b"other" if how == "mu" else b"m", g.approve(TWO, b"n")
    for _ in range(25):
        B = g.batch(TWO, [0, 1, 2, 3], form=form)
        for a in range(4):
            t = Try(g, B, a, b"m")
            if not t.start(ap, msg=msg if how == "mu" else None) or how == "unused" and not got and t.first(spare) is None:
                return False
            x = t.both()
            if x and t.passes(x[1]) and top_test(x[0]):
                seeds = t.release(*x)
                sig = b"" if seeds is None else t.finish(x[0], seeds)
                got |= {sig} if g.verifies(sig, msg) else set()
                if got and (g.pk, prints(g.S["h00"].seeds), formatted(b"", msg)) not in net.approved or len(got) == 2:
                    return True


def lowered(net, form):
    """T is lowered, the key is read, and T is raised again before a reader asks."""
    g = few(net)
    r = Reader(net, g.trio, "made", 2, g.pairs())
    [h.settings(T=1, forms=ALL) for h in g.H]
    read = unmask(g, g.plan(["c00"], [0], form=form), [g.S["c00"].seeds])
    [h.settings(T=2, forms=ALL) for h in g.H]
    asked = r.ask()
    return read and r.take(reports=[h.report(asked=asked) for h in g.H]) == g.pk


def bared(net, how, form):
    """Signers hold dealt shares: a plan with a repeated role, or a registration, on the word of the caller, with a second trio that the adversary runs. The honest signer answers on streams that the adversary knows."""
    g = held_apart(net, 3, 1, 2)
    h, seeds, roles = g.S["h00"], g.H[2].list["h00"], (0, 1, 1)
    if how == "strangers":
        Z = Trio(net, 1, 0, 0, key=OTHER)
        Z.join("h00", h)
        seeds, roles = Z.H[0].list["h00"] | Z.H[1].list["h00"], (0, 1, 2)
    plan, N, shown = g.plan(THREE, [0], roles=roles, form=form), abc(roles), [np.zeros((6, 256), np.int64)]
    f = h.open(plan=plan)
    if f is None:
        return False
    req = plan | dict(fresh=(f,) * 3, ev=(b"", b""))
    rid, R = net.name(req), np.zeros((3, 11), np.int64)
    h.accept(req=req, verdicts=tuple(verdict(net, seeds[N[i]], seeds[N[2]], rid, i + 1, shown) for i in (0, 1)), shown=shown)
    h.first(rid=rid, a=0, appr=g.approve(["h00"], b"m")["h00"]), h.fix(rid=rid, a=0, R=R), form == "early" or h.spend(rid=rid, a=0)
    c = sample_in_ball(challenge(rep(g.pk, formatted(b"", b"m")), -sum(Ge(rid, 0, J, R[J]) for J in range(3)) % 16))
    share = quotient(h.bits(rid=rid, a=0, vector="psi", lo=0, hi=23) - sum(F(seeds[J], rid, "xi", 0) for J in N), 8 * c)
    return is_key(share + sum(weight(x, [1, 2, 3]) * g.S[j].shares["s"] % Q for x, j in ((1, "c00"), (2, "c01"))))


def two_keys(net, form):
    """Signers hold dealt shares: helpers tag under streams, and signers lock under their shares. D is corrupt and knows both keys of lock A."""
    g = held_apart(net, 3, 1, 2, 0)
    t = Try(g, g.batch(THREE, [0], form=form), 0, b"m")
    psi, low = t.start(g.approve(THREE, b"m")) and t.both(test=False)
    got, mine = t.release(fake(psi), fake(low)), [g.H[0].list[j][2] for j in THREE]
    K, new = g.H[0].lock[2][:259], sum(F(k, t.rid, "K") for k in mine)[:259] % Q
    y = got[0, 0] - sum(F(k, t.rid, "Rm", 0) for k in mine) + inner(K, locked(net, fake(psi), fake(low), t.true)) - inner(new, locked(net, psi, low, t.true))
    return on_key(K - new, t.c, y)


def averaged(net, form):
    """Signers hold dealt shares: two honest signers are told false low parts whose weighted mean is true."""
    g, names = held_apart(net, 2, 2, 1), ["h00", "h01"]

    def run(t):
        psi, low = t.start(g.approve(names, b"m")) and t.both(test=False)
        d = np.sign(fake(low) - low) * 4000 * ((low < 4000) | (low > Q - 4000))
        if t.passes(low) or not (top_test(psi) and t.passes(low + 4 * d) and t.passes(low + 3 * d)):
            return False
        seeds = t.release(psi, low, each=lambda j: dict(low=low + d * dict(h00=4, h01=3)[j]))
        return seeds is not None and t.false((seeds + (6 * inner(g.S["c00"].shares["K"][2][:256], packed(0 * psi, d)) % Q)[None, None]) % Q)
    return again(g, lambda: g.batch(names, [0, 1, 2, 3], form=form), run)


def redealt(net, form):
    """Signers hold dealt shares: the honest signer sends its response before and after it stores a dealing on other points. The callers order the load and the dealing."""
    g = held_apart(net, 3, 1, 2)
    load(g, THREE)
    t = Try(g, g.batch(THREE, [0], form=form), 0, b"m")
    t.start(g.approve(THREE, b"m")), form == "early" or t.spend()
    ask = lambda: g.S["h00"].bits(rid=t.rid, a=0, vector="psi", lo=0, hi=23)
    x, old = ask(), sum(weight(n, [1, 2, 3]) * g.S[j].shares["s"] % Q for n, j in ((1, "c00"), (2, "c01")))
    g.join("a00"), deal_out(g, erase=False)
    y, lam = ask(), weight(3, [1, 2, 3])
    if y is None:
        return False
    new = sum(lam * basis(n, [0, 2, 3], 4) % Q * g.S[j].shares["s"] % Q for n, j in ((2, "c00"), (3, "c01")))
    return is_key((quotient(y - x, 8 * t.c) - new - old) % Q * pow(lam * basis(0, [0, 2, 3], 4) - 1, -1, Q) % Q)
