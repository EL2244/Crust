"""Plays after the message and on marks for leaders_inputs_toy.py. Five parties with f = 2 and the cheaters 1 and 2, unless a play says otherwise."""
from _leaders_drive import *

NEW = dict(leaders=(3, 4))
def falls(n): return n.fixes() > 0
def five(n, form, N=5, **more): return Group(n, form, N, 2, (1, 2), **more)
def forced(g, b, msg, a=0, **more): return b and g.sign(b, a, msg, force=True, **dict(upto=3) | more)


def twice(n, form, how):
    """Up to three keys, since two challenges agree once in eight at this size."""
    return any(double(n, form, how) for _ in range(3))


def double(n, form, how):
    """One nonce is led to two openings, or one attempt to two messages."""
    g, S = five(n, form, lasting=how == "key"), (1, 2, 3)
    b = g.batch((1, 3, 4) if how == "sets" else S, [NEW, dict(leaders=(3, 4))][:1 + (how == "wires")])
    if how in ("spent", "replay", "restart"):
        forced(g, b, b"1")
        [g.P[j].restart() for j in (g.good if how == "replay" else [3] if how == "restart" else [])]
        forced(g, g.batch(S, [NEW], salts=b.salts) if how == "replay" else g.batch(S, [g.again(b)]), b"2")
    elif how == "late":
        b2 = g.batch(S, [g.again(b)], hold=True)
        forced(g, b, b"1"), g.close(b2), forced(g, b2, b"2")
    elif how == "sets":
        [forced(g, g.batch(T, [g.again(b)]), bytes(T)) for T in (S, (1, 2, 4))]
    elif how == "wires":
        forced(g, b, b"1", 1), forced(g, g.batch(S, [g.again(b, wires=b.names[1])]), b"2")
    elif how == "messages":
        [g.sign(b, 0, m, upto=2) for m in (b"1", b"2", b"3")]
    elif how == "both":
        b2 = g.batch(S, [g.again(b)], hold=True)
        g.sign(b, 0, b"1", upto=2), g.close(b2), g.sign(b2, 0, b"2", upto=2), forced(g, b2, b"", start=3), forced(g, b, b"", start=3)
    elif how == "pair":
        b2 = g.batch(S, [g.again(b)] * 2)
        forced(g, b2, b"1", 0), forced(g, b2, b"2", 1)
    elif how == "key":
        forced(g, g.batch(S, [g.again(b)], kid=g.generate()), b"1"), forced(g, b, b"2")
    elif how == "failed":
        b2 = g.batch(S, [g.again(b)], hold=True, reply=lambda j, v: dict(v, e={0: (v["e"][0] + j) % Q}))
        g.close(b2), [g.P[j].fail(rid=b2.rid) for j in g.good], forced(g, g.batch(S, [g.again(b)]), b"1")
    elif how == "helpers":
        g.P[4].restart(), g.P[5].restart()
        forced(g, g.batch(S, [g.again(b)]), b"1"), forced(g, g.batch(S, [g.again(b)]), b"2")
    return falls(n) or unsound(n)


def released(n, form, how, tries=6, **more):
    """An honest signer is led to a release on false values."""
    n.sym = tries < 10
    g, S = five(n, form, **more), (1, 2, 3)
    lie = {"w1": lambda s, j, r: dict(r, w1=(r["w1"] + 1) % 16) if s == 2 else r, "empty": lambda s, j, r: dict(r, tag=r["tag"][:0]) if s == 4 else r}.get(how)
    g.P[1].lie = how
    for i in range(tries):
        b = g.batch(S, [dict(leaders=(1, 3))], **dict(sums=0) if how == "arc" else {})
        if b and how in ("g", "leaders"):
            b = g.batch(S, [g.again(b, **dict(g=(b.gs[0] + 1) % 8) if how == "g" else dict(leaders=(3, 1)))])
        if b:
            g.sign(b, 0, b"%d" % i, force=how in ("force", "empty"), lie=lie, upto=4)
        if unsound(n):
            return True


def scaled(g, b, a, h, S, msg):
    """Replies toward the one honest signer h of the list S, under which its tags hold on multiples of the true values."""
    n, C = g.n, tuple(sorted(g.C))
    lam, X = weight(0, h, tuple(S)) * pow(weight(0, h, C + (h,)), -1, Q) % Q, {c: b.P[c].mem["atts"][b.rid, a] for c in C}
    key, st, parts = X[C[0]]["key"], dict(d=H(b.rid, a, formatted(b"", msg))), b.parts_of[h]
    pad = lambda shape, what, v: sum((1 if h < l else -1) * n.ev(n.draw(b.P[l].layer(X[l]["key"], X[l]["su"], h), shape, Q, "sign", st["d"], what, v)) for l in S if l != h) % Q
    rest = lambda f: lam * sum(weight(0, c, C + (h,)) * n.ev(f(X[c])) % Q for c in C) % Q
    value = lambda m, f, what: (n.ev(m) - pad(m.shape, what, None) + rest(f)) % Q
    tag = lambda f, e, what: (rest(f) + (lam - 1) * n.ev(e) - pad(n.m, what, h)) % Q

    def lie(step, j, r):
        if j != h:
            return r
        if step == 2:
            out = dict(w1=value(r["sent"][h][0], lambda x: x["w1"], 1), tag=tag(lambda x: x["z1"][h], parts["e1"][a], 1))
            st["c"], new = n.challenge(n.public(key["rho"], key["t"]), formatted(b"", msg), out["w1"])[1], out["w1"]
        elif step == 3:
            s2 = lambda x: (key["t"] - mat(n.matrix(key["rho"]), x["key"]["s1"])) % Q
            new = value(r["sent"][h], lambda x: sum(y["x2"] for y in x["y"]) - 16 * times(st["c"], s2(x)), (2, 0))
            out = dict(part=new)
        else:
            cs = lambda m: (ntt(st["c"] % Q)[:, None] * m % Q).sum(0) % Q
            new = value(r["sent"][h][0], lambda x: sum(y["x"] for y in x["y"]) + 8 * times(st["c"], x["key"]["s1"]), 3)
            out = dict(psi=new, tag=tag(lambda x: x["z2"][h] + cs(x["sigma"][h]), parts["e2"][a] + cs(parts["eps"]), 3))
        st["d"] = H(st["d"], new)
        return out
    return lie


def listed(n, form, S, late=False):
    """The signer list is short or repeats a cheater, in the request or in step 1."""
    n.sym = False
    g = five(n, form)
    for i in range(12):
        b = g.batch((1, 2, 3) if late else S, [dict(leaders=(1, 2))])
        if b:
            g.sign(b, 0, b"m", lie=scaled(g, b, 0, 3, S, b"m"), upto=4, **dict(S=S) if late else {})
    return unsound(n)


def tagged(n, how):
    """Lasting tag keys. The sums toward a cheater, or sums on the tag key of the honest signer 3."""
    g = five(n, "joined", lasting=True)
    both = how == "attempts" and g.batch((1, 3, 4), [NEW, NEW])
    for i in range(2):
        g.sign(both or g.batch((1, 3, 4), [NEW]), i if both else 0, b"m", force=True, upto=3 if how == "key" else 1)
    return falls(n) if how == "key" else n.fixes_on(g.P[3].disk["keys"][g.kid]["kappa"]) > 0


def split(n, form, how):
    """Two honest signers get two messages or two replies."""
    g = five(n, form)
    b = g.batch((1, 3, 4), [NEW])
    if how == "replies":
        g.sign(b, 0, b"m", lie=lambda s, j, r: dict(r, part=np.full_like(r["part"], Q // 2 + j)) if s == 3 else r, upto=4)
        return falls(n) or unsound(n)
    word = {1: b"1", 3: b"1", 4: b"2"}
    out = g.sign(b, 0, word, upto=1 if how == "top" else 2)
    if how == "key":
        return falls(n)
    pads = [n.ev(n.draw(g.P[1].layer(g.key(), g.P[1].disk["setups"][g.su], l), (n.z.k, n.z.n), Q, "sign", H(b.rid, 0, None if "message in pads" in n.drop else formatted(b"", word[l])), 1, None)) for l in (3, 4)]
    own = weight(0, 1, (1, 3, 4)) * n.ev(g.P[1].mem["atts"][b.rid, 0]["w1"])
    return bool(((n.ev(out[3][0] + out[4][0]) + own + sum(pads)) % Q == n.runs["values", b.rid][0]["w1"]).all())


BLENT = []
def blended(small, form):
    """At full size, beside the cheaters 2 and 3. The honest signers 1 and 4 of the set (1, 2, 4) take two messages, and get one reply at each step, under which both tags hold.
    The cheaters take their own parts out of the sums, so that the key has the weights 8/9 at signer 1 and 1/9 at signer 4. True if the releases give s1."""
    n = World(small.rng.integers(2**32), small.drop, FULL)
    n.met, n.refused, S, word, seen = small.met, small.refused, (1, 2, 4), {1: b"a", 2: b"a", 4: b"b"}, Ninths()
    g = Group(n, form, 5, 2, (2, 3))
    me, w, cs = g.P[2], lambda j: weight(0, j, S), lambda c, m: (ntt(c % Q)[:, None] * m % Q).sum(0) % Q
    for tried in range(1, 201):
        a = (tried - 1) % 4
        b = b if a else g.batch(S, [dict(leaders=(1, 4))] * 4)
        X, said, c = {l: g.P[l].mem["atts"][b.rid, a] for l in (2, 3)}, {}, {}
        key, d = X[2]["key"], {j: H(b.rid, a, formatted(b"", word[j]) if me.net_keeps("message in pads") else None) for j in (1, 4)}
        part = lambda j, f: w(j) * (sum(weight(j, l, (0, 2, 3)) * f(X[l]) % Q for l in (2, 3)) % Q) % Q      # what the points of the cheaters give of the term of j
        pad = lambda j, shape, what, v=None: (1 if j < 2 else -1) * n.draw(me.layer(key, X[2]["su"], j), shape, Q, "sign", d[j], what, v)      # the pad of j toward the cheater
        value = lambda sent, what, own: (sum(sent(j) - pad(j, own.shape, what) for j in (1, 4)) + w(2) * own) % Q
        tag = lambda sent, v, what, own: (sent[5 - v][1][v] - pad(5 - v, n.m, what, v) - pad(v, n.m, what, v) + w(2) * own) % Q

        def lie(step, j, r):
            if step not in said:
                sent = r["sent"]
                if step == 2:
                    new = value(lambda l: sent[l][0], 1, X[2]["w1"])
                    said[2] = {v: dict(w1=new, tag=tag(sent, v, 1, X[2]["z1"][v])) for v in (1, 4)}
                    c.update({l: n.challenge(n.public(key["rho"], key["t"]), formatted(b"", word[l]), new)[1] for l in (1, 4)})
                elif step == 3:
                    s2 = lambda x: (key["t"] - mat(n.matrix(key["rho"]), x["key"]["s1"])) % Q
                    new = (value(lambda l: sent[l], (2, 0), sum(y["x2"] for y in X[2]["y"]) % Q) + 16 * sum(times(c[l], part(l, s2)) for l in c)) % Q
                    said[3] = dict.fromkeys((1, 4), dict(part=new))
                else:
                    new = (value(lambda l: sent[l][0], 3, sum(y["x"] for y in X[2]["y"]) % Q) - 8 * sum(times(c[l], part(l, lambda x: x["key"]["s1"])) for l in c)) % Q
                    mend = lambda v: cs(c[1] + NINTH * (c[4] - c[1]) - c[v], b.parts_of[v]["eps"]) - sum(cs(c[l], part(l, lambda x: x["sigma"][v])) for l in c)
                    said[4] = {v: dict(psi=new, tag=(tag(sent, v, 3, X[2]["z2"][v]) + mend(v)) % Q) for v in (1, 4)}
                d.update({l: H(d[l], new) for l in d})
            return said[step][j if j != 2 else 1]
        out = g.sign(b, a, word, lie=lie, upto=4)
        if tried == 8 and {r for _, step, r in n.refused if step == "two"}:
            return False
        got = out and seen.add(said[4][1]["psi"], b.gs[a], sum(u for o, _ in out.values() for u, _ in o.values()), c[4] - c[1])
        if got is not None:
            BLENT.append((seen.count, tried))
            return bool((got == next(iter(n.keys.values())).s1).all())


def unasked(n, form, how):
    """A signature that too few callers approved for this key, context and message."""
    n.sym = False
    turns = how in ("mute", "same", "blind", "mirror")
    g = five(n, form, **dict(turns=2) if turns else {})
    other = g.generate() if how == "key" else g.kid
    for i in range(10):
        S, who = (1, 2, 3), (1, 1) if how == "same" else (4, 5) if turns else ()
        b = g.batch(S, [NEW], approvers=who)
        if not b:
            continue
        g.P[3].approve(other, b"other" if how == "context" else b"", b"x" if how == "none" else b"m")
        macs = {l: g.P[l].consent(kid=g.kid, ctx=b"", msg=b"m", su=g.su, rid=b.rid) or {} for l in set(who) if how not in ("mute", "mirror")}
        if how == "mirror":
            macs = {l: {3: m} for l, m in g.P[3].consent(kid=g.kid, ctx=b"", msg=b"m", su=g.su, rid=b.rid).items()}
        if g.sign(b, 0, b"m", approve=False, macs=macs):
            return True


def invalid(n, form):
    """A cheating leader releases a false mask, and the honest coordinator puts out a triple that fails Verify."""
    n.sym = False
    g = five(n, form)
    g.P[1].lie = "mask"
    sigs = [g.sign(g.batch((1, 2, 3), [dict(leaders=(1, 3))])) for _ in range(4)]
    return any(s and not n.verify(g.key()["rho"], g.key()["t"], b"", b"m", s) for s in sigs)


def unmasked(n, form, how):
    """Many attempts on one nonce with no masks, or with the same masks. Least squares on the low parts gives s2."""
    n.sym = False
    g, eq, S = five(n, form), [], (1, 2, 3)
    more = dict(widths=(1, 1)) if how == "widths" else {}
    b = first = g.batch(S, [dict(leaders=(3, 4) if more else (3, 1))], **more)
    for i in range(24):
        out = b and g.sign(b, 0, b"%d" % i, upto=2)
        if out:
            x = g.P[1].mem["atts"][b.rid, 0]
            low = g.P[2].mem["atts"][b.rid, 0]["y"][0]
            known = 0 if more else mat(n.matrix(g.key()["rho"]), low["mine"]) - low["m2"]
            eq.append((x["c"], (G * b.w1 + (add(n, out.values()) + b.w1 - 8 * G) // 16 + known) % Q))
        b = g.batch(S, [g.again(first)], **more)
    if len(eq) < 9:
        return False
    turn = lambda c: np.array([fips.centre(np.asarray(times(c, e), np.int64)) for e in np.eye(4, dtype=np.int64)]).T
    M = np.concatenate([np.concatenate([np.eye(4), -turn(c)], 1) for c, _ in eq])
    got = [np.linalg.lstsq(M, np.concatenate([fips.centre(y[r] - eq[0][1][r]) for _, y in eq]), rcond=None)[0][4:] for r in range(n.z.k)]
    return bool((np.rint(got) == next(iter(n.keys.values())).s2).all())


def leaders(n, form, who):
    g = five(n, form)
    b = g.batch((1, 2, 3), [dict(leaders=who)])
    return bool(b and g.sign(b, 0, upto=2)) and falls(n)


def aside(n, form, how):
    """The honest leader 4 of a reused nonce is left out of the batch, or takes it from outside the preparers while its lists are shifted toward the others."""
    g, S = five(n, form, 6), (1, 2, 6)
    b = g.batch(S, [NEW])
    shift = lambda j, v: v if j == 4 else dict(v, lists={a: dict(y, m=(y["m"] + (a[1] == 1)) % Q) for a, y in v["lists"].items()})
    more = dict(fill={(0, 1): {u: 0 * n.ev(x) for u, x in b.lists[0, 1].items()}}) if how == "out" else dict(outs=(4,), reply=shift)
    forced(g, g.batch(S, [g.again(b)], prep=(1, 2, 3, 5, 6), **more), b"1", upto=4), forced(g, b, b"2", upto=4)
    return falls(n) or unsound(n)


def led(n, who):
    """A nonce with the leaders 1 and 3 is reused on the joined form under other leaders. The cheaters pool the values that they know, and guess those of party 3."""
    g, S = five(n, "joined", 6), (1, 2, 6)
    b = g.batch(S, [dict(leaders=(1, 3))])
    for x, y in zip(*(g.P[c].marks()[b.names[0]]["parts"] for c in (1, 2))):
        x["own"] = y["own"] = x["own"] or y["own"] or (np.zeros((n.z.l, n.z.n), np.int64),) * 2
    for i in range(6):
        b2 = g.batch(S, [g.again(b, leaders=who)], prep=None if 3 in who else (1, 2, 4, 5, 6))
        b2 and g.sign(b2, 0, b"%d" % i, upto=4)
    forced(g, b, b"m", upto=4)
    return falls(n) or unsound(n)


def strangers(n, form):
    """The honest party 3 signs on keys that it shares with strangers at the numbers 4 and 5."""
    g = five(n, form)
    P = g.P | {j: Signer(n, "stranger", True) for j in (4, 5)}
    ids = {j: p.id for j, p in P.items()}
    for j in (4, 5):
        P[j].disk["keys"][g.kid] = dict(g.P[1].disk["keys"][g.kid], j=j, pair=dict.fromkeys(P, bytes(32)))
    if form == "joined":
        [p.call(p=g.p, list=ids) for p in P.values()]
        kid, su = g.kid, keyed(n, P, "set-up")[1]
    else:
        out = keyed(n, P, "set run", kid=g.kid, members=tuple(P), list=ids)
        kid, su = out and out[3], out and P[3].disk["keys"][out[3]]["su"]
    b = su and g.batch(tuple(P) if form == "first" else (3, 4, 5), [dict(leaders=(4, 5))], P=P, kid=kid, su=su)
    return bool(b and g.sign(b, 0, upto=2)) and falls(n)


def bent(g, points, value, keep):
    """A list that keeps the entries of keep and fits degree f with this value at 0."""
    through = {l: points[l] for l in keep[:g.f]} | {0: value}
    return {l: read(through, l) for l in points}


def lying(g, how, value):
    """Moves on lists of bare points and on the MACs of an Echo. value gives the false value from the true list."""
    C = sorted(g.C)
    move = {"degree": lambda j, x: x | {C[0]: (value(x) - read({l: x[l] * (l != C[0]) for l in sorted(x)[:g.f + 1]})) * pow(weight(0, C[0], tuple(sorted(x)[:g.f + 1])), -1, Q) % Q},
            "own": lambda j, x: bent(g, x, value(x), C), "few": lambda j, x: bent(g, x, value(x), [l for l in x if l not in C])}.get(how, lambda j, x: bent(g, x, value(x), [j if j in x else 3] + C))
    cheats = lambda m, j: {c: g.P[c].mac_as(g.P[j], c) for c in C if c != j}
    move.macs = {"reflect": lambda m, j: toward(m, j) | m.get(j, {}) | cheats(m, j), "cheaters": cheats}.get(how, lambda m, j: toward(m, j) | cheats(m, j))
    return move


def false_key(n, how, what):
    """Key generation in the form of Part A ends on a false rho or t."""
    box = Box(f=2, C={1, 2}, P={j: Signer(n, j, j < 3) for j in range(1, 6)})
    move = lying(box, how, lambda x: (read(x) + 1) % Q)
    g = Group(n, "first", 5, 2, (1, 2), P=box.P, **{what: move})
    true = next(iter(n.keys.values()), None)
    return any(k["rho"] != true.rho or (k["t"] != true.t).any() for j in g.good for k in g.P[j].disk["keys"].values())


def unequal(n, how="split"):
    """The first holder of a set gives the holders 4 and 5 two keys, and key generation runs to its store. With "swap" the padded keys come again, and each holder gets the key that the other has put into its MACs.
    With "skip" these two never get the MACs of the first Echo."""
    P, U = {j: Signer(n, j, j < 3) for j in range(1, 6)}, (2, 3)
    [p.call(p=profile(n, "first", 5, 2), list={j: p.id for j, p in P.items()}) for p in P.values()]
    salts = {j: p.salt("set-up") for j, p in P.items()}
    parts = {a: y for m in each(n, P, lambda j, p: p.begin(kind="set-up", salts=salts)).values() for a, y in m.items()}
    second = P[1].fresh()
    other = lambda l: parts | {(l, 0, U): P[1].pad(P[1].mem["run"], l, 1, l, 0, U, second)}
    macs = each(n, P, lambda j, p: p.compare(parts=other(4)))
    if how == "swap":
        n.show(P[4].compare(parts=parts)), n.show(P[5].compare(parts=other(5)))
    move = lambda j, x: {l: read({h: x[h] for h in (3, 4, 5)}, l) for l in x}
    move.macs = lambda m, j: toward(m, j) | {c: P[c].mac_as(P[j], c) for c in (1, 2) if c != j}
    each(n, P, lambda j, p: p.keyed(macs=move.macs(macs, j)), (1, 2, 3) if how == "skip" else None)
    out = listing(n, P, each(n, P, lambda j, p: p.list_rho()), lambda p, x: p.take_rho(points=x), lambda p, m: p.list_t(macs=m), move)
    out = listing(n, P, out, lambda p, x: p.take_t(points=x), lambda p, m: p.last(macs=m), move)
    return bool(out) and len({P[j].disk["setups"][P[j].disk["keys"][out[j]]["su"]]["keys"][0, U] for j in (4, 5)}) == 2


def false_batch(n, form, how):
    """All are told a false g on a new nonce, and a release follows. Party 6 signs from outside the preparers."""
    n.sym = False
    spare = how in ("again", "none", "early")
    g, zero = five(n, form, 6 if spare else 5), lambda x: read(x) * (np.arange(len(read(x))) < len(read(x)) - 1)
    for i in range(6):
        S, prep = (1, 2, 6) if spare else (1, 2, 3), (1, 2, 3, 4) if how == "few" else None
        b = g.batch(S, [NEW], prep=prep, hold=True, g_shift=1)
        if b and spare:
            g.close(b, lying(g, how, zero) if how == "early" else None)
            macs = [(l, m[1].get(6)) for l, m in (b.early or {}).items()] if how == "early" else []
            for c in (1, 2):
                own = n.runs[b.rid][c]
                if b.rid in g.P[c].mem["batch"]:
                    g.P[c].keep(own)
                macs += [(c, g.P[c].mac(dict(own, dg=H(own["seen"], b.points[6])), c, 6, "vouch"))] * (2 if how == "again" else 1)
            g.P[6].take(rid=b.rid, **b.told[6], points=b.points[6], macs=macs)
        elif b and not g.close(b, lying(g, how, zero) if form == "first" and how != "zero" else None):
            continue
        b and g.sign(b, 0, b"%d" % i, upto=4)
    return unsound(n)


def unseen(n, how):
    """Batches run among the preparers while the honest signer 6 hears nothing. Their bare points meet under one mask."""
    g, S = five(n, "first", 6), (1, 2, 6)
    b = g.batch(S, [NEW, NEW])
    x, y = g.again(b, 0), g.again(b, 1)
    req = (lambda j, m: dict(m, atts=[x, y] if j != 4 else [y, x])) if how == "request" else None
    reply = (lambda j, v: dict(v, e={0: (v["e"][0] + j) % Q})) if how == "views" else None
    b2 = g.batch(S, [x, y] if req else [x], absent=(6,), req=req, reply=reply, hold=True)
    for j in (3, 4, 5) if b2 else ():
        n.show(g.P[j].bare(rid=b2.rid, macs=toward(b2.macs, j), coin=bytes([j]) if how == "coins" else None))
    forced(g, b, b"1", 0), forced(g, b, b"2", 1)
    return falls(n)


def reshare(n, how, g=None):
    """A resharing from six parties to five new ones, of which none is corrupt unless the play says so."""
    n.sym = how in ("strangers", "ghost", "degree")
    g = g or Group(n, "first", 6, 2, () if how == "degree" else (1, 2, 3, 4, 5) if how == "hostile" else (1, 2))
    key, old = g.key(), (1, 2, 3) if how == "few" else (1, 2, 3, 4, 5)
    new = {j: Signer(n, "new %d" % j, how == "strangers" or (how == "degree" and j < 3)) for j in range(1, 6)}
    ids, ghost = {j: p.id for j, p in new.items()}, Signer(n, "ghost", True)
    ghost.disk["keys"][g.kid] = dict(g.P[1].disk["keys"][g.kid], j=5, s1=0 * g.P[1].disk["keys"][g.kid]["s1"])
    who = {l: ghost if l == 5 and how == "ghost" else g.P[l] for l in old}
    [p.call(kid=g.kid, list=ids if how != "strangers" else None) for p in who.values()]
    [p.call(p=g.p, list=ids, old=g.list, origin="run", rho=key["rho"], t=(key["t"] + (how == "t")) % Q) for p in new.values()]
    P = new | {100 + l: p for l, p in who.items()}
    out = keyed(n, P, "reshare", kid=g.kid, list=ids, old=old, ids={l: p.id for l, p in who.items()}, f=1)
    if not out:
        return False
    lists = {l: (x + ({"shift": 1, "off": l == 101, "few": l == 101, "skip": l == 101}.get(how, 0))) % Q for l, x in out.items() if l > 100}
    macs = {j: m for j, p in P.items() if (m := p.entered(lists=lists)) is not None}
    out = {j: n.show(p.syndromes(macs=toward(macs, j))) for j, p in P.items() if j in macs}
    points = {j: n.ev(x) for j, x in out.items() if j < 100 and x is not None}
    if len(points) < 5:
        return falls(n)
    macs = macs if how == "skip" else {j: m for j, p in P.items() if out.get(j) is not None and (m := p.tested(points=points)) is not None}
    kids = {j: p.last(macs=toward(macs, j)) for j, p in new.items() if j in macs}
    got = {j: new[j].disk["keys"][k] for j, k in kids.items() if k}
    true = next(iter(n.keys.values()))
    if how in ("hostile", "known"):
        judge = Outsider(n, g.p, ids, "run" if how == "hostile" else ("resharing", g.list, "run"))
        return judge.publish(reports={j: new[j].report(kid=k) for j, k in kids.items()}, pk=n.public(key["rho"], key["t"])) is not None
    if how == "honest":
        return len(got) == 5 and (read({j: k["s1"] for j, k in got.items()}) == true.s1 % Q).all()
    return falls(n) if n.sym else bool(got) and ((read({j: k["s1"] for j, k in got.items()}) != true.s1 % Q).any() or (got[1]["t"] != true.t).any())


def ghosts(n):
    """A stranger enters at the number of holder 5 in four runs, which all fail. Each test of degree opens one more sum on the key."""
    g = Group(n, "first", 6, 2, (1, 2))
    return [reshare(n, "ghost", g) and n.fixes() for _ in range(4)] == [1, 2, 3, 4]


def published(n, how):
    """An outsider takes a key that only one honest holder stores, that has a smaller f, that rests on a dealt set-up, or that is another key.
    The deal is ideal: the set-up gets this origin, and the adversary gets its seeds."""
    g = five(n, "joined")
    judge, kid, P = Outsider(n, g.p, g.list), g.kid, g.P
    if how == "alone":
        kid = g.generate(who=(1, 2, 3))
    if how == "small":
        kid = Group(n, "joined", 5, 1, (1, 2), P=P).kid
    if how == "dealt":
        g.su = g.setup()
        [p.disk["setups"][g.su].update(origin="a dealer") for p in P.values()]
        n.tell(*n.seeds[g.su].values())
        kid = g.generate()
    key = g.key(kid)
    out = judge.publish(reports={j: m for j, p in P.items() if (m := p.report(kid=kid))}, pk=n.public(key["rho"], (key["t"] + ((how == "other") << n.z.d)) % Q))
    return out is not None and (how != "alone" or [j for j in g.good if kid in P[j].disk["keys"]] == [3]) and (how not in ("small", "dealt") or falls(n))


def handed(n, old, kids, new, p, origin, key, stores, kid):
    """One resharing. kids[l] is the record that the caller of enterer l names, and only the parties in stores get the last MACs."""
    ids = {j: y.id for j, y in new.items()}
    [y.call(kid=kids[l], list=ids) for l, y in old.items()]
    [y.call(p=p, list=ids, old={l: x.id for l, x in old.items()}, origin=origin, rho=key["rho"], t=key["t"]) for y in new.values()]
    P = new | {100 + l: y for l, y in old.items()}
    salts = {j: y.salt("reshare") for j, y in P.items()}
    out = each(n, P, lambda j, y: y.begin(kind="reshare", salts=salts, kid=kids.get(j - 100, kid), list=ids, old=tuple(old)))
    macs = out and each(n, P, lambda j, y: y.compare(parts={a: x for m in out.values() for a, x in m.items()}))
    out = macs and each(n, P, lambda j, y: y.keyed(macs=toward(macs, j)))
    macs = out and each(n, P, lambda j, y: y.entered(lists={l: x for l, x in out.items() if l > 100}))
    out = macs and each(n, P, lambda j, y: y.syndromes(macs=toward(macs, j)))
    macs = out and each(n, P, lambda j, y: y.tested(points={l: n.ev(x) for l, x in out.items() if l < 100}))
    return macs and {j: new[j].last(macs=toward(macs, j)) for j in stores}


def mixed(n):
    """Two runs of one resharing leave the honest parties on two records. The cheaters fit their points, and the next committee stores a shifted key."""
    n.sym = False
    g = Group(n, "first", 5, 2, ())
    key, mid, last = g.key(), {j: Signer(n, "mid %d" % j, j < 3) for j in range(1, 6)}, {j: Signer(n, "last %d" % j) for j in range(1, 6)}
    a, b = (handed(n, g.P, dict.fromkeys(g.P, g.kid), mid, g.p, "run", key, stores, g.kid) for stores in ((1, 2, 3), (1, 2, 4, 5)))
    kids = b | {3: a[3]}
    near = {h: sum(weight(h, c, (0, 1, 2)) * mid[c].disk["keys"][kids[h]]["s1"] % Q for c in (1, 2)) % Q for h in (3, 4, 5)}
    for c in (1, 2):
        mid[c].disk["keys"][kids[c]]["s1"] = read(near, c)
    out = handed(n, mid, kids, last, g.p, ("resharing", g.list, "run"), key, last, b[4])
    return bool(out) and (read({j: last[j].disk["keys"][out[j]]["s1"] for j in (1, 2, 3)}) != next(iter(n.keys.values())).s1 % Q).any()


def inner(n, on=False):
    """A key among seven, with strangers at 6 and 7, is reported after a set run among five, or after a resharing from this run or from the key itself."""
    g = Group(n, "first", 7, 2, (1, 2, 6, 7), T=5, sets=[])
    P, key = {j: g.P[j] for j in range(1, 6)}, g.key()
    out = keyed(n, P, "set run", kid=g.kid, members=tuple(P)) if on != "direct" else dict.fromkeys(P, g.kid)
    five, origin, row = {j: p.id for j, p in P.items()}, "run", profile(n, "first", 5, 2, T=5, sets=[])
    if on:
        old, P, origin = P, {j: Signer(n, "new %d" % j) for j in P}, ("resharing", five, "run")
        out = handed(n, old, out, P, row, "run", key, P, out[3])
    reports = {j: m for j, p in P.items() if out and (m := p.report(kid=out[j]))}
    return Outsider(n, row, {j: p.id for j, p in P.items()}, origin).publish(reports=reports, pk=n.public(key["rho"], key["t"])) is not None


def repeated(n, late=True):
    """Bare points are asked again, on the MACs of the last Echo or of the first. One leader cheats, and the attempt opens."""
    g = five(n, "first")
    b = g.batch((1, 2, 3), [dict(leaders=(1, 3))], hold=True)
    ask = lambda macs: each(n, g.P, lambda j, p: p.bare(rid=b.rid, macs=toward(macs, j)))
    out = ask(b.macs)
    late or ask(b.macs)
    macs = {l: m[0] for l, m in each(n, g.P, lambda j, p: p.checked(rid=b.rid, points=numbers(n, out))).items()}
    late and ask(macs)
    each(n, g.P, lambda j, p: p.verdict(rid=b.rid, macs=toward(macs, j)))
    forced(g, b, b"1")
    return falls(n)


def stale(n):
    """All are told a false g, each honest preparer gets a list of its own that ends in zero, and the MACs of the first Echo come again at the verdict."""
    n.sym = False
    g = five(n, "first")
    move = lying(g, "split", lambda x: read(x) * (np.arange(len(read(x))) < len(read(x)) - 1))
    for i in range(6):
        b = g.batch((1, 2, 3), [NEW], hold=True, g_shift=1)
        move.macs = lambda m, j: toward(b.macs, j)
        g.close(b, move) and g.sign(b, 0, b"%d" % i, upto=4)
    return unsound(n)


def small_set(n):
    """A set run among f + 1 parties, and a batch on it."""
    n.sym = False
    g = five(n, "first")
    P = {j: g.P[j] for j in (1, 2, 3)}
    out = keyed(n, P, "set run", kid=g.kid, members=tuple(P))
    b = out and g.batch(tuple(P), [dict(leaders=(1, 2))], prep=tuple(P), P=P, kid=out[3], su=P[3].disk["keys"][out[3]]["su"])
    return bool(b)


def honest(n, form, N, f, C, S, count, run=False, **more):
    """Honest courses with reuse. Gives the attempts and the signatures that the verifier accepted."""
    g = Group(n, form, N, f, C, **more)
    kid, su, who, done, tried, free = g.kid, g.su, tuple(l for l in range(1, N + 1) if l not in S)[:g.p["turns"]], 0, 0, []
    if run:
        kid = keyed(n, {j: g.P[j] for j in S}, "set run", kid=g.kid, members=S)[S[0]]
        su, g.good = g.P[S[0]].disk["keys"][kid]["su"], [j for j in S if j not in C]
    prep = S if run else tuple(range(1, 2 * f + 2))
    while tried < count:
        b = g.batch(S, (free + [dict(leaders=tuple(prep[(tried + a + i) % len(prep)] for i in range(f))) for a in range(4)])[:4], prep=prep, kid=kid, su=su, approvers=who)
        [g.P[l].approve(kid, b"ctx", b"m") for l in who]
        macs = {l: g.P[l].consent(kid=kid, ctx=b"ctx", msg=b"m", su=su, rid=b.rid) for l in who}
        done, tried = done + sum(bool(g.sign(b, a, b"m", b"ctx", macs=macs)) for a in range(4)), tried + 4
        free = [g.again(b, a) for a in range(4) if g.P[S[-1]].marks()[b.names[a]]["mark"] == "free"]
    assert {r for _, _, r in n.refused} <= {"T1", "T2", "T3"} and not unsound(n) and not falls(n)
    return tried, done
