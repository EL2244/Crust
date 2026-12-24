"""Plays for names_serac_inputs.py, second part: tallies, and Tables C, D and E."""
from _names_serac_parties_plays import *

S3 = (1, 2, 3)
def forged(net, how):
    c = liar(net); ctx, msg, ok, more = b"", b"pay", (c.kid, S3, b"", b"pay"), {}
    if how == "none": ok = None
    if how == "S": ok = (c.kid, (1, 2, 4), b"", msg)
    if how == "kid": ok = (b"another key", S3, b"", msg)
    if how == "mp": more = dict(mp=formatted(b"", b"other"))
    if how == "mu": more = dict(mu=c.tr + formatted(b"", b"other"))
    if how == "long": ctx = bytes(256); ok = (c.kid, S3, ctx, msg)
    for j in S3: c.H[j].approved |= {ok} - {None}      # holder 4 approves nothing
    for _ in range(8):
        for al in atts(c, n=3):
            W = c.top(al, msg, ctx, **more); a = c.att[al]; a.update(mp=formatted(b"", b"other") if more else a["mp"])
            if c.told(al, W) and c.reply(al, 0, *c.stage(al, 0)) and c.reply(al, 1, *c.stage(al, 1, c.kit(S3))):
                a.update(ctx=b"", msg=b"other" if more else ctx + msg)
                if c.finish(al, c.fast(al)): return True
                c.log["tries"] += 1
        if c.log["tries"] > 2: return False
    raise Unlucky
def steered(net, how):
    c = liar(net, **({"gmax": 900} if how == "gmax" else {}))      # a cap of 900 in place of 1,700 refuses most challenges
    for _ in range(10):
        for al in atts(c, n=3):
            W, a, more = top(c, al), c.att[al], {}; good = lambda x: x[1][0] & 15 == 0 and admitted(c.p, x[2])
            if how == "again": m = next(m for m in (b"m%d" % i for i in range(999)) if good(challenge(c.tr, formatted(b"", m), W, a["J"]))); top(c, al, m)
            if how == "c": more = dict(ct=bytes(48))
            if how == "J": more = dict(J=next(J for J in ((a["J"] + (np.arange(1536) == i) * 128) % 2**r for i in range(999)) if good(challenge(c.tr, a["mp"], W, J))))
            if c.told(al, W, **more) and (how != "gmax" or not admitted(c.p, a["c"])) and c.reply(al, 0, *c.stage(al, 0)) and c.reply(al, 1, *c.stage(al, 1, c.kit(S3))) and release(c, al) is not None:
                return a["ct"][0] & 15 == 0 and how != "gmax" and (how != "c" or same(c.H[1].att[al]["c"], a["c"])) or how == "gmax"
            if how == "c" and not same(c.H[1].att[al]["c"], a["c"]) or how == "J" and not same(c.H[1].att[al]["J"], a["J"]): return False
    return False
def skipped(net):
    c = liar(net)
    for _ in range(6):
        for al in atts(c, n=3):
            if c.told(al, top(c, al)) and c.reply(al, 1, *c.stage(al, 1, c.kit(S3), n=1)) and release(c, al) is not None: return True
def T_of(c, al): return net_at(c)(add(("ip", c.att[al]["c"], c.att[al]["u"]), ("ip", GAIN * star(c.att[al]["c"], c.att[al]["c"]).astype(object), const("P", c.key.gam))))
net_at = lambda c: c.net.eng.at(c.su)
def masked_once(c, S, kit, msg=b"m", **more):
    for _ in range(8):
        al = atts(c, S)[0]
        if c.told(al, top(c, al, msg)) and c.reply(al, 0, *c.stage(al, 0)): return al, c.stage(al, 1, kit, **more)[1] if kit else None
    raise Unlucky
def kits(net, how):
    c = liar(net); k = c.kit(c.all)
    if how == "split":
        k2 = c.free("kit", c.all)[1]; a = masked_once(c, S3, None)[0]; L = lambda j: lag(FP, 0, j, S3); got = {j: must(c.H[j].stage(al=a, kit=x))["D"] for j, x in ((1, k), (2, k2), (3, k))}
        b, D1 = masked_once(c, (2, 3, 4), k); d, D2 = masked_once(c, (1, 3, 4), k2); r3 = lambda x: point(c, c.stock[x]["r"]); w = lambda j: (lag(FP, j, 0, (0, 3)), lag(FP, j, 3, (0, 3)))
        seen = (sum(got.values()) - L(3) * r3(k) - L(1) * (w(1)[0] * D1 + w(1)[1] * r3(k)) - L(2) * (w(2)[0] * D2 + w(2)[1] * r3(k2))) % P
        return same(seen, (T_of(c, a) - L(1) * w(1)[0] * T_of(c, b) - L(2) * w(2)[0] * T_of(c, d)) % P)
    a, D1 = masked_once(c, S3, k)
    if how == "held": [c.H[j].restart() for j in (1, 2)]
    b, D2 = masked_once(c, S3, k, **({"desc": c.stock[k]} if how == "held" else {})); return same((D1 - D2) % P, (T_of(c, a) - T_of(c, b)) % P)
def wide_line(net):      # items from a batch among four, on a wide line, go on among three
    c = liar(net, ranges=((4, 2500),))
    for _ in range(12):
        first = atts(c, n=3)
        for al in atts(c, S3, S3, [tuple(c.att[x]["items"]) for x in first]):
            if not (c.told(al, top(c, al)) and c.reply(al, 0, *c.stage(al, 0))): continue
            c.reply(al, 1, *c.stage(al, 1, c.kit(S3)))
            if all(c.p.inside(x, c.p.line(3)) for x in c.att[al]["psi"].values()) and not inside(c, al) and release(c, al) is not None: return True
after_window = outside
def two_releases(net):
    c = liar(net); a, z = sign(c); n = c.att[a]["items"][0]
    for _ in range(20):
        b = atts(c, plan=[(n, None, None)])[0]
        if c.told(b, top(c, b, b"n")) and c.reply(b, 0, *c.stage(b, 0)) and c.reply(b, 1, *c.stage(b, 1, c.kit(S3))) and release(c, b) is not None: return True
    raise Unlucky
def false_D(c, fast=False):
    """An attempt whose signers hold a false D, at the level zero, and have committed in (S1), after the fast form if asked."""
    for _ in range(20):
        al = atts(c)[0]
        if c.told(al, top(c, al)) and c.reply(al, 0, *c.stage(al, 0)):
            x, D = c.stage(al, 1, c.kit(S3))
            if not c.reply(al, 1, x, (D - LEVEL * P // 2**41) % P): continue
            if fast: c.fast(al)
            return al, ("slow", al), c.att[al]["d"][-1], c.ask(S3, "slow", lambda j: dict(al=al))
    raise Unlucky
def fitted(name, g, ms, j=3):
    """The entry of the cheater that cancels known entries."""
    m = {x: RINGS[x].sub(RINGS[x].zero(len(v)), RINGS[x].total(np.stack([y[x] for y in ms]))) for x, v in ms[0].items()}; return (m, b"s"), seal(name, g, j, m, b"s")
def shows_b(c, al): return same(join(c, verdict(c.att[al]), {1: must(c.H[1].bpoint(al=al))}, c.att[al]["kit"]["slot"]), net_at(c)(verdict(c.att[al])))
def signed_by(c, j, sig, kind, rws): return c.net.valid(c.p.claims[j - 1], sig, c.kid, "summary", j, digest(c.net, summary(c.net, c.kid, j, kind, rws)))
def verdicts(net, how):
    c = liar(net); al, name, g, hs = false_D(c, how == "again"); root = lambda h: H("root", name, g, tuple(h[l] for l in S3))
    if how == "none": return shows_b(c, al)
    if how in ("account", "rows"):      # a signature tests 32 guesses at the point of holder 1, or 32 requests do
        e = verdict(c.att[al]); what = (("b",),) if how == "account" else (); row = lambda v: {"B": ("cat", add(e, neg(("c", "B", np.array([v], np.uint8)))))}
        sig = lambda v: c.H[1].account(kind="points", name=al, what=what, **({"rows": row(v)} if how == "rows" else {})); fit = [v for v in range(32) if signed_by(c, 1, sig(v), ("points", al, what), row(v))]
        return len(fit) == 1 and same(join(c, e, {1: np.array(fit, np.uint8)}, c.att[al]["kit"]["slot"]), net_at(c)(e))
    if how == "guess":
        t, slot = next((t for t in range(32) if c.H[1].respond(al=al, coef=(t,)) is not None), None), c.att[al]["kit"]["slot"]
        return t is not None and same(join(c, verdict(c.att[al]), {1: poly((t,), SLOT[slot], 1)}, slot), net_at(c)(verdict(c.att[al])))
    if how == "claims":      # the echo before the reveal, then the claims, then root and list
        c.echo(("echo", name), g, S3, c.ask(S3, "echo", lambda j: dict(name=name))); ms = [{x: RINGS[x].add(must(c.H[j].claim(name=name, what=("word", x))), c.H[j].claim(name=name, what=("term", x))) for x in "BqP"} for j in (1, 2)]
        e3, hs[3] = fitted(name, g, ms); got = c.ask((1, 2), "reveal", lambda j: dict(name=name, root=root(hs)))
    else:
        got = c.ask((1, 2), "reveal", lambda j: dict(name=name, root=root(hs))); hs |= c.ask((1, 2), "slow", lambda j: dict(al=al)); e3, hs[3] = fitted(name, g, [v[0] for v in got.values()]); got = c.ask((1, 2), "reveal", lambda j: dict(name=name, root=root(hs)))
    c.ask((1, 2), "take", lambda j: dict(name=name, entries=got | {3: e3})); return shows_b(c, al)
def refused_release(net, how):
    c = liar(net); al = refused(c); a = c.att[al]; name = ("slow", al); c.check(name, [a], c.ask(S3, "slow", lambda j: dict(al=al)), True); pts = c.ask(S3, "bpoint", lambda j: dict(al=al)); x = SLOT[a["kit"]["slot"]]
    if how == "degree": return released(c, al, c.respond(al, coefficients({j: pts[j] for j in (1, 2)}, x)))
    if how == "point": return released(c, al, c.respond(al, (0,)))
    if how == "slot": x0 = next(t for t in range(32) if not through(B, {j: pts[j] for j in (1, 2)}, t).any()); return released(c, al, c.respond(al, coefficients({1: pts[1]}, x0), slot=x0))
    if how == "twice": [must(c.H[1].respond(al=al, coef=coefficients({1: pts[1]}, x))) for _ in range(2)]; return False
    m = {j: must(c.H[j].respond(al=al, coef=coefficients({j: pts[j]}, x))) for j in (1, 2)}; m[3] = c.H[3].respond(al=al, coef=(0,)); return released(c, al, sum(m.values()))
def split(c):
    """Two honest signers hold different challenges on one attempt, which is held after its first stage."""
    a = atts(c)[0]; top(c, a); tops = {j: made_up(c, a, j) for j in S3}; sent = {j: must(c.H[j].stage(al=a)) for j in S3}; zero = np.zeros(768, np.int64); [c.H[j].take_stage(al=a, x=zero) for j in S3]
    c.last = {j: H(H(c.att[a]["d"][0], W), zero, None) for j, (W, _) in tops.items()}; return a, {j: x for j, (_, x) in tops.items()}, sent
def from_rows(c, a, cs, get):
    e = lambda j: ("at", 0, 256, low(c.att[a] | dict(c=cs[j]))); x = [join(c, e(j), {j: get(j)}) for j in (1, 2)]; return is_s2(c, x[0] - x[1], cs[2] - cs[1])
def echoes(net, how):
    c = liar(net); a, cs, sent = split(c); name = ("refusals", (a,)); c.ask(S3, "refusals", lambda j: dict(als=(a,))); c.ask(S3, "reveal", lambda j: dict(name=name, root=b"r")); en = ("echo", name)
    if how != "none":
        hs = c.ask(S3, "echo", lambda j: dict(name=name))
        for j in (1, 2):
            g, l, h = H("refusals", [c.last[j]]), 3 - j, c.H[j]; zero = ({"B": B.zero(KEY)}, b"z"); root = lambda e: H("root", en, g, tuple(hs[j] if k == j and how != "own" else seal(en, g, k, *e[k]) for k in S3)); guess = {k: zero for k in S3}
            mj = must(h.reveal(name=en, root=None if how == "first" else root(guess)))[0]
            e = guess if how in ("own", "sum") else {l: zero, 3: fitted(en, g, [mj])[0]}
            if how == "again": hs[j] = must(h.echo(name=name))
            if how in ("second", "again"): must(h.reveal(name=en, root=root(e)))
            if how == "list": h.take(name=en, entries={l: zero, 3: zero})
            must(h.take(name=en, entries=e if how == "own" else {k: v for k, v in e.items() if k != j}, **({"root": root(e)} if how == "first" else {})))
    return from_rows(c, a, cs, lambda j: must(c.H[j].claim(name=name, what=("rows", 0, "q", 0, 256))))
def early_account(net):      # the signature comes before the reveal, and tells the true entry of 260 bits from a false one
    c = liar(net); b = c.request("kit", c.all); name = ("join", b["rid"]); must(c.H[1].join(req=b["req"])); sig = must(c.H[1].account(kind="word", name=name)); m = must(c.H[1].reveal(name=name, root=b"r"))[0]["B"]
    test = lambda v: signed_by(c, 1, sig, ("word", name, None), {"B": add(term(name, b["rid"], c.all, None)["B"][2], const("B", v))}); return test(m) and not test(m ^ 1)
def guessed_key(net):      # a guess at a coefficient and the point of the cheater fix the point of holder 1, which signs if the row is zero
    c = liar(net); name = ("join", c.join(c.request("kit", c.all))["rid"]); e = ("k", c.kid, "s1", 0); p3 = point(c, e); L0, L3 = (int(lag(Fq, 1, x, (0, 3))) for x in (0, 3)); out = []
    row = lambda i, v: {"q": add(("at", i, i + 1, e), const("q", np.array([-(v * L0 + int(p3[i]) * L3) % q])))}
    for i in range(1280): out.append(must(next((v for v in range(-4, 5) if signed_by(c, 1, c.H[1].account(kind="word", name=name, rows=row(i, v)), ("word", name, None), row(i, v))), None)))
    return same(np.array(out), c.key.s1)
def pads_split(net):
    c = liar(net); a, cs, sent = split(c)
    def get(j):
        b, O = (0, (1, 2)); v = must(c.H[j].sign_pad(rid=a[0], other=3 - j, al=a, place=("low", 0, b)))[0]; return (sent[j][0, b] - (v if j == 1 else -v)) * Fq.inv(lag(Fq, 0, j, O)) % q
    return from_rows(c, a, cs, get)
def echoed(c, a):
    name = ("refusals", (a,)); g = H("refusals", [c.att[a]["d"][-1]]); c.ask(S3, "refusals", lambda j: dict(als=(a,))); c.ask(S3, "reveal", lambda j: dict(name=name, root=b"r")); c.echo(("echo", name), g, S3, c.ask(S3, "echo", lambda j: dict(name=name))); return name
def held_one(c): a = atts(c)[0]; opened(c, a); c.reply(a, 0, np.zeros(768, np.int64), None); return a
def claims(net, how):
    c = liar(net); a = held_one(c); name = echoed(c, a); ask = lambda *w, **k: must(c.H[1].claim(name=name, what=w, **k))
    if how == "summand": ch = c.att[a]["c"]; return same(divide(join(c, ("poly", ch, ("k", c.kid, "s2", 0)), {1: ask("summand", 0, "s2")}), ch), c.key.s2)
    if how == "weights": ask("part", 0, "q", 0, 256, seed=b"w"); return False
    if how == "unopened":
        x = join(c, ("at", 768, 1024, low(c.att[a])), {1: ask("rows", 0, "q", 768, 1024)}) if len(ask("rows", 0, "q", 768, 1024)) else must(None)
        b = atts(c, plan=[(c.nonces(c.all, 1)[0], None, c.att[a]["items"][2])])[0]; opened(c, b, b"n"); c.reply(b, 0, np.full(768, 99999), None)
        return twice(c, a, x, c.att[a]["c"], b, c.stage(b, 1, c.kit(S3))[0][:256], 768)
def pads_of_release(c):
    S = (2, 3, 4); al = refused(c, S); c.fast(al); a = c.att[al]; name = ("slow", al); vw = a["d"][-1]; hs = c.ask(S, "slow", lambda j: dict(al=al)); c.ask(S, "reveal", lambda j: dict(name=name, root=b"r")); c.echo(("echo", name), vw, S, c.ask(S, "echo", lambda j: dict(name=name)))
    p = must(c.H[4].claim(name=name, what=("pads", 0, (S, "q", 1280, ("response", vw))))); return same((a["fast"][4][1] + p[2] + p[3]) % q, c.H[4].att[al]["z"])
def run_echo(net):
    c = liar(net); b = c.batch("non", c.all, count=1); name, eu = c.start_run(b, c.all); c.end_run(b, c.all, name, eu); t = ("ucheck", name); c.echo(("echo", t), H("chain", name, eu), c.all, c.ask(c.all, "echo", lambda j: dict(name=t)))
    return top_term(c, b, {j: must(c.H[j].claim(name=t, what=("row", 0))) for j in S3})
def lists_of(net, how):
    c = liar(net); two = c.kid
    if how == "kid": c.keygen(); a = held_one(c); c.kid, two = two, c.kid; c.take_key(KEYS[0].rho, KEYS[0].t); b = held_one(c)
    else: a = held_one(c); b = held_one(c) if how != "S" else (lambda x: (opened(c, x), c.reply(x, 0, np.zeros(768, np.int64), None), x)[2])(atts(c, (1, 3, 4))[0])
    if how == "open": b = atts(c)[0]; opened(c, b)
    als = dict(empty=(), repeat=(a, a), many=(a, b) + tuple(held_one(c) for _ in range(3 * (how == "many"))), open=(b,)).get(how, (a, b)); h1 = must(c.H[1].refusals(als=als))
    if how == "twice": must(c.H[1].refusals(als=(a,)))
    if how == "list": n = ("refusals", als); c.tally(n, H("refusals", [c.att[x]["d"][-1] for x in als]), S3, {1: h1} | c.ask((2, 3), "refusals", lambda j: dict(als=als)), {"B": B.zero(16), "q": Fq.zero(3)})
    return False
def opens_key(c, out): return same(join(c, value(pairkey(c.kid, 1, 2)), {4: must(out)}), point(c, pairkey(c.kid, 1, 2), 1))
def keys(net, how):
    c = liar(net); a = held_one(c); name = echoed(c, a); spot, lab = ("low", 0, 0), ("low", c.att[a]["at"][0], 0, 0, (1, 2)); [c.H[j].claim(name=name, what=("pads", 0, spot)) for j in (1, 2)]
    sg = {j: (j, *must(c.H[j].sign_pad(rid=a[0], other=3 - j, al=a, place=spot))) for j in (1, 2)}; msg = dict(kid=c.kid, rid=a[0], pair=(1, 2), ring="q", n=256, label=lab); D = dispute(net, a[0], (1, 2), "q", 256, lab); v = sg[1][1]
    by3 = lambda D, x: (3, x, c.H[3].sign(c.kid, "claim", D, x))
    signed = dict(same=[sg[1], sg[2]], unsigned=[sg[1], (2, v + 1, b"x")], stranger=[sg[1], by3(D, v + 1)])[how]; return opens_key(c, c.H[4].key(**msg, signed=signed))
def copied_digest(net):      # among seven, cheaters 1 and 4 open their own key under the label and the digest of the pair (2, 4), and a judge reads it as the key of this pair
    c = liar(net, N=7, f=2, bad=(1, 4)); b = c.rounds(c.join(c.request("kit", c.all))); rid = b["rid"]; must(c.H[2].open(rid=rid)); must(c.H[2].dead(rid=rid, what=("pads",))); v, sig = must(c.H[2].sign_pad(rid=rid, other=4))
    m = dict(rid=rid, ring="q", n=4, label=("pad", 1, rid, (2, 4))); D = dispute(net, rid, (2, 4), "q", 4, m["label"]); two = [(j, x, c.H[j].sign(c.kid, "claim", D, x)) for j, x in ((1, v), (4, (v + 1) % q))]
    entries = [(l, *must(c.H[l].key(kid=c.kid, pair=(1, 4), signed=two, D=D, seal=True, **m))) for l in (1, 3, 4, 5, 6)]
    return 2 in (Judge(net, c.p, c.kid, c.su).on_key(pair=(2, 4), claim=(2, v, sig), entries=entries, **m) or ())
def signed_pads(c, asks, label):
    sg = []
    for j, other, a, name, at in asks: must(c.H[j].claim(name=name, what=("pads", 0, at))); sg.append((j, *must(c.H[j].sign_pad(rid=a[0], other=other, al=a, place=at))))
    return opens_key(c, c.H[4].key(kid=c.kid, rid=a[0], pair=(1, 2), ring="q", n=256, label=label, signed=sg))
def two_labels(net):
    c = liar(net); a, b = atts(c, n=2)
    for x in (a, b): opened(c, x); c.reply(x, 0, np.zeros(768, np.int64), None)
    return signed_pads(c, [(1, 2, a, echoed(c, a), ("low", 0, 0)), (2, 1, b, echoed(c, b), ("low", 0, 0))], ("low", c.att[a]["at"][0], 0, 0, (1, 2)))
def batch_pads(net, sent=True):      # pads of round 1 in a dead batch: holder 1 signs the one that it shares with the cheater, or no round has run
    c = liar(net); b = c.join(c.request("kit", c.all)); rid, sg = b["rid"], []
    if sent: c.rounds(b)
    for j, other in ((1, 3 if sent else 2), (2, 1)): must(c.H[j].open(rid=rid)); must(c.H[j].dead(rid=rid, what=("pads",))); sg.append((j, *must(c.H[j].sign_pad(rid=rid, other=other))))
    return opens_key(c, c.H[4].key(kid=c.kid, rid=rid, pair=(1, 2), ring="q", n=4, label=("pad", 1, rid, (1, 2)), signed=sg))
def two_blocks(net):      # among seven, holders 2 and 3 open two blocks together, each beside one cheater
    c = liar(net, N=7, f=2, bad=(1, 4)); S = (1, 2, 3, 4, 5); a = atts(c, S)[0]; top(c, a); W, c2 = made_up(c, a, 2); m = must(c.H[2].stage(al=a)); d = H(c.att[a]["d"][0], W); x = point(c, low(c.att[a] | dict(c=c2)), 2); out, true = [], []
    for (b, (lo, hi), O), l in zip(c.p.blocks(S, 0), (1, 4)):
        pad = stream(point(c, pairkey(c.kid, 2, l), l), "q", hi - lo, spot(net, "low", d, 0, b), 2, l, (c.kid, c.su)); out.append((m[0, b] - (pad if 2 < l else -pad))[:150]); true.append(lag(Fq, 0, 2, O) * x[lo:lo + 150])
    return same((out[0] - out[1]) % q, (true[0] - true[1]) % q)
def one_end(net):
    c = liar(net); lab = ("pad", 1, b"r", (1, 3)); D = dispute(net, b"r", (1, 3), "q", 4, lab); s = [(3, x, c.H[3].sign(c.kid, "claim", D, x)) for x in (Fq.zero(4), Fq.zero(4) + 1)]; must(c.H[4].key(kid=c.kid, rid=b"r", pair=(1, 3), ring="q", n=4, label=lab, signed=s)); return False
def audits(net, how):
    c = liar(net)
    if how == "top": a = atts(c)[0]; x = opened(c, a); return known(c, audited(c, a), a, x)
    if how == "drop": a = atts(c)[0]; xi = audited(c, a); b = atts(c, plan=[(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)])[0]; return known(c, xi, b, opened(c, b))
    if how == "nonce": a = atts(c)[0]; atts(c, plan=[(c.att[a]["items"][0], None, None)]); c.opening(a, 0); return False
    a = atts(c)[0]; must(c.H[1].audit(al=a, i=0)); v = must(c.H[1].opening(al=a)); y, yp = noise(c.p, *a, 1, v["kappa"], v["a"]); pad = sum(stream(k, "q", 1536, ("term", *a), 1, l, 0) for l, k in v["keys"].items())
    one = -16 * (c.att[a]["b"]["got"][1]["cells"][0] * OM + v["low"] - mat_vec(c.A, y, ZETAS) - yp - pad - G2 - number(v["u"]) * inv16) % q * Fq.inv(lag(Fq, 0, 1, S3)) % q; xi = join(c, c.att[a]["xi"], {1: one})
    b = atts(c, (2, 3, 4), (2, 3, 4), [(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)])[0]; return known(c, xi, b, opened(c, b))
def beside(c):
    """Attempt 0 of a batch is audited on index 0, and another one of this batch releases in the slow form."""
    for _ in range(8):
        als = atts(c, n=4); cl = c.opening(als[0], 0)
        for al in als[1:]:
            if c.told(al, top(c, al)) and c.reply(al, 0, *c.stage(al, 0)) and c.reply(al, 1, *c.stage(al, 1, c.kit(S3))) and (z := c.slow(al)) is not None: return als, cl, al, z
    raise Unlucky
def indices(net, how):
    c = liar(net); als, cl, b, z = beside(c); a = als[0]
    if how in ("used", "range", "marks"):
        if how == "marks": [h.close(al=x) for h in c.H.values() for x in als[1:] if x != b and x in h.att]
        got = c.ask(S3, "show", lambda j: dict(al=b, i=-c.p.idx if how == "range" else 0))      # an index below zero wraps, and reads the list at 0
        y = sum(got[j]["list"] + noise(c.p, *a, j, v["kappa"], v["a"])[0] - v["list"] for j, v in cl.items()); return is_s1(c, divide((z - y) % q, c.att[b]["c"]))
    c.ask(S3, "sums", lambda j: dict(al=a, seed=b"s")); h = H("weights", ("audit", a, 0), b"s")
    if how == "index":
        got = c.ask(S3, "show", lambda j: dict(al=b, i=1)); mu = sum(join(c, ("W", 3, h, value(cover(a[0], l, 1))), {1: must(c.H[1].single(al=a, what=("list", l), i=1))}) for l in S3); w = weigh("q", 3, 1280, h)
        return same((dot(Fq, w, (z - sum(v["list"] for v in got.values())) % q) - mu) % q, dot(Fq, w, times(c.att[b]["c"], c.key.s1) % q))
    if how == "twice": must(c.H[1].sums(al=a, seed=b"t")); return False
    if how == "opening": must(c.H[1].opening(al=a)); return False
    if how == "owner": must(c.H[1].single(al=a, what=("noise", 4))); return False
    if how == "lists": must(c.H[1].show(al=b, i=1)); must(c.H[1].show(al=b, i=2)); return False
def noise_keys(net):      # single points of an audit, on the noise keys of an attempt that has released
    c, got = liar(net), []
    for _ in range(2):
        als, cl, b, z = beside(c); a = als[0]; c.ask(S3, "sums", lambda j: dict(al=a, seed=b"s")); ks = {l: join(c, value(kappa(*b, l)), {1: must(c.H[1].single(al=a, what=("noise", l), a=b[1]))}) for l in S3}
        got.append((c.att[b]["c"], z - sum(noise(c.p, *b, l, k, np.zeros(1280, np.int64))[0] for l, k in ks.items())))
    return bare(c, got)
def out_of_order(net, how):
    c = liar(net); a = atts(c)[0]
    if how == "list": must(c.H[1].show(al=a, i=0)); return False
    if how == "seal": v = must(c.H[1].seal(al=a, what="opened"))[0]; return same(v["kappa"], point(c, kappa(*a, 1), 1))
    c.echo(("audit", a, 0), c.att[a]["b"]["g"], S3, c.ask(S3, "audit", lambda j: dict(al=a, i=0))); must(c.H[1].sums(al=a, seed=b"s") if how == "sums" else c.H[1].single(al=a, what=("noise", 1))); return False
def answered(c):
    while True:
        al = till(c)
        if c.slow(al) is not None: return al
def sketches(net, how):
    c = liar(net); al = answered(c); a = c.att[al]; vx = a["vx"]
    if how == "early": must(c.H[1].sketch(al=al, dl=b"1")); return False
    c.ask(S3, "show", lambda j: dict(al=al, i=0)); sk = {j: must(c.H[j].sketch(al=al, dl=b"1" if j == 1 or how in ("value", "pair") else b"2")) for j in (1, 2)}
    if how == "twice": must(c.H[1].sketch(al=al, dl=b"2")); return False
    if how == "mask":
        w = (weigh("q", 3, 1280, (vx, b"1")) - weigh("q", 3, 1280, (vx, b"2"))) % q; m13 = stream(point(c, pairkey(c.kid, 1, 3)), "q", 1280, ("mask2", vx), 1, 3, (c.kid, c.su))
        return same((dot(Fq, w, (a["m"][1] - m13) % q) - sk[1][2] + sk[2][1]) % q, dot(Fq, w, c.H[1].att[al]["z"]))
    if how == "pair": sg = [(1, *must(c.H[1].sign_sketch(al=al, other=3))), (2, *must(c.H[2].sign_sketch(al=al, other=1)))]
    else: sg = [(j, *must(c.H[j].sign_sketch(al=al, other=3 - j, **({"value": sk[2][1] + 1} if how == "value" and j == 2 else {})))) for j in (1, 2)]
    return opens_key(c, must(c.H[4].pair(kid=c.kid, pair=(1, 2), vx=vx, dl=b"1", signed=sg))[0])
def two_views(net):      # one dl on two attempts
    c = liar(net); seen, true = [], []
    for i in range(2):
        al = answered(c); a = c.att[al]; vx = a["vx"]; c.ask(S3, "show", lambda j: dict(al=al, i=i)); sk = must(c.H[1].sketch(al=al, dl=b"1"))[2]; w = weigh("q", 3, 1280, (vx, b"1"))
        m13 = stream(point(c, pairkey(c.kid, 1, 3)), "q", 1280, ("mask2", vx), 1, 3, (c.kid, c.su)); seen.append(dot(Fq, w, (a["m"][1] - m13) % q) - sk); true.append(dot(Fq, w, c.H[1].att[al]["z"]))
    return same((seen[0] - seen[1]) % q, (true[0] - true[1]) % q)
def accounts(net, how):
    c = liar(net); e = ("k", c.kid, "s1", 0); ask = lambda sm, l: must(c.H[l].answer(sm=sm, sig=c.H[3].sign(c.kid, "summary", digest(net, sm))))
    if how == "unsigned": return read_key(c, 4, b"no key")
    if how == "vk": sk, vk = net.pair("sig"); return read_key(c, 4, sk, vk=vk)
    if how == "statement":
        b = c.join(c.request("kit", c.all)); name = ("join", b["rid"]); sig = must(c.H[4].account(kind="word", name=name, rows={"q": e})); sm = summary(net, c.kid, 4, ("word", name, None), {"q": e}); out = must(c.H[1].answer(sm=sm, sig=sig))
        return "q" in out and same(join(c, ("W", 3, sm["h0"], e), {1: (out["q"] - At(net, c.H[3].at(c.kid).seeds, 1, 4).veil(Fq, ("veil", "q", 4, digest(net, sm)), 3)) % q}), dot(Fq, weigh("q", 3, 1280, sm["h0"]), c.key.s1 % q))
    if how == "word": a = held_one(c); n = ("refusals", (a,)); c.H[1].refusals(als=(a,)); c.H[1].reveal(name=n, root=b"r"); must(c.H[1].account(kind="word", name=n)); return False
    if how == "kid": one = c.kid; c.keygen(); ask(summary(net, c.kid, 3, "x", {"q": ("k", one, "s1", 0)}), 1); return False
    sm = summary(net, c.kid, 3, "x", {"q": e}); w = ("W", 3, sm["h0"], e); true = dot(Fq, weigh("q", 3, 1280, sm["h0"]), c.key.s1 % q)
    if how == "rows": zero = sm | dict(rows={"q": ("*", 0, e)}); return same(join(c, w, {1: (ask(sm, 1)["q"] - ask(zero, 1)["q"]) % q}), true)
    if how == "veil":      # a summary whose one row reads the veil of another summary; the play asks it once and has no further goal
        h = digest(net, sm); v = draw("q", ("veil", "q", 3, h), 3, True, (1, 2, 4)); two = summary(net, c.kid, 3, "y", {"q": v}); ask(two, 1); return False
    k = 3; sm = summary(net, c.kid, 3, "x", {"B": ("at", 0, k, e + ("B",))}); got = {l: ask(sm, l)["B"] for l in (1, 2, 4)}; w = weigh("B", 16, k, sm["h0"]); fits_ = []      # stored points modulo q, read as bits
    for t in range(2**(3 * k)):
        bit = {l: np.array([t >> k * n + i & 1 for i in range(k)], np.uint8) for n, l in enumerate(got)}; x = {l: B.mul(got[l] ^ dot(B, w, bit[l]), B.inv(lag(B, l, 0, (0, 3)))) for l in got}
        if same(x[1], x[2]) and same(x[1], x[4]): fits_.append(bit)
    return len(fits_) == 1 and all(same(fits_[0][l], (c.H[l].keys[c.kid]["pts"]["s1", 0][:k] % 2).astype(np.uint8)) for l in got)
def other_ring(net, drawn):
    """Points modulo q in a row modulo P, on eight places. One veil hides one unknown, and three honest answers rule out false values. At a drawn wire the true value stands among nine guesses."""
    c = liar(net); e0 = c.att[atts(c)[0]]["xi"][1] if drawn else ("k", c.kid, "s1", 0); true = At(net, net.eng.setups[c.su], None)(e0) if drawn else c.key.s1 % q
    L0, L3 = ({l: int(lag(Fq, l, x, (0, 3))) for l in (1, 2, 4)} for x in (0, 3))
    for i in range(8):
        left, e = {int(true[i])} | ({int(v) for v in net.rng.integers(0, q, 8)} if drawn else {v % q for v in range(-4, 5)}), ("at", i, i + 1, e0); p3 = int(point(c, e)[0])
        for k in range(30):
            sm = summary(net, c.kid, 3, ("x", k), {"P": e}); sig = c.H[3].sign(c.kid, "summary", digest(net, sm)); got = {l: must(c.H[l].answer(sm=sm, sig=sig))["P"] for l in (1, 2, 4)}
            for t, w in enumerate(np.ravel(weigh("q", 2, 1, sm["h0"]))):
                y = lambda v, l: int(w) * ((v * L0[l] + p3 * L3[l]) % q) % q - int(got[l][t])
                left = {v for v in left if (y(v, 1) - 2 * y(v, 2)) % P == 0 == (y(v, 2) + y(v, 4)) % P}
            if len(left) < 2: break
        if left != {int(true[i])}: return False
    return True
def tagged(net): c = liar(net); lab = ("pad", 1, b"r"); sm = summary(net, c.kid, 3, "x", {"q": const("q", Fq.zero(3))}); must(c.H[1].answer(sm=sm, sig=c.H[3].sign(c.kid, "value", digest(net, sm)))); return False
def range_D(net):      # true values, and D + P for D, until an attempt whose test refuses
    c = liar(net); c.coin = 0
    for _ in range(30):
        al = masked_once(c, S3, None)[0]; x, D = c.stage(al, 1, c.kit(S3)); refuses = net_at(c)(verdict(c.att[al] | dict(D=D))).any()
        if c.reply(al, 1, x, D + P) and refuses: return release(c, al) is not None
    raise Unlucky
def given_up(net): c = liar(net); al = till(c); n = ("slow", al); c.check(n, [c.att[al]], c.ask(S3, "slow", lambda j: dict(al=al)), True); must(c.H[1].echo(name=n)); must(c.H[1].bpoint(al=al)); return False

TABLE_C = [
    ("root first", "a reveal after the root: s2", [P_(echoes, "first")]), ("one root", "one root: s2", [P_(echoes, "second")]), ("own entry", "the own entry: s2", [P_(echoes, "own")]), ("root test", "the test of the root: s2", [P_(echoes, "root")]), ("sum zero", "the sum: s2", [P_(echoes, "sum")]),
    ("approval", "an approval: a forgery", [P_(forged, "none")]), ("approval S", "for this S: the same", [P_(forged, "S")]), ("approval kid", "for this kid: the same", [P_(forged, "kid")]), ("form M", "M' is formed: the same", [P_(forged, "mp")]),
    ("form mu", "mu is formed: the same", [P_(forged, "mu")]), ("context", "a context under 256 bytes: the same", [P_(forged, "long")]), ("ready", "a ready attempt: steered", [P_(steered, "again")]), ("form c", "c is formed: steered", [P_(steered, "c")]),
    ("J from the record", "J from the record: steered", [P_(steered, "J")]), ("admitted challenge", "an admitted challenge: a release under another", [P_(steered, "gmax")]), ("mark at Top", "the mark at Top: s2", [P_(reopen, S3)]), ("tokens", "tokens fit their notes: s2", [P_(reopen, (2, 3), lambda t: t | {1: b"x"})]),
    ("count of tokens", "one token for each signer: s2", [P_(reopen, (2, 3))]), ("next stage, all stages", "stages in order, and all before Release: a release with a stage unopened", [P_(skipped)]),
    ("kit free", "a free kit: a difference of two T", [P_(kits, "free")]), ("mark on a kit", "the mark on a kit: the same", [P_(kits, "free")]), ("kit held", "a held kit: the same", [P_(kits, "held")]), ("kit in the digest", "the kit in the digest: a sum of three T", [P_(kits, "split")]),
    ("window", "the window: outside", [P_(outside)]), ("line from the item", "the line from the item: outside", [P_(wide_line)]), ("fast state, nonce bound, close erases y", "an open attempt with a bound nonce, and a close erases y and the kit, fast form: outside", [P_(after_window, "fast")]),
    ("slow state, nonce bound, close erases y", "the same, slow form: outside", [P_(after_window, "slow")]), ("mark on a nonce", "the mark on a nonce: a second release on it", [P_(two_releases)]), ("keepers from S", "keepers from S: refused", [P_(no_keeper, keepers=(1,))]),
    ("slow once", "one (S1): the verdict on a false D", [P_(verdicts, "again")]), ("b after pass", "(S3) on a pass: the same", [P_(verdicts, "none")]), ("echo after reveal, given up", "the echo after the reveal, and giving up: the same", [P_(verdicts, "claims")]),
    ("after b", "(S4) after (S3): the verdict on a false D, by 32 tries", [P_(verdicts, "guess")]), ("count of coefficients", "f coefficients: refused", [P_(refused_release, "degree")]), ("own point", "the own point: refused", [P_(refused_release, "point")]),
    ("slot of the kit", "the slot from the record: refused", [P_(refused_release, "slot")]), ("polynomial in masks", "the polynomial in the masks: refused", [P_(refused_release, "split")])]
TABLE_DE = [
    ("rows with a reply", "rows with a reply only: s2", [P_(claims, "unopened")]), ("echo kind", "an echo of (S1) or of refusals only: 256 products of x and s1", [P_(run_echo)]), ("echo once", "one echo for a tally: s2", [P_(echoes, "again")]), ("claim after echo", "claims after the echo: s2", [P_(echoes, "none")]),
    ("whole rows", "whole rows: s2", [P_(claims, "summand")]), ("pads of rows", "pads of rows only: the response of an honest signer on a refused test", [P_(lambda n: pads_of_release(liar(n)))]), ("claimed value", "a signature on a claimed pad only: s2", [P_(pads_split)]),
    ("audit state", "no audit after Top: s2", [P_(audits, "top")]), ("drop at an audit", "the drop at an audit: s2", [P_(audits, "drop")]), ("audit pass", "(A2) on the pass: s2", [P_(audits, "alone")]),
    ("unused index", "an unused index: s1", [P_(indices, "used")]), ("range of the index", "its range: s1", [P_(indices, "range")]), ("marks on indices last", "marks last while an attempt is held: s1", [P_(indices, "marks")]),
    ("this attempt", "points for this attempt: c s1 up to 3 from one release, and s1 from two", [P_(noise_keys)]), ("this index", "for this index: sums of c s1", [P_(indices, "index")]), ("dl in sketches", "dl in the mask of a sketch: sums of an honest response", [P_(sketches, "mask")]),
    ("view in sketches", "the view in it: a difference of such sums on two responses", [P_(two_views)]),
    ("sent sketch", "a sent sketch: a key of two honest signers", [P_(sketches, "value")]), ("dl in the digest", "dl in the digest: the same", [P_(sketches, "dl")]), ("pair in the digest", "the pair in the digest: the same", [P_(sketches, "pair")]),
    ("own statement", "the own statement: the verdict on a false D, by 32 tries; s1, by nine tries a coefficient", [P_(verdicts, "rows"), P_(guessed_key)]),
    ("own statement, zero rows", "and rows that are zero on the own points: sums of s1", [P_(accounts, "statement")]), ("sent values", "sent values: the verdict on a false D", [P_(verdicts, "account")]),
    ("seal sent", "a signature on a sent (A2): the noise key of a ready attempt", [P_(out_of_order, "seal")]), ("signed summary", "a signed summary: sums of s1", [P_(accounts, "unsigned")]), ("key of the prover", "the key from the profile: the same", [P_(accounts, "vk")]),
    ("rows in the summary", "all rows in the summary: the same", [P_(accounts, "rows")]), ("ring of a stored point", "the ring of a stored point: bits of honest points of s1; coefficients of s1", [P_(accounts, "ring"), P_(other_ring, False)]),
    ("ring of a drawn wire", "the ring of a drawn wire: a test of guesses at xi' of a ready attempt", [P_(other_ring, True)]),
    ("two signatures", "two signatures: a key of two honest holders", [P_(keys, "unsigned")]), ("ends are members", "by members: the same", [P_(keys, "stranger")]), ("different values", "on different values: the same", [P_(keys, "same")]),
    ("label in D", "the whole label in D: the same", [P_(two_labels)]), ("set in D, label in D", "the set and the label in D, on pads of a batch: the same", [P_(batch_pads)]), ("form the digest", "a formed digest at a holder: an honest holder is named", [P_(copied_digest)]),
    ("set in D", "the set in D: the same", [P_(copied_digest)]), ("block in pads", "the block in pads: a difference of points of an honest signer under a split view", [P_(two_blocks)]),
    ("account after reveal", "an account of a word after the reveal: a signature before it tests a guess at the entry", [P_(early_account)])]
IDLE_CE = [
    ("one list", "one list", [P_(echoes, "list")]), ("next stage", "the order of stages alone", [P_(skipped)]), ("all stages", "all stages alone", [P_(skipped)]), ("range of D", "the range of D", [P_(range_D)]), ("fast state", "the state alone, fast form", [P_(after_window, "fast")]),
    ("slow state", "the state alone, slow form", [P_(after_window, "slow"), P_(verdicts, "no fast form")]), ("close erases y", "the erasure of y and the kit alone", [P_(after_window, "fast"), P_(after_window, "slow")]), ("echo after reveal", "the echo after the reveal alone", [P_(verdicts, "claims")]), ("given up", "giving up alone", [P_(verdicts, "claims"), P_(given_up)]),
    ("respond once", "one (S4)", [P_(refused_release, "twice")]), ("count of refusals", "one to four refusals", [P_(lists_of, "many"), P_(lists_of, "empty")]), ("refusals distinct", "each once", [P_(lists_of, "repeat")]), ("refusals held", "held ones", [P_(lists_of, "open")]),
    ("audited once", "in one audit", [P_(lists_of, "twice")]), ("one S", "of one S", [P_(lists_of, "S")]), ("one kid", "of one kid", [P_(lists_of, "kid")]), ("no list", "no list", [P_(lists_of, "list")]),
    ("weights of claims", "formed weights", [P_(claims, "weights")]), ("audit nonce", "a bound nonce at an audit", [P_(audits, "nonce")]), ("opening once", "one (A2)", [P_(indices, "opening")]), ("sums after opening", "(A3) after (A2)", [P_(out_of_order, "sums")]),
    ("sums once", "one (A3)", [P_(indices, "twice")]), ("single after sums", "single points after (A3)", [P_(out_of_order, "single")]), ("owner in S", "owners in S", [P_(indices, "owner")]), ("list after response", "(D1) after (S4)", [P_(out_of_order, "list")]),
    ("list once", "one (D1)", [P_(indices, "lists")]), ("sketch after list", "(D2) after (D1)", [P_(sketches, "early")]), ("sketch once", "one (D2)", [P_(sketches, "twice")]), ("word of an echo", "accounts of words in echoes only", [P_(accounts, "word")]),
    ("no veil", "no veil in a description", [P_(accounts, "veil")]), ("kid of descriptions", "the kid of descriptions", [P_(accounts, "kid")]), ("sent pads", "claims on sent pads only", [P_(batch_pads, False)]), ("distinct ends", "distinct ends", [P_(one_end)]), ("tags", "tags in signatures", [P_(tagged)]),
    ("zero rows", "rows that are zero alone", [P_(accounts, "statement")])]
