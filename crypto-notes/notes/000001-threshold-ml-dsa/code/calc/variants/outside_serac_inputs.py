"""Serac for outside signers (proofs/outside-serac.md): parties that take messages, at full size, and one play for each tested row of Tables A to D.

Run:  python3 outside_serac_inputs.py   (about three minutes)

The parties are in _outside_serac_parties.py. Honest runs sign for OpenSSL's verifier. In a play the coordinator lies, beside h corrupt helpers and T - 1 corrupt holders.
Unless a play says otherwise there are three helpers and four holders, of whom three sign. A play reads messages and the state of corrupt parties, and the ideal part only to judge.
"""
import sys

from _outside_serac_parties import *

E2, E4 = [[0, 1, 1, 1], [1, -1, 0, 1]], [[0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 1, 1, -1, -1, 0, 0, 0], [1, -1, -1, 0, 0, 0, 0, 1, 1]]
TWO = dict(r2=10, E=E2, nb=2, stages=(5, 18))
valid = lambda w: any(not x.corrupt and any(r["kid"] == w.kid for r in x.recs.values()) for x in w.J.values())
point = lambda w, a=1, v="s1": w.A[a].keys[w.kid]["pts"][v][0]
is_key = lambda w, pts: same(w.weigh("q", pts, 1)[0], w.key.s1 % Q)
true = lambda w, ps: w.p.inside(ps, 16 * BETA)
shift = lambda w, al: 16 * w.p.om * w.att[al]["J"]
over = lambda a, c: centre(intt(ntt(a % Q) * inverse(ntt(16 * c % Q)) % Q))
s2_from = lambda w, a1, p1, a2, p2: same(over(p1 - shift(w, a1) - p2 + shift(w, a2), w.att[a2]["c"] - w.att[a1]["c"]), w.key.s2[:len(p1)])
T_of = lambda w, al: w.p.number(w.att[al]["c"], w.net.eng.items[w.att[al]["nonce"]]["u"], w.key.gam[:128] % P, 0)[0]
lock = lambda w, v: plus(dict(lam="P", lam2="2")[v], [raw(dict(lam="P", lam2="2")[v], ENROL[v][1], "F", k, "lock", w.kid, U, v) for U, k in w.net.eng.setups[w.su]["seeds"].items()])
passes = lambda w, al, D: bool(w.p.cells(D)[w.net.eng.items[w.att[al]["kit"]]["cell"]])
def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except Stop: return False
    return run
def known(w, a, S, kind, shape, lab, by=None):
    """The streams of helper a with the corrupt members of S."""
    who = lambda j: w.A[j[1]] if isinstance(j, tuple) else (by or w.J)[j]
    return plus(kind, [raw(kind, shape, "F", who(j).layer(w.kid, w.rec["run"], ("a", a)), *lab, kind, a, j) for j in S if who(j).corrupt])
def bare(w, S, v="s1", by=None, **more):
    """An honest sender and its row of enrolment, with all known streams taken off."""
    kd, sh, i = ENROL[v]; a = max(w.p.senders(S)[i]); row = must(w.A[a].enrol(kid=w.kid, S=S, **more))[v]
    return a, plus(kd, [row, known(w, a, S, kd, sh, enrolled(w.net, w.kid, S, v), by)])
def tries(w, n, msg=b"x", want=None, keep=True, **more):
    """Attempts up to their whole low part. want picks those inside or outside the window. A nonce serves again if nobody opened."""
    w.approve(msg, more.get("S")); nonce = None
    for _ in range(n):
        al = w.attempt(nonce, **more); nonce = w.att[al]["nonce"] if keep else None
        try: w.begin(al, msg)
        except Stop: continue
        ps = w.low(al)
        if want is None or true(w, ps) == want:
            yield al, ps
            if w.J[0].items[w.att[al]["nonce"]]["st"][0] == "spent": nonce = None
        w.end(al)
def first(w, **k): return must(next(tries(w, 40, **k), None))
def begun(w, nonce=None, blocks=None, S=None):
    """An attempt on these items whose challenge is admitted."""
    for _ in range(6):
        al = w.attempt(nonce, blocks, S)
        try: w.begin(al, b"x"); return al
        except Stop: w.end(al)
    raise Stop
def strangers(w, helpers):
    """A second committee: other helpers for the same holders, or the same helpers for other holders. All new parties are corrupt."""
    new = lambda C, role, n, at: {i: C(w.net, (role, i), True) for i in range(at, at + n)}
    B = World(w.net, helpers=new(Helper, "a", 3, 1), holders=w.J, start=False) if helpers else World(w.net, helpers=w.A, holders=new(Holder, "j", 4, 0), start=False)
    B.run = B.pairs(); return B
def copied(w):
    B = strangers(w, True); B.su = B.setup(); B.keygen(kid=w.kid); return B


def twin(net, how):
    J = {j: Holder(net, ("j", j), j > 1) for j in range(4)}; A = {a: Helper(net, ("a", a), a == 1) for a in (1, 3)}; x = J[3] if how == "lists" else A[1]
    w = World(net, helpers={1: A[1], 2: Helper(net, ("a", 2), True, ((x.dk, x.ek), net.pair("sig"))), 3: A[3]}, holders=J)
    return valid(w) and is_key(w, {a: point(w, a) for a in (1, 2)})
def empty(net): w = World(net, bad=False, T=0); return valid(w) and is_key(w, {a: must(w.A[a].enrol(kid=w.kid, S=()))["s1"] for a in w.p.senders(())[0]})
def read(net, par={}, **more):
    """A corrupt maker reads its own token in K after a false D."""
    w, seen = World(net, **par), []
    for al, ps in tries(w, 60, want=True, keep=False, maker=1, **more):
        D = (w.mask(al) + int(net.rng.integers(1, P))) % P; s = w.answer(al, w.open(al, ps, D)); seen.append((same(s[2][0], w.A[1].kept[al]["tk"][2]), passes(w, al, D)))
        if len(seen) == 8: break
    return all(a == b for a, b in seen) and len({b for _, b in seen}) == 2
def unmasked(net, how):
    w = World(net, short=int(how == "profile")); al, _ = first(w)
    if how == "profile":
        kit = w.get("kit", fit=lambda n: w.p.senders(w.p.bundle(n)[0])[0] == (1,)); return (w.mask(al, kit) - w.A[1].kept[kit[0]]["items"][kit[2] - 1]["r"][0, 0] - T_of(w, al)) % P == 0
    kit = w.get("kit"); D = w.mask(al, kit, senders=(1,)) - w.of_kit(kit, "r")[0]; lab = label(net, w.p.bundle(kit)[0], "r")
    return (D - sum(w.A[1].rs(w.A[1].keys[w.kid], j, "P", (1,), lab)[0] for j in w.S) - T_of(w, al)) % P == 0
def outside(net, how):
    """A response opens though the true low part lies outside the window."""
    w = World(net, margin=0 if how == "profile" else 16 * BETA, start=how != "record"); t = None
    if how == "record": w.run = w.pairs(); w.su = w.setup(); w.keygen()
    if how in ("record", "request"): t = (w.key.t1 << D_) + net.rng.integers(-4095, 4096, (6, 256)); t %= Q
    if how == "record": w.records(t=t)
    for al, ps in tries(w, 60, want=False):
        told = ps if t is None else (ps + 16 * mul(w.att[al]["c"], w.key.t - t)) % Q
        if how == "screens": e = w.open(al, np.clip(ps, w.p.lo0 + w.p.margin, w.p.hi0 - w.p.margin - 1), w.mask(al)); z = w.response(al, w.answer(al, [0 * e[0], e[1], e[2]]), ps)
        elif how == "plain" or w.p.inside(told): z = w.response(al, w.answer(al, w.open(al, told, w.mask(al), t if how == "request" else None)), ps)
        else: continue
        if z is not None: return True
        if how == "screens" and w.count["att"] > 9: return False
def other_window(net):
    w = World(net, start=False, E=E4); B = w.profile(**SMALL); w.run = w.pairs(); w.su = w.setup(); w.keygen(); w.records(prof=B.hash)
    return any(B.inside(ps) and w.finish(al, ps) is not None for al, ps in tries(w, 1500, want=False))
def quiet(net):
    w = World(net, noise=1e-10); net.quiet, step_ = True, w.p.k * Q / 2 ** 17
    for al, ps in tries(w, 40, want=True):
        z = w.finish(al, ps)
        if z is not None: return np.abs(z - np.rint(z / step_) * step_ - centre(mul(w.att[al]["c"], w.key.s1))).max() < 4
def stand_in(net):
    w = World(net, start=False); p, a, x = w.p, ("a", max(w.p.senders(w.S)[0])), ("j", 0); f = Holder(net, "stand-in", True); f.profs[p.hash] = (p, x)
    salts = {v: y.run_salt(prof=p.hash) for v, y in w.all.items()}; f.run_salt(prof=p.hash); out = f.run_name(salts=salts)
    cts = {v: must(y.run_name(salts=salts, **({"keys": p.all | {x: f.key}} if v == a else {}))) for v, y in w.all.items()}; to = lambda m, v: {u: c[v] for u, c in m.items() if u != v}
    macs = {v: y.run_keys(cts=to(cts, v) | ({x: out[a]} if v == a else {})) for v, y in w.all.items()}; fm = f.run_keys(cts=to(cts, x)); f.run_store(macs={})
    w.run = [must(y.run_store(macs=to(macs, v) | ({x: fm[a]} if v == a else {}))) for v, y in w.all.items() if v != x][0]
    w.su = w.setup(); w.keygen(); w.records(who=[1, 2, 3]); b, row = bare(w, w.S, by=w.J | {0: f}); return valid(w) and is_key(w, {1: point(w), b: row})
def rerun(net, how):
    w = World(net, start=False); sent = {}; to = lambda m, v: {u: c[v] for u, c in m.items() if u != v}
    if how == "salt":
        keep = w.J[0].run_name; w.J[0].run_name = lambda salts: sent.update(salts) or keep(salts=salts); w.run = w.pairs(); w.J[0].run_name = keep; w.su = w.setup(); w.keygen(); w.records()
    salts = {v: y.run_salt(prof=w.p.hash) for v, y in w.all.items()}; cts = {v: must(y.run_name(salts=sent or salts)) for v, y in w.all.items()}
    if how == "echo": cts["a", 2]["j", 0] = cts["a", 3]["j", 0]
    macs = {v: y.run_keys(cts=to(cts, v)) for v, y in w.all.items()}; run = must(w.J[0].run_store(macs=to(macs, ("j", 0))))
    if how == "echo": must(w.A[2].run_store(macs=to(macs, ("a", 2)))); return w.J[0].runs[run]["keys"]["a", 2] != w.A[2].runs[run]["keys"]["j", 0]
    try: w.get("kit")
    except Stop: return True
def foreign_run(net):
    w = World(net, start=False); w.run = w.pairs(); B = World(net, helpers=w.A, holders={i: Holder(net, ("j", i), True) for i in range(3)} | {3: w.J[0]}, start=False); run = B.pairs()
    w.su = w.setup(run=run); w.keygen(); must(w.J[0].store(**w.rec, tag=plus("b", [x.key_macs(kid=w.kid)[3] for x in w.A.values()])))
    a, row = bare(w, (0, 1, 2), by=B.J); return is_key(w, {1: point(w), a: row})
def shown_block(w, al, ps): return w.log["all"] is not None and same(over(w.log["all"][0]["xi"] + shift(w, al) - ps, w.att[al]["c"]), w.key.s2)
def known_setup(net, how):
    w = World(net, start=how == "batch")
    if how == "batch": w.get("non"); w.approve(b"x"); n = w.get("non"); w.su = w.setup(known=True); al = w.attempt(n); w.begin(al, b"x"); return shown_block(w, al, w.low(al))
    w.run = w.pairs(); su = w.setup(known=True, admit=False)
    if how == "made": pub = w.keygen(su); w.records(); return valid(w) and "all" in pub
    w.dealt(Dealer(net, w.p, su)); w.records(); return shown_block(w, *first(w))
def lower(net):
    w = World(net, start=False); B = w.profile(**SMALL | dict(T=2)); a = max(B.senders((2, 3))[0]); w.run = w.pairs(); w.su = w.setup(); w.keygen(profs={a: B.hash}); w.records()
    return valid(w) and is_key(w, {1: point(w), a: bare(w, (2, 3))[1]})
def spoiled(net): w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(); pub = w.keygen(fail=True); w.records(); return valid(w) and "all" in pub
def deals(net, how):
    w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(); d, liar, a = Dealer(net, w.p, w.su), Dealer(net, w.p, w.su, True), max(w.p.senders(w.S)[0])
    if how == "unnamed": w.dealt(liar, named=False); w.records(); return valid(w)
    w.trust(d, *[liar] * (how != "claim"))
    if how == "first": m, lie = d.deal(), liar.deal(); must(w.A[2].take_deal(**lie[2], kid=d.kid)); return w.A[2].take_deal(**m[2]) is None
    if how == "claim": m, lie = d.deal(), liar.deal(); must(w.A[2].take_deal(**m[1] | dict(link=liar.vk, dealer=d.vk, pts=lie[2]["pts"]))); return w.A[2].take_deal(**m[2]) is None
    m = w.dealt(d, **({"places": (1, 2, 3, 4)} if how == "list" else {})); w.records()
    if how == "list": return 4 in m and valid(w) and is_key(w, {1: point(w), 4: m[4]["pts"]["s1"][0]})
    before, lie = bare(w, w.S)[1], liar.deal()
    if how == "again": must(w.A[a].take_deal(**lie[a], kid=d.kid)); after = bare(w, w.S)[1]
    else: [must(x.take_deal(**lie[i])) for i, x in w.A.items()]; after = (must(w.A[a].enrol(kid=liar.kid, S=w.S))["s1"] + before - must(w.A[a].enrol(kid=w.kid, S=w.S))["s1"]) % Q
    return is_key(w, {1: point(w), a: (before - after + lie[a]["pts"]["s1"][0]) % Q})
def false_record(net, how):
    """An honest holder stores a public key of the adversary under the profile of the true committee."""
    w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(); w.keygen(); k = KEYS[2]; r = w.rec | dict(rho=k.rho, t=k.t)
    if how == "values": w.records(who=[0], rho=k.rho, t=k.t)
    if how == "some": must(w.J[0].store(**r, tag=keymac(net, w.A[1].layer(w.kid, w.run, ("j", 0)), r, 1, 0), helpers=(1,)))
    if how == "run": B = strangers(w, True); r["run"] = B.run; must(w.J[0].store(**r, tag=plus("b", [keymac(net, x.layer(w.kid, B.run, ("j", 0)), r, a, 0) for a, x in B.A.items()])))
    return any(x["rho"] == k.rho and x["prof"] == w.p.hash for x in w.J[0].recs.values())
def shut_out(net):
    w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(); w.keygen(); copied(w).records()
    try: w.records(who=[0])
    except Stop: return True
def stored_twice(net, **lie): w = World(net); before = repr(w.J[0].recs); w.records(who=[0], **lie); return repr(w.J[0].recs) != before
def published(net, how):
    J = {j: Holder(net, ("j", j), j > 1) for j in range(4)}
    if how == "links": J[1] = Holder(net, ("j", 1), False, (net.pair("kem"), (J[3].sk, J[3].vk)))      # the list holds the link key of holder 3 at the place of holder 1
    w = World(net, holders=J, start=False); w.run = w.pairs(); w.su = w.setup(known=how == "setup"); pub, src, lie = Publisher(net, w.p, ("generated", "joint")), w, {}
    w.dealt(Dealer(net, w.p, w.su, True)) if how in ("origin", "no helpers") else w.keygen()
    if how == "lists": src = copied(w); lie = dict(lists=src.p.hash)
    src.records(who={"one holder": [0], "links": [0, 2, 3]}.get(how))
    rep = {("a", a): x.report(kid=src.kid) for a, x in src.A.items() if how != "no helpers"} | {("j", j): x.report(rec=src.name(j)) for j, x in src.J.items() if x.recs}
    if how == "links": rep["j", 1] = rep["j", 3]
    r = {k: v for k, v in src.rec.items() if k != "prof"} | (dict(rho=KEYS[2].rho, t=KEYS[2].t) if how == "key" else {})
    return pub.publish(**r, reports=rep, **lie)
def short(net, S): w = World(net); a, row = bare(w, S); return is_key(w, {1: point(w), a: row})
def gauss(m):
    for i in range(len(m)):
        m[i] = m[i] * inverse(m[i, i]) % Q
        for j in range(len(m)):
            if j != i: m[j] = (m[j] - m[j, i] * m[i]) % Q
    return m[:, -1]
def two_setups(net, how):
    w = World(net)
    if how == "run": B = strangers(w, False); w.rec = w.rec | dict(run=B.run); a, row = bare(w, w.S, by=B.J, run=B.run); return is_key(w, {1: point(w), a: row})
    a = max(w.p.senders(w.S)[0]); m, n = w.A[a].enrol(kid=w.kid, S=w.S), must(w.A[a].enrol(kid=w.kid, S=w.S, setup=w.setup())); dK, ds = (m["K"] - n["K"]) % Q, (m["sig"] - n["sig"]) % Q
    if not dK.any(): return False
    cols = np.array([slotwise(dK, np.eye(11, dtype=np.int64)[[i] * 256]) for i in range(11)] + [ds]); v = intt(gauss(cols.transpose(2, 0, 1).copy())[:5])
    return is_key(w, {1: point(w), a: solve(w.key.inv, v * pow(16, -1, Q) % Q)})
def lists(net, how):
    w = World(net, N=5)
    if how == "order": w = World(net); m, n = (must(x.enrol(kid=w.kid, S=S))["sig"] for x in [w.A[3]] for S in ((0, 2, 3), (3, 2, 0))); return same(plus("q", [m, known(w, 3, (2, 3), "q", m.shape, enrolled(net, w.kid, (0, 2, 3), "sig"))]), plus("q", [n, known(w, 3, (2, 3), "q", m.shape, enrolled(net, w.kid, (3, 2, 0), "sig"))]))
    for x, y in combinations(range(3), 2):
        for three in (((x, 3, 4), (y, 3, 4), (x, y, c)) for c in (3, 4)):
            if len({max(w.p.senders(S)[0]) for S in three}) == 1: (a, u), (_, v), (_, t) = (bare(w, S) for S in three); return is_key(w, {1: point(w), a: (u + v - t) % Q})


def again(w, al, ps, block=None, nonce=None, msg=b"x"):
    """The opened block is carried into a new attempt and opens under a second challenge."""
    for _ in range(5):
        a2 = w.attempt(nonce or w.get("non"), block or w.att[al]["blocks"])
        try: w.begin(a2, msg)
        except Stop: continue
        return s2_from(w, al, ps, a2, w.low(a2))
def twice(net, how):
    w = World(net); al, ps = first(w); logs = [b for b in w.logs if b["rid"] in (al[0], w.att[al]["nonce"][0])][how == "now":]; restart = lambda: [x.restart() for x in w.J.values()]
    if how in ("replay", "live", "unknown", "kept"): restart()
    for b in logs if how in ("replay", "now", "live") else ():
        if how != "live": [x.salt(rec=w.name(j)) for j, x in w.J.items()]; w.vouch(b["req"])
        w.take(b)
    if how == "named":      # one free block in two attempts of one batch
        w.end(al); x = w.attempt(); w.end(x); a1, a2 = w.batch("att", plan=[[w.get("non"), *w.att[x]["blocks"]] for _ in range(2)]); w.begin(a1, b"x"); w.begin(a2, b"x"); return s2_from(w, a1, w.low(a1), a2, w.low(a2))
    if how == "other":      # bits on the block of another attempt
        a2 = w.attempt(); w.begin(a2, b"x"); B = w.att[a2]; B["blocks"] = w.att[al]["blocks"]; return s2_from(w, al, ps, a2, w.low(a2))
    if how == "top":        # a second Top on one attempt, with another approved message
        c = w.att[al]["c"]; w.approve(b"y"); c2 = w.begin(al, b"y"); return same(over(ps - w.low(al), c2 - c), w.key.s2)
    if how in ("unknown", "live", "replay"): w.stock = {}
    return again(w, al, ps)
def kept_salt(net):
    """One request is vouched and taken twice."""
    w = World(net); w.approve(b"x"); w.approve(b"y"); r = w.ask("att", plan=[[w.get("non"), None]]); b = w.prepare(r, w.vouch(r)); w.take(b); al = (b["rid"], "att", 1)
    c = w.begin(al, b"x"); ps = w.low(al); w.end(al); w.vouch(r); w.take(b); c2 = w.begin(al, b"y"); return same(over(ps - w.low(al), c2 - c), w.key.s2)
def two_lists(net):
    """A kit of the list {0, 1, 2} serves honest holder 0 in {0, 2, 3} and honest holder 1 in {1, 2, 3}. The sums of both attempts add up, and a response opens that the true test refuses."""
    w = World(net); p, A, n = w.p, (0, 1, 2), 2; lists = {(0, 2, 3): (1, 2), (1, 2, 3): (3, 1)}; [w.approve(b"x", S) for S in lists]; zero = [np.zeros(SHAPE[X], np.int64) for X in "qP2"]
    def ready(S, R):
        while True:
            al = w.attempt(w.get("non", S, lambda x: p.makers(x) == R), S=S)
            try: w.begin(al, b"x"); ps = w.low(al); must(true(w, ps)); return al, ps
            except Stop: w.end(al)
    for _ in range(60):
        (a1, p1), (a2, p2) = both = [ready(S, R) for S, R in lists.items()]; kit = w.get("kit", A); ask = lambda f, **m: [must(getattr(w.J[j], f)(**m)) for j in w.att[m["al"]]["S"]]
        part = lambda j, X, shape, i, vec, at=None: w.J[j].part(dict(rec=w.name(j), kit=kit), X, shape, i, vec, at)
        rest = lambda X, shape, i, vec, row, at=None: plus(X, [row] + [neg(X, part(j, X, shape, i, vec, at)) for j in (2, 3, 3)])      # the row, less what holders 2 and 3 add twice
        tot = rest("P", (1,), 0, "r", w.of_kit(kit, "r"))
        for al, _ in both: B = w.att[al]; B["kit"] = kit; tot = (tot + sum(ask("mask", al=al, kit=kit)) + p.number(B["c"], flat(w.rows[B["nonce"], "u", None, 0], 256), w.enrol(B["S"])["Gam"], 0)) % P
        tot = int(tot[0]); D1 = next(d for d in ((tot + P) // 2 % P, ((tot + P) // 2 + 1) % P, tot // 2) if same(p.cells(d), p.cells((tot - d) % P))); e = []
        for (al, ps), D in zip(both, (D1, (tot - D1) % P)):
            B = w.att[al]; en = w.enrol(B["S"]); f = p.forms(B["c"], w.rec["t"], ps, D, w.rows[al, "tau", None, 0][0], en["sig"], en["K"], flat(w.rows[B["nonce"], "lam u", None, 0], 256), en["lamGam"], zero[1], en["lam"], en["lam2"], np.zeros((64, 52), np.int64), zero)
            e += [f, *ask("open", al=al, ps=ps, D=D)]
        e = [plus(X, [x[i] for x in e] + [neg(X, rest(X, SHAPE[X], 0, "a", w.of_kit(kit, "a", X)))]) for i, X in enumerate("qP2")]
        e[1] = (e[1] + rest("P", (4,), 1, "lam r", w.of_kit(kit, "lam r"))) % P; e[2] = e[2] ^ plus("2", list(rest("2", (64, 52), 1, "cells", w.of_kit(kit, "cells"))[p.cells(D1)]))
        got = ask("answer", al=a1, e=e) + ask("answer", al=a2, e=e); s = []
        for i, X in enumerate("qP2"):
            f, fa = (np.array([rest(X, sh, t, v, w.of_kit(kit, v, X, n)[at], at) for at in range(n)]) for sh, t, v in (((2, 4) if X == "P" else SHAPE[X], 0, "f"), ((TOK[X],), 1, "f a")))
            s.append(plus(X, [x[i] for x in got] + [circ(X, f, e[i]), fa]))
        k1, k2 = w.A[1].kept[a1]["tk"], w.A[1].kept[a2]["tk"]; t2, t3 = ([plus(X, [s[i][at], neg(X, k[i])]) for i, X in enumerate("qP")] for at, k in ((1, k2), (0, k1)))
        v = s[2] ^ w.att[a1]["wr"] ^ w.att[a2]["wr"] ^ plus("2", [wrap(net, p, w.kid, al, a, n, k) for al, a, k in ((a1, 1, k1), (a1, 2, t2), (a2, 3, t3), (a2, 1, k2))]); t2.append(v[1] ^ k2[2]); t3.append(v[0] ^ k1[2])
        for al, ps, tk in ((a1, p1, zip(k1, t2)), (a2, p2, zip(t3, k2))):
            if not passes(w, al, int((T_of(w, al) + net.eng.items[kit]["r"]) % P)) and w.response(al, [np.array(x) for x in tk], ps) is not None: return True
def foreign_nonce(net):
    """A nonce of the true key is named in batches of strangers with a copied name. Mask does not spend it, and 256 Masks give u."""
    w = World(net); n = w.get("non"); B = copied(w); B.records(); B.approve(b"x"); u0, m = flat(w.rows[n, "u", None, 0], 256), []
    while len(m) < 256:
        al = B.attempt(n)
        try: c = B.begin(al, b"x")
        except Stop: continue
        kit = B.get("kit"); D = sum(must(B.J[j].mask(al=al, kit=kit)) for j in B.S) + B.p.number(c, u0, B.enrol()["Gam"], B.of_kit(kit, "r")); B.end(al)
        m.append(np.append(c, D - net.eng.items[kit]["r"] - B.p.number(c, 0 * u0, B.key.gam[:128] % P, 0)) % P)      # the strangers know their own mask and Gamma
        if len(m) == 3 and any((x[:256] - P * (x[:256] > 1)) @ net.eng.items[n]["u"] % P != x[256] for x in m): return False
    m = np.array(m)
    for i in range(256):
        at = i + int(np.flatnonzero(m[i:, i])[0]); m[[i, at]] = m[[at, i]]; m[i] = mp(m[i], pow(int(m[i, i]), -1, P)); keep = m[i].copy(); m = (m - mp(m[:, i:i + 1], keep[None])) % P; m[i] = keep
    return same(m[:, 256], net.eng.items[n]["u"]) and bool(w.attempt(n))
def both_lists(net, kind):
    """An item of the list {0, 1, 2} serves honest holder 0 in {0, 2, 3} and honest holder 1 in {1, 2, 3}: both Opens on one nonce go out, or the bits on one block add up to xi - 16 (c + c') s2."""
    w = World(net); A, two = (0, 1, 2), ((0, 2, 3), (1, 2, 3)); [w.approve(b"x", S) for S in two]
    if kind == "nonce": n = w.get("non", A); return all([w.open(al, np.full((6, 256), Q // 2), w.mask(al)) for al in [begun(w, n, S=S) for S in two]])
    x = w.attempt(S=A); w.end(x); X = w.att[x]["blocks"][0]; a, b = (begun(w, blocks=[X], S=S) for S in two)
    r = lambda j: w.J[j].spread(w.J[j].recs[w.name(j)], "q", 1536, (), w.p.A, label(net, X, "xi"), w.p.wide).reshape(6, 256)      # holders 2 and 3 are corrupt
    tot = (w.low(a) - shift(w, a) + w.low(b) - shift(w, b) - w.xi0(X) - r(2) - 2 * r(3)) % Q
    return same(tot, (net.eng.items[X]["xi"] - 16 * mul(w.att[a]["c"] + w.att[b]["c"], w.key.s2)) % Q)
def both_places(net):
    """One free block stands at both places of an attempt."""
    w = World(net, **TWO); w.approve(b"x"); x = w.attempt(); w.end(x); al = begun(w, blocks=w.att[x]["blocks"][:1] * 2); ps = w.low(al) - shift(w, al)
    return same(over(ps[3:] - ps[:3], w.att[al]["c"]), w.key.s2[:3] - w.key.s2[3:])
def other_kid(net): w = World(net); old = w.kid; w.keygen(); w.records(); r = w.ask("kit", 1); w.kid = old; b = w.prepare(r | dict(kid=old), w.vouch(r | dict(kid=old))); w.take(b); return True
def noises(net, restart=True):
    """The helpers hand off one attempt twice: after a restart, which a replay of the batch of its nonce repairs, or at once."""
    w = World(net); n = w.ask("non", 1); u = w.vouch(n); b = w.prepare(n, u); w.take(b); r = w.ask("att", plan=[[b["new"][0], None]]); v = w.vouch(r); w.prepare(r, v); J = w.att[w.log["rid"], "att", 1]["J"]
    salts = lambda: [x.salt(kid=w.kid) for x in w.A.values()]
    if restart: [x.restart() for x in w.A.values()]; salts(); w.prepare(n, u); salts()
    w.prepare(r, v)
    B = w.att[w.log["rid"], "att", 1]; a = max(B["R"]); x, y = (row for b, n, vec, _, row in w.raw if (b, vec) == (a, "V")); L = weights("q", B["R"])[B["R"].index(a)]
    d = centre(solve(w.key.inv, (L * (16 * w.p.om * (J - B["J"]) % Q) - np.pad(x - y, ((0, 1), (0, 0))))[:5] % Q * pow(16, -1, Q) % Q)); return d.any() and np.abs(d).max() < 400000
def rejoined(net, joins=200):
    """The helpers join one pending request again and again. J is public, and the points of W at the corrupt helper show each carry from the top of the new block. The attempt then goes on, and its low part shows signs of c s2."""
    w = World(net); w.approve(b"x"); p = w.p; s, m, signs = p.r - p.r2, p.r2 - 4, []; cell = lambda u: u * 2 ** m // Q % 2 ** m
    for _ in range(10):
        r = w.ask("att", plan=[[w.get("non"), None]]); v = w.vouch(r); rid = [must(x.request(req=r)) for x in w.A.values()][0]; J, W = [], []
        for _ in range(joins):
            for a, x in w.A.items(): must(x.join(rid=rid, tag=plus("b", [t[a] for t in v])))
            J.append(must(net.eng.run(rid))["J"][0] >> s & 2 ** m - 1); W.append(net.eng.end(1, rid)[1]["W"][0])
        J, moved = np.array(J), np.array([(x ^ W[0]).any(0) for x in W])
        fit = np.array([(((t + J >> m) != (t + J[0] >> m)) == moved).all(0) for t in range(2 ** m)]); one, top = fit.sum(0) == 1, fit.argmax(0)
        w.take(w.prepare(r, v, pending=True)); al = (rid, "att", 1)
        if al not in w.att: continue
        if one.sum() < 1500 or (top != net.eng.items[w.att[al]["blocks"][0]]["top"] & 2 ** m - 1)[one].any(): return False
        try: cs = centre(mul(w.begin(al, b"x"), w.key.s2) % Q)
        except Stop: continue
        u = (w.low(al) - shift(w, al)) % Q; clear = one & (cell(u - 80) == cell(u + 80)); w.end(al)
        signs += [*(cs[clear & (top == (cell(u) + 1) % 2 ** m)] > 0), *(cs[clear & (top == (cell(u) - 1) % 2 ** m)] < 0)]
        if len(signs) >= 4: return all(signs)
def batch_list(net, S):
    """A pool for a list with no honest member shows the lock key in K."""
    w = World(net); r = w.ask("kit", 1, S=S); rid = H("name", r); end = lambda j: (w.A[j[1]], j) if isinstance(j, tuple) else (w.J[j], j)
    b = w.prepare(r, [{a: mac(x.layer(w.kid, w.run, ("a", a)), "vouch", rid, j, a) for a in w.A} for x, j in map(end, S)]); name = w.p.bundle(b["new"][0])[0]
    rows = {a: plus("2", [row, known(w, a, S, "2", (64, 52), label(net, name, "cells"))]) if a > 1 else MUL[point(w, 1, "lam2")[None], w.A[1].kept[rid]["items"][0]["cell"][0][:, None]] for a, n, vec, _, row in w.raw if vec == "cells"}
    return same(plus("2", list(w.weigh("2", rows, 1)[0])), lock(w, "lam2"))
def signer_list(net): w = World(net); return bool(w.batch("kit", 1, S=(0, 3)))
def indices(net, kind):
    if kind == "kit":
        w = World(net); w.batch("kit", 2, index=[1, 1]); d = lambda v, A: w.weigh("P", {a: (x - y) % P for a in A for x, y in [[row for b, _, u, _, row in w.raw if (b, u) == (a, v)]]}, 1)[0]
        R, Pn = w.p.senders(w.raw[0][1]); return same(mp(d("lam r", Pn), pow(int(d("r", R)[0]), -1, P)), lock(w, "lam"))
    w = World(net, **TWO); w.approve(b"x"); al = w.attempt(index=[1, 1]); c = w.begin(al, b"x"); got = [sum(w.bits(al, at)) for at in (0, 1)]
    pub = 16 * mul(c, w.key.mul(w.enrol()["s1"]) - w.key.t); return same(over(got[1] + pub[3:] - got[0] - pub[:3], c), w.key.s2[:3] - w.key.s2[3:])
def centre_lost(net):
    """The helpers restart, and an honest maker enters for a nonce that it no longer holds."""
    w = World(net); pool = [w.get("non", fit=lambda n: 1 in w.p.makers(n)) for _ in range(6)]; [x.restart() for x in w.A.values()]; w.approve(b"x"); n = pool.pop()
    for _ in range(40):
        al = w.attempt(n)
        try: w.begin(al, b"x"); ps = w.low(al); must(true(w, ps))
        except Stop: w.end(al); continue
        z = w.finish(al, ps); n = pool.pop()
        if z is not None: return centre((z - w.A[1].kept[al]["y"]) % Q).std() < 60000
def refused(net, how):
    """A response opens that the true test refuses."""
    w = World(net)
    for al, ps in tries(w, 150, want=True):
        kit = w.batch("kit", 1, end=dict(lie="cells"))[0] if how == "cells" else w.get("kit"); D = w.mask(al, kit)
        if passes(w, al, D): continue
        e = w.open(al, ps, D)
        s = w.answer(al, e)
        if how == "place":    # the rows give the difference of two factors
            B = w.att[al]
            if 1 not in B["R"]: continue
            i = B["R"].index(1); f, fa = w.of_kit(kit, "f", "2", 2), w.of_kit(kit, "f a", "2", 2); s[2][1 - i] ^= s[2][i] ^ w.A[1].kept[al]["tk"][2] ^ circ("2", f[:1] ^ f[1:], e[2])[0] ^ fa[0] ^ fa[1]
        return w.response(al, s, ps) is not None
def steer(net, how):
    """A release under a challenge whose first byte the adversary has set to zero."""
    w, g = World(net), net.rng; w.approve(b"x"); zero = lambda al, om, sd, jt=None: challenge(mu_of(w.rec["rho"], w.rec["t"], formatted(b"", b"x")), w.top(al, om, sd, jt))[0] == 0
    B2 = copied(w) if how == "keys" else None; B2 and B2.records(); tops = lambda: (g.integers(0, 16, (6, 256)) for _ in range(9999)); seed = lambda: g.integers(0, 256, 32)
    for _ in range(25):
        try:
            if how == "again":      # one request is vouched and taken twice, so the attempt is ready again after its seeds have shown
                r = w.ask("att", plan=[[w.get("non"), None]]); b = w.prepare(r, w.vouch(r)); w.take(b); al = (b["rid"], "att", 1); sd = w.seeds(al, b"x")
                w.vouch(r); w.take(b); w.begin(al, b"x", next(o for o in tops() if zero(al, o, sd)))
            elif how in ("macs", "some", "keys", "count", "copy"):
                two = how == "count"; r = w.ask("att", plan=[[w.get("non", fit=lambda n: w.p.makers(n) == (1, 2)), None] for _ in range(1 + two)]); b = w.prepare(r, w.vouch(r)); al = (b["rid"], "att", 1); B = w.att[al]
                sd = np.array([seed(), seed()]); own = [[(a, commit(net, w.kid, al, a, e)) for a, e in zip(B["R"], sd)]]; mine = lambda x, a, run, cms: verdict(net, x.layer(w.kid, run, ("j", 0)), b["rid"], (), cms, a, 0)
                if how == "macs": w.take(b, cms=own)
                if how == "some": w.take(b, by=(1,), cms=own, tag=mine(w.A[1], 1, w.run, [own[0][0][1]]))
                if how == "keys": w.take(b, cms=own, rec=B2.name(0), tag=plus("b", [mine(x, a, B2.run, [c for m, c in own[0] if m == a]) for a, x in B2.A.items()]))
                if how == "count": c1, c2 = b["cms"]; w.take(b, cms=[c1[:1], c1[1:] + c2[::-1]]); sd[0] = w.A[1].kept[al]["e"]
                if how == "copy":      # the corrupt maker copies the honest commitment, so both terms cancel
                    cm = b["cms"][0][1][1]; w.take(b, cms=[[(1, cm), (2, cm)]], tag=b["macs"][2][0] ^ b["macs"][3][0] ^ mine(w.A[1], 1, w.run, [cm])); sd[0] = sd[1]
                om = next(o for o in tops() if zero(al, o, sd)); got = w.seeds(al, b"x", om)
                if how == "copy": sd = got[[1, 1]]
                w.begin(al, b"x", om, sd)
            else:
                al = w.attempt(maker=1); B = w.att[al]; om, tell = B["om"], {}; sd = w.seeds(al, b"x")
                if how == "seed": sd = next(x for x in (np.array([seed(), sd[1]]) for _ in range(9999)) if zero(al, om, x))
                if how == "late": tell = dict(om=next(o for o in tops() if zero(al, o, sd)))
                if how == "late j": tell = dict(jt=next(o for o in tops() if zero(al, om, sd, o)))
                if how == "c": tell = dict(c=sample_in_ball(bytes(1) + g.bytes(47)))
                if how == "top": om = next(o for o in tops() if zero(al, o, sd)); sd = None      # a second Top, after the seeds show and before the one reply
                if how == "twice": w.begin(al, b"x", om, sd); sd = next(x for x in (np.array([seed(), sd[1]]) for _ in range(9999)) if zero(al, om, x))
                w.begin(al, b"x", om, sd, tell=tell)
            if w.finish(al, w.low(al)) is not None and (how == "c" or w.att[al]["ct"][0] == 0): return True
        except Stop: pass
def voided(net):
    """The block of a void attempt opens in a later attempt."""
    w = World(net); r = w.ask("att", plan=[[w.get("non", fit=lambda n: w.p.makers(n) == (1, 2)), None] for _ in range(2)]); b = w.prepare(r, w.vouch(r), void=(0,)); w.take(b, voids=(2,)); w.approve(b"x")
    [w.J[j].end(al=(b["rid"], "att", 1)) for j in w.S]; a2 = w.attempt(blocks=b["new"][:1]); w.begin(a2, b"x"); return same(w.low(a2), (net.eng.items[a2]["x"] - 16 * mul(w.att[a2]["c"], w.key.s2)) % Q)
def carried_void(net, how):
    """The same on a carried block. The void batch is never taken, and all signers have vouched for it, or the corrupt ones only."""
    w = World(net); w.approve(b"x"); x = w.attempt(); w.end(x); X = w.att[x]["blocks"]; r = w.ask("att", plan=[[w.get("non", fit=lambda n: w.p.makers(n) == (1, 2)), *X]])
    must(w.prepare(r, w.vouch(r, None if how == "all" else w.S[1:]), void=(0,))["voids"] == (1,)); a2 = begun(w, blocks=X); return same(w.low(a2), real(w, a2))
def forged(net, how):
    """A signature that OpenSSL accepts, on a context and message that the honest signer did not approve for this key and list."""
    w = World(net); ask, tell, M, ctx, msg = {}, {}, None, b"", b"x"
    if how == "list": w.approve(msg, (0, 1, 2))
    if how == "record": B = copied(w); B.records(); B.approve(msg)
    if how == "bytes": w.approve(b"\0\5adminx"); M, ctx, ask = b"\0\5adminx", b"admin", dict(M=b"\0\5adminx")
    if how == "long": long = b"admin" + b"." * 256; w.approve(msg, ctx=long); M, ctx, ask = formatted(long, msg), b"admin", dict(ctx=long)
    if how == "mu": w.approve(b"y"); tell = dict(mu=mu_of(w.rec["rho"], w.rec["t"], formatted(b"", msg)))
    for _ in range(25):
        al = w.attempt(); sd = w.seeds(al, M if how == "bytes" else b"y" if tell else msg, **ask)
        try: w.begin(al, msg, sd=sd, M=M, tell=tell); ps = w.low(al); must(true(w, ps)); z = w.finish(al, ps)
        except Stop: w.end(al); continue
        if z is not None and (sig := w.signature(al, z)): return w.verifies(sig, b"." * 256 * (how == "long") + msg, ctx)
def heavy(net):
    w = World(net); w.approve(b"x"); n = w.get("non")
    for _ in range(600):
        al = w.attempt(n)
        try: c = w.begin(al, b"x"); must((star(c, c)[1:128] ** 2).sum() > SC["GMAX"]); ps = w.low(al); must(true(w, ps))
        except Stop: w.end(al); continue
        n = w.get("non")
        if w.finish(al, ps) is not None: return True
def early(net):
    w = World(net); w.approve(b"x"); al = w.attempt(); sd = w.seeds(al, b"x"); x = sum(w.bits(al, 0)); c = w.begin(al, b"x", sd=sd)
    return same(solve(w.key.inv, over(sum(w.bits(al, 0)) - x, c)[:5] % Q), (w.key.s1 - w.enrol()["s1"]) % Q)
def beside(net):
    w = World(net, **TWO); w.approve(b"x"); al = w.attempt(); w.begin(al, b"x"); B = w.att[al]; ps = (sum(w.bits(al, 0, rows=(3, 4, 5))) + w.public(al)[3:]) % Q; w.end(al)
    a2 = w.attempt(blocks=[None, B["blocks"][1]]); w.begin(a2, b"x"); return same(over(ps - shift(w, al)[3:] - w.low(a2)[3:] + shift(w, a2)[3:], w.att[a2]["c"] - B["c"]), w.key.s2[3:])
def kits(net, how):
    w = World(net); al, ps = first(w, want=True, maker=1, keep=False)
    if how == "foreign":
        B = copied(w); B.records(); kit = B.get("kit"); w.att[al]["kit"] = kit; got = [must(w.J[j].mask(al=al, kit=kit)) for j in w.S]
        return (sum(got) + w.p.number(w.att[al]["c"], flat(w.rows[w.att[al]["nonce"], "u", None, 0], 256), w.enrol()["Gam"], B.of_kit(kit, "r")) - net.eng.items[kit]["r"] - T_of(w, al))[0] % P == 0
    D = w.mask(al); kit = w.att[al]["kit"]
    if how == "second": D = w.mask(al); e = w.open(al, ps, (D + 1) % P); return w.response(al, w.answer(al, e), ps) is not None
    if how == "open": e, f = w.open(al, ps, D), w.open(al, ps, (D - 1) % P); return same((f[1] - e[1]) % P, lock(w, "lam"))
    if how == "answers": e = w.open(al, ps, (D - 1) % P); s, t = w.answer(al, e)[1][0], w.answer(al, [e[0], (e[1] + [1, 0, 0, 0]) % P, e[2]])[1][0]; return same(m4((s - w.A[1].kept[al]["tk"][1])[:4] % P, inv4((t - s)[:4] % P)), lock(w, "lam"))
    if how == "range": return w.response(al, w.answer(al, w.open(al, ps, D + P + 1)), ps) is not None
    if how == "early": return w.response(al, w.answer(al, [np.zeros(SHAPE[X], np.int64) for X in "qP2"]), ps) is not None
    if how == "vector": e = w.open(al, ps, D); return (w.of_kit(kit, "r")[0] - w.of_kit(kit, "a", "P")[0] - e[1][0] - net.eng.items[kit]["r"]) % P == 0
    if how == "restart": [x.restart() for x in w.J.values()]; w.stock = {}
    a2, _ = first(w); return (D - w.mask(a2, kit) - T_of(w, al) + T_of(w, a2)) % P == 0
def factors(net):
    w, got = World(net), []
    for lie in (1, 0):      # a false D with the true e, and then the true D with e moved by 1
        al, ps = first(w, want=True, maker=1, keep=False); e = w.open(al, ps, (w.mask(al) - lie) % P); e[1] = (e[1] + np.array([1 - lie, 0, 0, 0])) % P; got.append((w.answer(al, e)[1][0] - w.A[1].kept[al]["tk"][1])[:4] % P)
    return same(m4(got[0], inv4(got[1])), lock(w, "lam"))
def tokens(net):
    w = World(net); w.approve(b"x")
    for _ in range(30):
        try:
            a1, a2 = w.batch("att", plan=[[w.get("non", fit=lambda n: w.p.makers(n) == (2, 3)), None] for _ in range(2)]); w.begin(a1, b"x"); w.begin(a2, b"x"); p1, p2 = w.low(a1), w.low(a2)
            if true(w, p1) and not true(w, p2): s = w.answer(a1, w.open(a1, p1, w.mask(a1))); must(w.response(a1, s, p1) is not None); return w.response(a2, s, p2) is not None
        except (Stop, ValueError): pass
def same_stream(net):
    w = World(net); w.approve(b"x"); a1, a2 = w.batch("att", plan=[[w.get("non"), None] for _ in range(2)]); w.begin(a1, b"x"); w.begin(a2, b"x")
    return s2_from(w, a1, w.low(a1) - w.xi0(w.att[a1]["blocks"][0]), a2, w.low(a2) - w.xi0(w.att[a2]["blocks"][0]))
def releases(net, how):
    """Two responses open on one nonce."""
    w = World(net)
    for al, ps in tries(w, 60, want=True):
        n = w.att[al]["nonce"]
        if how == "after" and w.finish(al, ps) is None: continue
        for _ in range(30):
            a2 = w.attempt(n)
            try: w.begin(a2, b"x"); p2 = w.low(a2); must(true(w, p2))
            except Stop: continue
            if (how == "after" or w.finish(al, ps) is not None) and w.finish(a2, p2) is not None: return True
            break
clipped = lambda w, ps: np.clip(ps, w.p.lo0 + w.p.margin, w.p.hi0 - w.p.margin - 1)
real = lambda w, al: (w.net.eng.items[al]["x"] - 16 * mul(w.att[al]["c"], w.key.s2)) % Q      # the true low part, for the judge
def answered(w, al, ps, D):
    """Open and Answer. With no screens a reply of zeros passes all three checks, so the coordinator tells zeros."""
    e = w.open(al, ps, D); return w.answer(al, e if on(w.net, "screens") else [0 * v for v in e])
def opens(w, al, ps, D): return w.response(al, answered(w, al, ps, D), real(w, al)) is not None
def split(net, how):
    """Two honest signers are told different values, and V opens. The test is given the true low part. On split messages the coordinator lacks it, and gets V but no response."""
    w = World(net); S = (0, 1, 2); w.approve(b"x", S); w.approve(b"y", S)
    if how == "message":
        al = w.attempt(S=S); B = w.att[al]; sd = plus("b", [must(w.J[j].top(al=al, ctx=b"", msg=(b"x", b"y", b"x")[j], om=B["om"], jt=B["jt"])) for j in S]); w.begin(al, b"x", sd=sd)
        return opens(w, al, clipped(w, w.low(al)), w.mask(al))
    al, ps = first(w, want=True, S=S); B = w.att[al]
    if how == "kit":      # the play is handed the D of the first kit
        k = [w.get("kit", S), w.get("kit", S)]; [must(w.J[j].mask(al=al, kit=k[j == 1])) for j in S]; B["kit"] = k[0]; return opens(w, al, ps, int((T_of(w, al) + net.eng.items[k[0]]["r"]) % P))
    D = w.mask(al); keep = w.J[1].open; w.J[1].open = lambda al, ps, D: keep(al=al, ps=ps, D=(D + 1) % P); return opens(w, al, ps, D)
def unopened(net, how):
    """Open on a guess of blocks that have not opened in this attempt, before or after they open in a second attempt. An Open after it marks them for the first attempt, where they then open too."""
    w = World(net, **TWO); w.approve(b"x"); al = begun(w); guess, D = np.full((6, 256), Q // 2), w.mask(al)
    if how == "before": w.open(al, guess, D); w.end(al)
    a2 = begun(w, blocks=w.att[al]["blocks"]); p2 = w.low(a2)
    if how == "before": return same(p2, real(w, a2))
    w.open(al, guess, D); return s2_from(w, al, w.low(al), a2, p2)
def void_open(net):
    """The first attempt stays open while its block goes into a void batch, which is never taken. An Open on a guess marks the block for the first attempt, where it opens."""
    w = World(net); w.approve(b"x"); al = begun(w); D = w.mask(al); r = w.ask("att", plan=[[w.get("non", fit=lambda n: w.p.makers(n) == (1, 2)), *w.att[al]["blocks"]]])
    must(w.prepare(r, w.vouch(r), void=(0,))["voids"] == (1,)); w.open(al, np.full((6, 256), Q // 2), D); return same(w.low(al), real(w, al))
def moved_top(net):
    """A corrupt maker moves the top by one at one place, beside an honest coordinator."""
    w = World(net); keep = w.batch
    def batch(*a, **k):
        new = keep(*a, **k)
        for al in new if a[0] == "att" else (): w.att[al]["om"][0, 0] ^= 1
        return new
    w.batch = batch; out = []
    for i in range(6): w.approve(b"m%d" % i); w.count.update(asked=0, ok=0); sig = w.sign(b"m%d" % i); out.append(sig is not None and not w.verifies(sig, b"m%d" % i))
    return any(out)


TABLE = (
    ("distinct keys", "no KEM key at two places: the key", [play(twin, "lists"), play(twin, "helpers")]), ("distinct links", "no key of a link at two places: a key that an honest holder lacks is published", [play(published, "links")]),
    ("fit T", "T of 1 or more in the profile: the key, with no corrupt party", [play(empty)]), ("fit makers", "h + 1 makers in the profile: the verdict on a false D", [play(read, dict(extra=0))]),
    ("fit senders", "h + n senders in the profile: T(c)", [play(unmasked, "profile")]), ("fit window", "the window of the profile: a response outside the window", [play(outside, "profile")]),
    ("fit noise", "the widths of the noise: c s1 from one release", [play(quiet)]), ("peer keys", "keys of peers from the lists: the key", [play(stand_in)]),
    ("run salt", "the own salt in a run: a holder loses its keys", [play(rerun, "salt")]), ("echo", "the echo: unequal keys are stored", [play(rerun, "echo")]),
    ("setup run, record run", "both tests on the lists of a run: the key", [play(foreign_run)]), ("admitted", "an admitted set-up: the key", [play(known_setup, "made"), play(known_setup, "dealt")]),
    ("profile in the name, mac profile", "the profile in the name and under the MAC: the key", [play(lower)]), ("key pass", "the own pass in key generation: the key", [play(spoiled)]),
    ("form kid", "a helper forms a dealt name: it is shut out", [play(deals, "first")]), ("form kid, stored kid", "and keeps a stored one: the key", [play(deals, "again")]), ("dealer list", "the list of a dealer: the key", [play(deals, "list")]),
    ("dealer from the link", "the key of the dealer from the link: a helper is shut out", [play(deals, "claim")]), ("named dealer", "a named dealer: a false key is valid", [play(deals, "unnamed")]),
    ("key macs", "MACs of all helpers: a false key is valid", [play(false_record, "some")]), ("mac values", "rho and t under the MAC: the same", [play(false_record, "values")]),
    ("mac values", "the same: with a false t0, a response outside the window", [play(outside, "record")]), ("mac profile", "the profile under the MAC: the same", [play(other_window)]),
    ("record run", "a run on the lists of the profile: a false key is valid", [play(false_record, "run")]), ("record hash", "records under their hash: a holder is shut out", [play(shut_out)]),
    ("all holders", "reports of all holders: a key that one holder stores", [play(published, "one holder")]), ("all helpers", "reports of all helpers: a key of a corrupt dealer", [play(published, "no helpers")]),
    ("report origin", "the origin: the same", [play(published, "origin"), play(published, "setup")]), ("origin of the setup", "the origin of the set-up in a report: a key that its dealer reads", [play(published, "setup")]),
    ("report hash", "hash and tr are formed: another key", [play(published, "key")]), ("report lists", "own lists: a key of strangers", [play(published, "lists")]),
    ("enrol size", "T entries at enrolment: the key", [play(short, (2, 3))]), ("enrol distinct", "distinct: the key", [play(short, (2, 3, 3))]), ("enrol holders", "holders: the key", [play(short, (2, 3, ("a", 1)))]),
    ("one setup", "set-up and run from the store: the key", [play(two_setups, "setup"), play(two_setups, "run")]), ("label S", "S in the label: the key", [play(lists, "three")]),
    ("label kid, layer kid", "kid in label and layer key: the key", [play(deals, "second")]),
    ("signer salt", "the salt of a signer, after a restart: s2", [play(twice, "replay")]), ("helper salt", "the salt of a helper, after a restart: a difference of two noises", [play(noises)]),
    ("signer forgets salt, vouch once", "a signer forgets its salt and vouches once: chosen bits", [play(steer, "again")]),
    ("signer forgets salt, vouch once, final marks", "these two, and spent items stay spent at Take: s2", [play(kept_salt)]),
    ("helper forgets salt, join once", "a helper forgets its salt and joins once: a difference of two noises", [play(noises, False)]),
    ("join once", "one join for a request: five bits of the top of a block at 1,500 places or more, and signs of c s2", [play(rejoined)]), ("batch setup", "the set-up of the key: s2", [play(known_setup, "batch")]),
    ("batch size", "T entries in a batch: the lock key in K", [play(batch_list, (2, 3))]), ("batch distinct", "distinct: the same", [play(batch_list, (2, 3, 3))]), ("batch holders", "holders: the same", [play(batch_list, (2, 3, ("a", 1)))]),
    ("form indices", "indices in order: lambda; differences of s2", [play(indices, "kit"), play(indices, "block")]), ("form makers", "makers from the name: the verdict on a false D", [play(read, makers=(1,))]),
    ("item held", "an item is held: s2", [play(twice, "unknown")]), ("item free, final marks", "it is free or bound, and final marks: s2", [play(twice, "carry")]), ("held nonce", "a maker holds its nonce: a release with no honest centre", [play(centre_lost)]),
    ("own pass", "the own pass: a refused response", [play(refused, "cells")]), ("live", "a live batch: s2", [play(twice, "live")]), ("verdict macs", "MACs of all helpers at Take: chosen bits", [play(steer, "some")]),
    ("mac commitments", "commitments under the MAC: the same", [play(steer, "macs")]), ("take keys", "keys of the live record: the same", [play(steer, "keys")]),
    ("mac voids", "voids under the MAC: the block of a void attempt serves again", [play(voided)]), ("lock", "the lock: the same", [play(carried_void, "all")]),
    ("item free", "an item is free or bound, so not locked: the same", [play(carried_void, "all")]), ("vouch", "the vouch: the same", [play(carried_void, "corrupt")]),
    ("item S, helper S", "S of a carried item at signer and helper: two attempts read a block; two Opens on a nonce", [play(both_lists, "block"), play(both_lists, "nonce")]),
    ("item once, item places, helper places", "an item stands once, and its places at signer and helper: differences of s2", [play(both_places)]),
    ("item record, shares by the attempt", "a nonce of this record, and shares from the record of the attempt: u", [play(foreign_nonce)]),
    ("label item", "the item in a label: s2", [play(same_stream)]), ("label vector", "the vector: the mask of D", [play(kits, "vector")]), ("label place", "the place: a refused response", [play(refused, "place")]),
    ("token name", "the attempt in the label of a token: a response outside the window", [play(tokens)]), ("maker in G", "the maker in G: chosen bits", [play(steer, "copy")]), ("drop at restart", "a restart drops items: s2", [play(twice, "kept")]),
    ("approved", "an approval: a forgery", [play(forged, "none")]), ("approval S", "for this S: the same", [play(forged, "list")]), ("approval record", "for this record: the same", [play(forged, "record")]),
    ("form M", "M' is formed: the same, in another context", [play(forged, "bytes")]), ("short context", "a context under 256 bytes: the same", [play(forged, "long")]), ("form mu", "mu is formed: the same", [play(forged, "mu")]),
    ("ready, reply once", "a ready attempt and one reply: s2", [play(twice, "top")]), ("ready", "a ready attempt: chosen bits", [play(steer, "top")]), ("top before seeds", "the top before the seeds: the same", [play(steer, "late")]), ("j before seeds", "j before the seeds: the same", [play(steer, "late j")]),
    ("commit", "the test of commitments: the same", [play(steer, "seed")]), ("form c", "c is formed: the same", [play(steer, "c")]),
    ("admitted challenge", "an admitted challenge: a release under another", [play(heavy)]), ("low after c", "bits after c: the key", [play(early)]), ("low block", "a block of the attempt: s2", [play(twice, "other")]),
    ("inside block", "places inside the block: half of s2", [play(beside)]), ("mark block", "the mark on a block: s2", [play(twice, "carry")]), ("kit free", "a free kit: a difference of two T", [play(kits, "twice")]),
    ("kit held", "a held kit: the same", [play(kits, "restart")]), ("kit record, shares by the attempt", "a kit of this record, and shares from the record of the attempt: T(c)", [play(kits, "foreign")]),
    ("kit S", "a kit of this S: a refused response", [play(two_lists)]), ("form senders", "senders from the name: T(c)", [play(unmasked, "request")]),
    ("window", "the window: a response outside it", [play(outside, "plain")]), ("record values", "t from the record: the same", [play(outside, "request")]), ("mark nonce", "the mark on a nonce: two releases on it", [play(releases, "after")]),
    ("nonce bound, close at vouch", "a bound nonce and the close at a vouch: the same", [play(releases, "both")]), ("open once, nonce bound", "one Open and a bound nonce: lambda", [play(kits, "open")]),
    ("blocks bound, close at vouch", "bound blocks at Open and the close at a vouch: the block of a void attempt serves again", [play(void_open)]),
    ("blocks bound, close at vouch, final marks", "bound blocks at Open, the close at a vouch and final marks: s2", [play(unopened, "after")]), ("mark blocks at Open", "the marks on blocks at Open: they open in a later attempt", [play(unopened, "before")]),
    ("answer once, Answer closes", "one Answer and its close: lambda", [play(kits, "answers")]), ("wraps", "the wraps: the verdict on a false D", [play(read)]), ("wrap on both", "both tokens in a wrap: the same", [play(read)]),
    ("screens", "the screens: a response outside the window", [play(outside, "screens")]), ("third token", "three tokens for V: a refused response", [play(refused, "plain")]),
    ("one kit for a factor", "one kit for a factor: lambda", [play(factors)]), ("Verify", "Verify at the coordinator: a false signature goes out", [play(moved_top)]))
IDLE = (
    ("setup run", "the lists of the run at a helper alone", [play(foreign_run)]), ("profile in the name", "the profile in the name alone", [play(lower)]), ("stored kid", "the refusal of a stored kid alone", [play(deals, "again")]),
    ("stored record", "the refusal of a stored record", [play(stored_twice), play(stored_twice, rho=KEYS[2].rho, t=KEYS[2].t)]), ("label kid", "kid in the label alone", [play(deals, "second")]), ("layer kid", "kid in the layer key alone", [play(deals, "second")]),
    ("order of S", "the order of S", [play(lists, "order")]), ("request kid", "the kid of the salt", [play(other_kid)]), ("signer S", "the tests on S at a signer", [play(signer_list)]),
    ("item once", "a carried item stands once, alone", [play(twice, "named"), play(both_places)]), ("item places", "its places at a signer alone", [play(both_places)]), ("helper places", "its places at a helper alone", [play(both_places)]),
    ("item once, item places", "the first two of these three", [play(both_places)]), ("item once, helper places", "the first and the last", [play(both_places)]), ("item places, helper places", "the last two", [play(both_places)]),
    ("item S", "S of a carried item at a signer alone", [play(both_lists, "block"), play(both_lists, "nonce")]), ("helper S", "S of a carried item at a helper alone", [play(both_lists, "block"), play(both_lists, "nonce")]),
    ("item record", "the record of a carried item alone", [play(foreign_nonce)]),
    ("kit record", "the record of a kit alone", [play(kits, "foreign")]), ("shares by the attempt", "shares from the record of the attempt alone", [play(kits, "foreign"), play(foreign_nonce)]),
    ("close at vouch", "the close at a vouch alone", [play(releases, "both"), play(unopened, "after"), play(void_open)]),
    ("signer forgets salt", "the forgotten salt of a signer alone", [play(steer, "again"), play(kept_salt)]), ("vouch once", "one vouch alone", [play(steer, "again"), play(kept_salt), play(twice, "now")]),
    ("final marks", "final marks alone", [play(kept_salt), play(twice, "now"), play(twice, "carry"), play(unopened, "after")]), ("helper forgets salt", "the forgotten salt of a helper alone", [play(noises, False)]),
    ("commitment count", "one commitment for each maker at Take", [play(steer, "count")]),
    ("message in d1", "M' in d1", [play(split, "message")]), ("reply once", "one reply to Top alone", [play(steer, "twice"), play(twice, "top")]), ("mask once", "one Mask", [play(kits, "second")]),
    ("kit in d2", "the kit in d2", [play(split, "kit")]), ("open once", "one Open alone", [play(kits, "open")]), ("nonce bound", "the bound nonce alone", [play(kits, "open"), play(releases, "both")]),
    ("blocks bound", "bound blocks at Open alone", [play(unopened, "after"), play(void_open)]), ("blocks bound, close at vouch", "these and the close at a vouch, for s2", [play(unopened, "after")]),
    ("blocks bound, final marks", "these and final marks", [play(unopened, "after"), play(void_open)]), ("close at vouch, final marks", "the close at a vouch and final marks", [play(unopened, "after"), play(void_open)]),
    ("answer once", "one Answer alone", [play(kits, "answers")]), ("Answer closes", "the close at Answer alone", [play(kits, "answers")]), ("values in vw", "told values in vw", [play(split, "D")]),
    ("answer after Open", "Answer after Open", [play(kits, "early")]), ("form", "ranges of told values", [play(kits, "range")]))
STOPS = (      # idle moves with the rule that stops them: the move fails with either one dropped and works with both
    ("message in d1", "screens", play(split, "message")), ("values in vw", "screens", play(split, "D")),
    ("commitment count", "commit", play(steer, "count")), ("stored record", "mac values", play(stored_twice, rho=KEYS[2].rho, t=KEYS[2].t)))


def signs(count, lists=1, dealt=False, restart=False, **par):
    def run(net):
        w = World(net, start=not dealt, **par)
        if dealt: w.run = w.pairs(); w.su = w.setup(); d = Dealer(net, w.p, w.su); w.dealt(d); w.records()
        rep = {v: x.report(**({"kid": w.kid} if v[0] == "a" else {"rec": w.name(v[1])})) for v, x in w.all.items()}
        ok = Publisher(net, w.p, (d.vk if dealt else "generated", "joint")).publish(**{k: v for k, v in w.rec.items() if k != "prof"}, reports=rep)
        for i in range(count):
            S = list(combinations(range(w.p.N), w.p.T))[-1 - i % lists]; w.approve(b"m%d" % i, S); w.sign(b"m%d" % i, S)
            if restart and i == count // 2: [x.restart() for x in w.all.values()]; w.stock = {}
            if restart and i == 1: r = w.ask("att", plan=[[w.get("non", S), None]], S=S); w.vouch(r); [w.J[j].timeout(H("name", r)) for j in S]
        print("%d helpers, h = %d, %d of %d sign, %d list(s), %d block(s)%s%s: %d of %d verify, after %d attempts and %d releases; refusals: %s"
              % (w.p.M, w.p.h, w.p.T, w.p.N, lists, w.p.nb, ", dealt" * dealt, ", a timeout and a restart" * restart, w.count["ok"], w.count["asked"], w.count["att"], w.count["rel"], sorted({r for _, _, r in net.refused}) or "none"), flush=True)
        return ok and w.count["ok"] == w.count["asked"] == count and {r for _, _, r in net.refused} <= {"admitted challenge", "not held"}
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    only = sys.argv[1:]; pick = lambda rows: [r for r in rows if not only or r[0] in only]
    controls(check, pick(TABLE), pick(IDLE), [] if only else [signs(12, lists=4, bad=False), signs(12, lists=2, dealt=True, restart=True), signs(8, M=4, lists=2), signs(8, M=7, h=2, N=6, T=5, lists=3, **TWO),
                                                              signs(4, M=13, h=4, N=18, T=17, k=384, r=11, r2=10, E=E4, stages=(6, 18))])
    for a, b, f in pick(STOPS): x, y, z = (bool(f(Net(0, d.split(", ")))) for d in (a, b, a + ", " + b)); check("the move without [%s] is stopped by [%s], and works without both" % (a, b), z and not x and not y)
    print("%d plays in %d rows that work, on %d rules, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE)))
    sys.exit(0 if all(good) else 1)
