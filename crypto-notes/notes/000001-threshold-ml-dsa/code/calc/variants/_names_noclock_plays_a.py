"""Plays on Tables A, B and E of proofs/exact-no-clock.md: keys, processes, links, batches and the tests of the honest coordinator."""
from _names_noclock_plays import *


def signable(w, a, b, count=2):
    """Messages on which the nonce of the parts a (a K) and b (an F) signs."""
    pair, out = (w.reg[a], w.reg[b]), []; w.g.low([pair])
    for m in (b"m%d" % i for i in range(60)):
        if (pair, m, 55) not in w.g.ends: w.g.ends[pair, m, 55] = w.g.stock(pair, m, 55)
        if w.g.ends[pair, m, 55].why == "sign": out.append(m)
        if len(out) == count: return out
def made(w, n=6, **more):
    """A batch of parts, its request, and the pairs that sign on two messages, each with these."""
    q = w.request(parts=[("K", 0)] * n + [("F", 0)] * n, **more); a = w.ideal(q); good = [(x, y, ms) for x, y in zip(a[:n], a[n:]) if (ms := signable(w, x, y))]; return q, good
def attempt(w, *pairs, **k): return w.ideal(w.request(attempts=pairs, gates=(0,) * len(pairs), **k))
def sign_on(w, K_, F_, m, **k): a, gate = attempt(w, (K_, F_), **k); return signs(w, (a,), (gate,), m)
def replayed(between=lambda w, q: None, via=None, **more):
    """The request that made the parts is started again, and a second attempt takes the same parts."""
    @needs
    def play(net):
        w = World(net); q, ((K_, F_, (m, n)), *_) = made(w, **more); r, z = sign_on(w, K_, F_, m); between(w, q); w.ideal(q, via=via); s, y = sign_on(w, K_, F_, n)
        return gives_s1(w, r, z, s, y, slice(0, 5))
    return play
restart = lambda w, q: [w.h[j].restart() for j in w.good]
def second_pass(w, q): rid = next(iter(w.h[0].ch)); by_all_(Lead(w, rid, (0,) + w.all), 1, ("batch", rid))
@needs
def passed_twice(net):
    w = World(net); q, ((K_, F_, (m, n)), *_) = made(w); r, z = sign_on(w, K_, F_, m); second_pass(w, q); s, y = sign_on(w, K_, F_, n, binds=(None,)); return gives_s1(w, r, z, s, y, slice(0, 5))
@needs
def restored(net):
    w = World(net); q, ((K_, F_, (m, n)), *_) = made(w); a, g1, g2 = w.ideal(w.request(attempts=[(K_, F_)], gates=(0, 0))); r, z = signs(w, (a,), (g1,), m); restart(w, q); s, y = signs(w, (a,), (g2,), n)
    return gives_s1(w, r, z, s, y, slice(0, 5))
@needs
def five(net):      # two quorums with no honest party in common
    w = World(net, 5); q, ((K_, F_, (m, n)), *_) = made(w); a, gate = attempt(w, (K_, F_)); r, z = signs(w, (a,), (gate,), m, who=(1, 2, 3)); s, y = signs(w, (a,), (gate,), n, who=(1, 4, 5)); return gives_s1(w, r, z, s, y, slice(0, 5))
unmark = lambda e: {x: 0 * v if x[0] == "mark" else v for x, v in e.items()}
@needs
def three(net):      # the cheater fits its value to the two honest ones
    w = World(net, 3); a, gate, m = w.fit(lambda a, m: w.stock(a, m).why == "z" and w.stock(a, m).hints < 45, gates=1, n=12); r = run(w, (a,), (gate,), m).go(change=unmark)
    def fit_(got): own = {W: mix(RING[W], {j: got[j]["points"][W] for j in (2, 3)}, 1) for W in got[2]["points"]}; return got | {1: dict(points=own, tags=w.h[1].tags("all", w.h[1].ch[("run", r.name, 0), 1].d.tr.g[0], own))}
    return by_all_(r, 1, change=fit_)[1] and refused(finish(r))
def shared_F(how):
    """Two attempts on one F, with two parts K."""
    @needs
    def play(net):
        w = World(net); q, good = made(w, 8); K1, F1, m, K2, n = next((x, u, a[0], y, ms[0]) for x, u, a in good for y, _, _ in good if y != x and (ms := signable(w, y, u, 1)))
        if how == "one batch": a, b, g1, g2 = attempt(w, (K1, F1), (K2, F1))
        if how == "spent": (a, g1), (b, g2) = attempt(w, (K1, F1)), attempt(w, (K2, F1))
        if how == "side by side":
            names = [w.start(w.request(attempts=[x], gates=(0,))) for x in ((K1, F1), (K2, F1))]
            for rid, on in names:
                if len(on) < 3: return False
                w.h[0].items[F1].lock = rid; [w.h[j].first(w.h[j].ch[rid]) for j in [0] + on]
            (a, g1), (b, g2) = ([(rid, 0), (rid, 1)] for rid, _ in names)
        r, z = signs(w, (a,), (g1,), m); s, y = signs(w, (b,), (g2,), n); return gives_s1(w, r, z, s, y, slice(3, 5))
    return play
@needs
def spent_K(net):      # a batch carries K after round 5 of its attempt, which stays open
    w = World(net); q, good = made(w, 8); K1, F1, m, F2, n = next((x, u, a[0], y, ms[0]) for x, u, a in good for _, y, _ in good if y != u and (ms := signable(w, x, y, 1)))
    a, g1 = attempt(w, (K1, F1)); r = run(w, (a,), (g1,), m).go(); b, g2 = attempt(w, (K1, F2)); s = run(w, (b,), (g2,), n).go(); by_all_(r, 1); by_all_(s, 1); bare(s, "opening", what="low")
    return gives_s1(w, r, finish(r), s, finish(s))
def late_start(co):
    """Holders 2 and 3 carry a first batch on K, under the coordinator co, and 2 and 4 a later one. Then 4 starts the first."""
    @needs
    def play(net):
        w = World(net); q, ((K_, F_, (m, _)), (_, F2, _), *_) = made(w, 8); one = w.request(attempts=[(K_, F_)], gates=(0,), co=co); a, gate = w.ideal(one, who=(1, 2, 3))
        b, _ = w.ideal(w.request(attempts=[(K_, F2)], gates=(0,)), who=(1, 2, 4)); w.say(4, "discard", items=(b,))
        if "rid" not in w.ask(4, one): return False
        w.h[4].first(w.h[4].ch[a[0]]); w.h[0].items[K_].state, w.h[0].items[K_].last = "bound", a; r = run(w, (a,), (gate,), m, who=(1, 3, 4), co=co).go(5); r.step(); return len(r.got) == 3
    return play
@needs
def two_slots(net):      # K in the first slot and F in the second
    w = World(net); a = w.ideal(w.request(parts=[("K", 0)] * 6 + [("F", 1)] * 6, k=2)); K_, F_, m = next((x, y, ms[0]) for x, y in zip(a[:6], a[6:]) if (ms := signable(w, x, y, 1)))
    b, gate = w.ideal(w.request(attempts=[(K_, F_)], gates=(0,), k=2)); r = run(w, (b,), (gate,), m).go(); by_all_(r, 1); V = bare(r, "opening", what="low")
    y = w.h[0].items[F_].y; off = (mix(P, {j: NEv(w.keys, j).wire(y, 1) for j in (1, 2)}, 0) - w.g.part("F", w.reg[F_]).y) % Q
    return off.any() and ((V - low_of(w, b, m)[0] - gate_of(w, gate) + w.g.mv(np.concatenate([0 * off, 0 * off[:1], off])).ravel()) % Q == 0).all()
def lost(how):
    """A batch that has gone on fails or stays open, so that a spoil may show its K. Then K serves again, and z less K gives c s1 there."""
    @needs
    def play(net):
        w = World(net); q, ((K_, F_, (m, _)), *_) = made(w); rid, on = w.start(w.request(attempts=[(K_, F_)]))
        w.tell(w.good, "reply", chain=rid, r=1, values={}) if how == "stop" else how == "release" and w.tell(w.good, "release", chain=rid)
        r, z = sign_on(w, K_, F_, m); return z is not None and ((z[:3] - w.g.part("K", w.reg[K_]).y) % Q == times(r.c.p.head[0].c, w.g.s1[:3], Q)).all()
    return play
@needs
def late_pass(net):      # the values of a check by all arrive after the batch has failed
    w = World(net); q, ((K_, F_, (m, _)), *_) = made(w); rid, on = w.start(w.request(attempts=[(K_, F_)], gates=(0,))); L = Lead(w, rid, (0,) + w.all)
    by_all_(L, 1, ("batch", rid), change=lambda got: w.tell(w.good, "reply", chain=rid, r=1, values={}) and got); return signs(w, ((rid, 0),), ((rid, 1),), m)[1] is not None
@needs
def other_kid(net):      # a second dealer copies the public key, and the holders approve the message under the kid of its deal
    w = World(net); a, gate, m = w.fit("sign", gates=1); [w.h[j].approve(kid=deal(w, j, stored(w, j, True), dealer=b"hostile"), message=m) for j in w.good]
    r, z = signs(w, (a,), (gate,), m, approve=()); return verifies(w, r, z, m)


def xi(w, r, L, d): return NEv(w.keys, d, clear=True).known(P, ("deal", r.name, L), 5, d)      # what a corrupt dealer knows
def on_list(L, **profile):
    """D' opens for this list, and holder 1 takes off what it knows."""
    @needs
    def play(net):
        w = World(net, **profile); at = parts(w); r = opened_batch(w, at); D = r.step(lst=L)["diff", L].ravel()
        return len(r.got) > 2 and ((D + L.count(1) * xi(w, r, L, 1)) % Q == carried(w, at[0][0])).all()
    return play
@needs
def unasked(net):      # two lists fill the cap, and the reply with D' for a third list comes with no request
    w = World(net); r, lists = opened_batch(w, parts(w)), ((1, 2), (2, 3), (2, 4)); [r.step(L != lists[2], lst=L) for L in lists]
    c = w.h[2].ch[r.name]; return not c.shut and len(c.p.made) > w.f + 1
@needs
def one_list(net):      # two batches name one list
    w = World(net); at = parts(w, n=2); D = [opened_batch(w, (a,)).step(lst=(1, 2))["diff", (1, 2)].ravel() - carried(w, a[0]) for a in at]; return ((D[0] - D[1]) % Q == 0).all()
@needs
def two_lists(net):      # one honest party has started, and answers for two lists in one round
    w = World(net); r = opened_batch(w, parts(w), who=(1, 2)); a, b = (r.tell("ask", chain=r.name, r=1, kk=1, lst=L) for L in ((1, 3), (1, 4))); got = mix(P, {j: a[j][("diff", (1, 3)), 0] - b[j][("diff", (1, 4)), 0] for j in (1, 2)}, 0)
    return ((got - sum(t * w.clear.known(P, ("deal", r.name, L), 5, d) for t, L in ((-1, (1, 3)), (1, (1, 4))) for d in L)) % Q == 0).all()
lam = lambda r, L, d, m, g: values(P, 55, None, "lambda", H((L, g), d, m["V"], m["N"])).reshape(11, 5)
def twice(how):
    """Holder 4 is corrupt, and the honest dealer 3 is asked again after a second D' for its list."""
    @needs
    def play(net):
        w = World(net, bad=(4,)); at, L = parts(w), (3, 4); r = opened_batch(w, at); D = r.step(lst=L)["diff", L]; g1 = r.c.d.tr.g[-1]; one = r.say(3, "deal", chain=r.name, lst=L); D2 = (D + 1) % Q
        if how == "round": r.step(False, lambda e: {("diff", L): D2}, lst=L); g2 = r.c.d.tr.g[-1]
        else: r.step(change=lambda e: e | {("diff", L): D2}, lst=(1, 2)); g2 = g1
        two = r.say(3, "deal", chain=r.name, lst=L); a, b = lam(r, L, 3, one, g1), lam(r, L, 3, two, g2); e = (one["e"] - two["e"] - (a * D.ravel() % Q).sum(1) + (b * D2.ravel() % Q).sum(1)) % Q
        return ((solve(a - b, e.astype(np.int64), Q)[0] + xi(w, r, L, 4) + D.ravel()) % Q == carried(w, at[0][0])).all()
    return play
@needs
def two_readings(net):      # the same bytes are the dealing of one list at 2 and 3, and of another list at 4
    w = World(net); r = opened_batch(w, parts(w)); r.step(lst=(1, 2)); r.step(lst=(1, 3)); ls = dealt_(r, (1, 2), to=(0, 1, 2, 3)); r.say(4, "reply", chain=r.name, r=3, values=(ls[1], ls[2]), lst=(1, 3))
    true, seen = NP(NEv(w.keys, 4), 1, r.name, r.c.d.tr, Drop(net)), []; gen = lines(true, r.c.d); pump(gen, true)
    for n in range(4, 10):
        x = w.h[4].ch[r.name].now[0]; r.step(); a, b = val(B, x.terms(0)), val(B, true.all[n, x.name].terms(0)); seen.append(((mix(B, {j: r.got[j][x.name, 0] for j in (1, 2, 3)}, 4) ^ r.got[4][x.name, 0] == a ^ b).all(), (a != b).any())); next(gen)
    return all(u for u, _ in seen) and any(v for _, v in seen)
@needs
def forged(net):      # the message of the honest dealer 2 is changed on its way, and the others send their points of its row
    w = World(net); at, L = parts(w), (1, 2); r = opened_batch(w, at); D = r.step(lst=L)["diff", L].ravel(); g, keep = r.c.d.tr.g[-1], {}
    def change(ls): keep["true"] = lam(r, L, 2, ls[2], g); ls[2]["N"] = bump(ls[2]["N"]); keep["false"] = lam(r, L, 2, ls[2], g); return ls
    dealt_(r, L, change); r.who.remove(2); r.go(); C = folded(r, 1, ("batch", r.name)); ends_(C); got = C.tell("dealers", check=C.name)
    row = mix(F, {j: got[j][2]["F"] for j in (1, 3)}, 0)[0]; return ((solve(keep["true"] - keep["false"], row, Q)[0] + xi(w, r, L, 1) + D) % Q == carried(w, at[0][0])).all()
@needs
def two_stamps(net):      # the same change, on two views that differ only in the value of the stamp modulo q. Two rows under one stamp give the stamp, and then the tie
    w = World(net); at, L = parts(w), (1, 2); t = w.twin(1, "twin"); r = opened_batch(w, at, who=(1, 2, 3, 4, t)); D = r.step(lst=L, by=w.all)["diff", L].ravel(); g = r.c.d.tr.g[-1]
    ls = r.tell("deal", L, chain=r.name, lst=L); m = ls[2] | dict(N=bump(ls[2]["N"])); views, got = [], []
    for who, add in (((1, 3), 0), ((t, 4), 1)):
        x = m | {("g0", "F"): (m["g0", "F"] + add) % Q}; V = Lead(w, r.name, who); V.tell("reply", chain=r.name, r=2, values=(ls[1], x), lst=L); V.go(send=False)
        views.append((folded(V, 1, ("batch", r.name), 99).go(send=False), x["g0", "F"]))
    for (C, u), (other, _) in zip(views, views[::-1]):      # each view gets all echoes that there are
        ends_(C, echoes(other) | echoes(C)); pts = C.tell("dealers", check=C.name)
        got.append((mix(F, {j: v[2]["F"] for j, v in pts.items()}, 0), values(F, 1, None, "t2", w.h[C.who[0]].ch[r.name].d.tr.fact[2, "last"]), u))
    (a, s, u), (b, z, v) = got; stamp = F.mul(F.sub(F.add(F.sub(a, b), F.mul(s, u)), F.mul(z, v)), F.inv(F.sub(s, z))); row = F.sub(a, F.mul(s, F.sub(stamp, u)))[0]
    return ((solve(lam(r, L, 2, ls[2], g) - lam(r, L, 2, m, g), row, Q)[0] + xi(w, r, L, 1) + D) % Q == carried(w, at[0][0])).all()
@needs
def early(net):      # the check by all runs after round 6, and a false carry follows
    w = World(net); at = parts(w); r = opened_batch(w, at); r.step(lst=(1, 2)); dealt_(r, (1, 2)); r.go(4); ok = by_all_(r, 1, ("batch", r.name))[1]; r.step(change=lambda e: {x: v ^ 1 for x, v in e.items()}); r.go()
    return ok and (sums(w, r.name) != carried(w, at[0][0])).any()
false_sums = lambda move: lambda net: small(net, 1, {1: move}, rate=0)[:2] == (True, False)
no_weights = both_(next_number, lambda x, m, *a: 0 * m if x == "lam" else m)
@needs
def later_check(net):      # a batch that is kept is checked again after the release on its K
    w = World(net); q, ((K_, F_, (m, _)), *_) = made(w); b = opened_batch(w, [(K_, F_)]); b.step(lst=(1, 2)); dealt_(b, (1, 2)); b.go(); by_all_(b, 1, ("batch", b.name)); g = b.c.d.tr.g[-1]
    r, z = signs(w, ((g, 0),), ((g, 1),), m); w.h[1].items[K_].y = Box(own={1: r.say(1, "sign", run=r.name, i=0)[:768].reshape(3, 256)})
    C = folded(b, 2, ("batch", b.name), who=(1, 2, 3, 4)); got = ends_(C); o = values(F, 5, None, "w", ("weights", C.c.d.tr.g[0]), 0); cs = times(r.c.p.head[0].c, w.g.s1, Q).ravel()[:5]
    return cs.any() and not F.add(mix(F, {j: got[j]["points"]["F"] for j in (1, 2)}, 0), F.total(F.sc(cs, o))).any()


def stored(w, j, zero=False):
    """The key as a dealer hands it to holder j: points in the first slot."""
    return {a: dict(own={u: 0 * x if zero else x for u in ((j, 0, "value") if zero else (j,))}) for a, v in vars(w.g.mine).items() for x in [NEv(w.keys, j or 1).wire(v)]}
def keyed(w, C, who):
    """The part of the last Y modulo p that reads the key, on the points of 'who', or on values at 0."""
    ev, zero = NEv(w.keys, who), Box(**{a: Box(**v) for a, v in stored(w, who, True).items()}); d = C.c.d
    Y = [replay(ev, Box(parts=[(Box(**(vars(x) | k)), i, n) for x, i, n in d.parts], k=1, tr=d.tr), Drop(w.net))["check"].ends[W_][1:2] for k in ({}, dict(key=zero))]; return W_.sub(*Y)
def planted(w, read):
    """Holder 2 holds false points. The others carry a run and its check, and the last points of 2 differ from those that the others fix."""
    a, gate, m = w.fit("sign", gates=1); r = run(w, (a,), (gate,), m)
    if 2 not in r.who: return False
    r.go(by=(1, 3, 4)); C = folded(r, 1); got = ends_(C); Y = lambda j: got[j]["points"]["P"][1:2]; off = W_.sub(mix(W_, {j: Y(j) for j in (1, 3)}, 2), Y(2))
    return off.any() and (read(keyed(w, C, 1), off) == keyed(w, C, 0)).all()
deal = lambda w, j, key, **more: w.h[j].dealt(**(dict(dealer=b"dealer", salt=b"salt", profile=w.p, setup=w.keys.kid, number=j, key=key, pub=w.g.plainpub) | more))
@needs
def plant(net):      # a dealer of another key names the kid of the true key at a holder whose pass was held back
    w = World(net, skip=(2,)); deal(w, 2, {a: dict(own={2: v["own"][2]}) for a, v in stored(w, 2, True).items()}, kid=w.kid); return planted(w, lambda mine, off: mix(W_, {1: mine, 2: off}, 0))
@needs
def swapped(net):      # the string of an honest dealer for holder 3 also reaches holder 2. The play grants this, and the links of a dealer rule it out
    w = World(net, skip=range(5)); w.kid = deal(w, 1, stored(w, 1)); w.groups[w.kid] = w.g; w.h[0].take(kid=w.kid, profile=w.p, key=w.g.plainkey, pub=w.g.plainpub); [deal(w, j, stored(w, j)) for j in (3, 4)]
    deal(w, 2, {a: dict(own={2: v["own"][3]}) for a, v in stored(w, 3).items()}, number=3); return planted(w, W_.add)
def fetched(w, kid, seeds, setup):
    """Holder 2 works on seeds that the adversary has. Three messages of Fetch under one challenge give its points of c s2, and so 64 coefficients."""
    A, b, h, known = [], [], w.h[2], Box(N=w.N, f=w.f, sets=w.keys.sets, seeds={2: seeds}); zero = Box(**{a: Box(**v) for a, v in stored(w, 2, True).items()})
    def batch(**k):
        q = w.request(kid=kid, setup=setup, **k); rid = w.ask(0, q, kid=kid)["rid"]; w.ask(2, q, kid=kid)["rid"]; [w.ask(j, q, kid=kid) for j in (3, 4)]
        for j in (0, 2): w.h[j].kid = kid; w.h[j].first(w.h[j].ch[rid])
        return [(rid, i) for i in range(6)]
    x = batch(parts=[("K", 0)] * 3 + [("F", 0)] * 3); x = batch(attempts=list(zip(x[:3], x[3:])), gates=(0, 0, 0))
    for a, gate in zip(x[:3], x[3:]):
        r = run(w, (a,), (gate,), b"m", who=(2,), approve=(2,), kid=kid); r.step(False); got = r.say(2, "ask", chain=r.name, r=2, kk=1)[("fetch", "w", 0), 0]; d = Box(**(vars(r.c.d) | dict(key=zero)))
        s = pump(rounds(s := NP(NEv(known, 2), 1, d.name, d.tr, Drop(w.net)), d), s); y = s.all[2, ("fetch", "w", 0)]; A.append(y.tensor(0)[0]); b.append(((got - val(N_, s.form(y, 1, 0, (0,)))) % p).reshape(26, 24)[:, 0])
    c = r.c.p.head[0].c; return (mix(N_, {1: times(c, NEv(w.keys, 1).wire(w.g.mine.p2), p)[0, :64], 2: solve(np.concatenate(A), np.concatenate(b), p)[0]}, 0) == times(c, w.g.s2, p)[0, :64]).all()
false_seeds = lambda w: {U: H("false", U, size=32) for U in w.keys.seeds[2]}
@needs
def with_seeds(net):      # a hostile dealer of a second key hands seeds over with it
    w = World(net); w.h[2].store[w.kid].key = Box(**{a: Box(**v) for a, v in stored(w, 2).items()}); deal(w, 2, stored(w, 2, True), dealer=b"hostile", seeds=false_seeds(w)); return fetched(w, w.kid, false_seeds(w), w.keys.kid)
@needs
def other_setup(net):      # the string of an honest dealer for one set-up reaches the process of another set-up, whose seeds and pair keys the adversary has. The play grants this
    w = World(net, skip=(2,)); w.h[2].setup = w.h[0].setup = b"second set-up"; w.h[2].keys.seeds[2] = false_seeds(w); kid = deal(w, 2, stored(w, 2)); w.groups[kid] = w.g
    return kid and w.h[0].take(kid=kid, profile=w.p, key=w.g.plainkey, pub=w.g.plainpub) and fetched(w, kid, false_seeds(w), b"second set-up")


def served(g, a, gate, m):
    """One run under the honest coordinator, with its audit. Gives the signature, or None if the run breaks off."""
    try: out = g.serve((a,), (gate,), m)[1]; g.audit(); return out
    except (Stop, ValueError, AttributeError, TypeError): return None
def on_the_wire(w, j, move):
    """The network may change a message on its way to j, and may deliver it again."""
    take = w.h[j].recv
    def recv(**m): return move(m, take)
    w.h[j].recv = recv
first_reply = lambda m: m["body"]["op"] == "reply" and m["body"]["r"] == 1 and type(m["body"]["chain"]) is bytes
def rewritten(net):      # nobody is corrupt, and the network changes the reply to Top for holder 2
    w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1, k=2, at=0); g = Co(w)
    on_the_wire(w, 2, lambda x, take: take(**(x | dict(body=x["body"] | dict(values={u: bump(v) for u, v in x["body"]["values"].items()})) if first_reply(x) else x))); served(g, a, gate, m); return 2 in g.named
def repeated(net):      # nobody is corrupt, and the network delivers the reply to Top twice to two holders
    w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1); g = Co(w)
    for j in (2, 3): on_the_wire(w, j, lambda x, take: [take(**x) for _ in range(1 + first_reply(x))][0])
    return served(g, a, gate, m) is None
def late_answer(net):      # nobody is corrupt, and the answer of holder 2 on two slots arrives after the request for the plain form in the same round
    w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1, k=2, at=0); g, late = Co(w), {}
    def tap(j, x, out):
        q = x["body"]; at = q.get("chain"), q.get("r")
        if (j, q["op"]) != (2, "ask"): return out
        if q["kk"] == 2: late[at] = out; return None
        return late.pop(at, out)
    g.tap = tap; served(g, a, gate, m); return 2 in g.named
def other_coordinator(net):      # a second coordinator is corrupt, and releases the run of the first at two holders
    w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1); g = Co(w)
    def tap(j, x, out):
        if j in (2, 3) and first_reply(x): w.say(j, "release", 2, chain=x["body"]["chain"])
        return out
    g.tap = tap; return served(g, a, gate, m) is None
def cheats(j, move, how, judge, why="sign"):
    def play(net): w = World(net, bad=(j,)); a, gate, m = w.fit(why, gates=1); g = Co(w, cheat={j: move}, how={j: how}); return judge(g, served(g, a, gate, m), w, m)
    return play
empty = lambda kind: lambda x, m, *a: m if x[:1] != (kind,) or not np.size(m) or m is None else m[:0] if type(m) is np.ndarray else m | dict(points={W: v[:0] for W, v in m["points"].items()})
odd = lambda move: cheats(2, move, None, lambda g, sig, w, m: g.named != {2} or sig is None or not w.g.verify(sig, m))
framed = lambda g, *a: g.named - set(g.cheat)
def twofold(net):      # holder 4 answers a summary with a report and with a false point, and the network delays the answers of holder 3
    both = lambda x, m, *a: [dict(report=True), dict(points={W: bump(v) for W, v in m[0]["points"].items()})] if x == ("answers",) else m
    w = World(net, bad=(4,)); a, gate, m = w.fit("sign", gates=1); g = Co(w, cheat={4: both_(lie("top"), both)}); g.tap = lambda j, x, out: None if (j, x["body"]["op"]) == (3, "summary") else out
    served(g, a, gate, m); return framed(g)
def odd_in_a_batch(kind):      # among seven, beside a false difference
    def play(net):
        hollow = lambda x, m, *a: {W: v[:0] for W, v in m.items()} if x[:1] == (kind,) else m
        try: return small(net, 1, {1: lie("diff"), 2: hollow}, N=7, rate=0)[2].named != {1, 2}
        except (Stop, ValueError, IndexError): return True
    return play


S1, Y, NAMED, STALL, SUMS, S2 = "two releases on one nonce give s1, or polynomials of it", "the carried vector shows", "an honest holder is named", "an honest run gives no signature", "a batch passes with false sums", "a sum on the key shows"
TABLE = [(a, "%s (%s)" % (b, a), c) for a, b, c in [
    ("N = 3f + 1", S1 + ", among five", [five]), ("N = 3f + 1", "a refused z is released, among three", [three]), ("rank of the code", Y, [on_list((1,), nd=1)]),
    ("kid of a deal", S2, [plant]), ("a deal names the number", S2 + ", if the string for one holder reaches another", [swapped]), ("a deal names the setup", "64 coefficients of c s2 show, if the string reaches a process on known seeds and pair keys", [other_setup]), ("no seeds with a key", "64 coefficients of c s2 show, if a pass takes the pair keys too", [with_seeds]),
    ("a restart drops all", S1, [restored]), ("a fresh life", S1, [replayed(restart)]), ("approvals by kid", "a message with no approval under this kid is signed", [other_kid]),
    ("tag of the link", NAMED, [rewritten]), ("number on the link", STALL, [repeated]), ("the listed coordinator", STALL, [other_coordinator]), ("an answer names its request", NAMED, [late_answer]),
    ("an empty request leaves the serial number", S1, [replayed(lambda w, q: w.tell(w.good, "empty", serial=0, lives=q["lives"]))]), ("number of the link", S1, [replayed(via=2)]),
    ("form of the serial number", S1 + ", if the last number is kept modulo 2^64", [replayed(serial=2**64 + 1)]), ("the serial number rises", S1, [replayed()]), ("own life", S1, [replayed(restart)]),
    ("parts once", S1, [shared_F("one batch")]), ("F free", S1, [shared_F("spent")]), ("K free or bound", S1, [spent_K]), ("a batch locks its parts, still locked", S1, [shared_F("side by side")]),
    ("parts in one slot", "Low opens on another sum of hidden values", [two_slots]), ("last binding, the serial number rises", "an attempt reads K after a later batch went on", [late_start(1)]),
    ("last binding, the listed coordinator", "an attempt reads K after a later batch went on", [late_start(2)]),
    ("size of a list", Y, [on_list((1,))]), ("distinct dealers", Y, [on_list((1, 1))]), ("no second difference, one message for a list", Y, [twice("round")]), ("places of a reply, one message for a list", Y + ", if a further place overwrites an earlier reply", [twice("extra")]),
    ("rid in sources", "the difference of two carried vectors shows", [one_list]), ("list in zeros", "a difference of hidden lines shows on one honest start", [two_lists]), ("the chain takes the list", "bare points of products show", [two_readings]),
    ("stamp", Y, [forged]), ("parts in the stamp", Y, [forged]), ("rows of dealers after the echoes", Y + ", on two views", [two_stamps]), ("a list with a request", "a holder takes D' for more lists than the cap allows", [unasked]),
    ("coins of a dealer", SUMS, [false_sums(no_weights)]), ("root of the link", SUMS, [false_sums(fitted)]), ("tie", SUMS, [false_sums(next_number)]), ("after the last row", SUMS, [early]),
    ("items move at the first pass only", S1, [passed_twice]), ("a batch keeps copies", "a later check shows a sum on c s1", [later_check]),
    ("a stop drops the parts", "a part of a failed batch serves again and is released", [lost("stop")]), ("a release drops a batch with no pass", "a part of a failed batch serves again and is released", [lost("release")]),
    ("a batch locks its parts", "a part of a batch that has not passed serves again and is released", [lost("open")]),
    ("it names another form", "the sender of an empty message is not named, or the run breaks", [odd(empty(a)) for a in ("shift", "all", "low", "test", "z")] + [odd(both_(FOLD, empty(a))) for a in ("level", "ends")] + [odd_in_a_batch("answer"), odd_in_a_batch("row")]),
    ("2f + 1 points fit", NAMED, [cheats(1, points("test"), None, framed), cheats(1, both_(FOLD, points("ends")), None, framed)]), ("answers of distinct parties", NAMED, [twofold]),
    ("the summary is formed from the messages", "a liar is cleared", [cheats(2, lie("top"), None, lambda g, *a: g.stat["failed"] and not g.named and not g.owe)]),
    ("reports and points count together", "a false prover is never named", [cheats(2, lie("top"), "tags", lambda g, *a: g.owe == {2} and not g.named)]),
    ("Verify", "a triple that has no encoding goes out", [cheats(2, lie("z"), None, lambda g, sig, w, m: sig is not None and not w.g.verify(sig, m))])]]
IDLE = [(a, a, c) for a, c in [
    ("order of a list", [on_list((2, 1))]), ("no pass after a stop", [late_pass]),
    ("last binding", [late_start(1), late_start(2)]), ("the serial number rises", [late_start(1)]), ("the listed coordinator", [late_start(2)]), ("a batch locks its parts", [shared_F("side by side")]), ("still locked", [shared_F("side by side")]),
    ("no second difference", [twice("round")]), ("places of a reply", [twice("extra")]), ("one message for a list", [twice("round"), twice("extra")])]]
IDLE = [(a, b + (" alone, in the move of its pair" if i > 1 else ""), c) for i, (a, b, c) in enumerate(IDLE)]
if __name__ == "__main__": main(TABLE, IDLE)
