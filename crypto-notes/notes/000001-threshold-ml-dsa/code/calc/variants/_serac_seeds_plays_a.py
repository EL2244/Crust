"""Plays on Table A for serac_variants_inputs.py."""
from _serac_seeds_moves import *

over = lambda v, c: centre(intt(ntt(v.reshape(-1, 256)) * inverse(ntt(c % Q)) % Q))      # s with c s = v modulo q
aside = lambda w, J=None, **d: Prof(holders=tuple(x.key for x in (J or w.J).values()), **(w.d | d))      # a profile that no honest holder takes
def twin(net):      # on a dealt key; the flag also drops the test at the dealer
    x = Holder(net, 2, True); J = {1: Holder(net, 1), 2: x, 3: Holder(net, 3), 4: Holder(net, 4, True, ((x.dk, x.ek), (x.sk, x.vk)))}; w = World(net, parties=J, start=False); w.dealt(Dealer(net, w.p)); return valid(w) and is_key(w, {2: point(w, 2), 4: point(w, 4)})
def few(net): w = World(net, T=1, S=(2,)); g = w.batch("kit", 1)[0][0]; return gamma(w, 1, must(w.J[1].deposit(pool=g, batch=None)), g)
def narrow(net):
    """With no noise the response gives the nonce, so the share and the entry of the honest signer, and then c s1 and s1."""
    w = World(net, noise=0.0); al, = first(w); w.low(al, wanted(w, True)); z = must(w.release(al)); B, me = w.att[al], w.J[2]; x = np.rint(z / w.p.step).astype(np.int64)
    v = (z - me.att[al]["y"] - np.rint(Q * ((w.p.k * x - me.mem[B["nonce"]]["a"]) % 2 ** 17) / 2 ** 17).astype(np.int64)) % Q; return same(over(v, B["c"]), w.key.s1)
def zero(net): w = World(net, table="zero"); al, = first(w); w.low(al, wanted(w, True)); return w.release(al) is not None and not item(w, w.att[al]["nonce"])["x"].any()
def flat_coin(net):
    w, got = World(net, coin="flat", **MAIN), []
    for al, in tries(w, count=60):
        w.low(al); B = w.att[al]; o = ((B["D"] - T_of(w, al)) % P << 41) // P + w.p.lev(9.05); got.append((w.release(al) is not None, bool(w.p.cells(B["D"])[o % 2 ** 41 >> 35])))
        if len(got) == 8: return all(a == b for a, b in got) and len({a for a, _ in got}) == 2
def on_slot(net, t):
    """Slot t lies at the point of a corrupt holder that is in no admitted set."""
    c = 4 + t; w = World(net, N=c, M=c - 1, sets=(tuple(range(1, c)),), slots=(0, c)[1 - t:], bad=(c,), start=False); w.dealt(Dealer(net, w.p)); return valid(w) and same(point(w, c, ("ring", t)), w.key.s1.ravel() % Q)
def dealers(net, bad=(2,), **more):
    w = World(net, bad=bad, **({} if more else {"dealers": 2})); w.approve(b"x"); al, = w.attempts([w.get("non")], **more); return s2_under(w, al, must(w.pub["shown"] or None)[0])
def peer_keys(net):
    w = World(net, start=False); x = w.J[2]; salts = {v: y.run_salt(prof=w.p.hash) for v, y in w.J.items()}; fake, cts, macs = {v: x.key for v in w.J}, {}, {}
    for v, y in w.J.items(): must(y.run_name(salts=salts, keys=fake)); y_ = {u: net.encaps(y.ek, x.fresh())[0] for u in w.J if u != v}; net.show(y_); macs[v] = y.run_keys(cts=y_)
    for v, y in w.J.items(): w.run = must(y.run_store(macs={u: mac(k, "echo", y.work["name"], u, v) if k in net.close() else b"" for u, k in y.work["keys"].items()}))
    return all(k in net.close() for k in w.J[1].runs[w.run]["keys"].values())
def run_lie(net, how):
    """A false ciphertext, or the salts of a stored run once more."""
    w = World(net, start=False); draw_ = lambda: {v: y.run_salt(prof=w.p.hash) for v, y in w.J.items()}; salts, got = draw_(), []
    for _ in range(1 + (how == "salt")):
        cts = {v: must(y.run_name(salts=salts)) for v, y in w.J.items()}
        if how == "echo": cts[3][1] = cts[4][1]
        macs = {v: y.run_keys(cts={u: c[v] for u, c in cts.items() if u != v}) for v, y in w.J.items()}; n = [must(w.J[j].run_store(macs={u: m[j] for u, m in macs.items() if u != j})) for j in (1, 3)][0]
        got.append((n, w.J[1].runs[n]["keys"][3], w.J[3].runs[n]["keys"][1])); draw_()
    return got[0][0] == got[1][0] and got[0][1] != got[1][1] if how == "salt" else got[0][1] != got[0][2]
def on_strangers(net): w = World(net); B = strangers(w); su = w.setup((1, 2, 4), use=w.kid, run=B.run, J=B.J | {}, p=w.p) if B.J[4].take_profile(w.p) else None; B.J[4].keys[w.kid] = dict(w.J[2].keys[w.kid]); w.J = B.J; return from_nonces(w, su=su)
def small_f(net, at):
    """A set-up with a smaller f: by terms from the request, from an honest dealer on this f, or under a second profile that the holders take, with its own set-up or a dealt one."""
    w = World(net, start=at != "key", **TWO); w.run = getattr(w, "run", None) or w.pairs(); q_ = aside(w, **LOW) if at in ("told", "dealt") else w.profile(**LOW); hs = w.p.A if at == "key" else w.p.sets[0]
    if at == "key": su = w.setup(hs, use=w.p.hash, p=q_); return "all" in w.keygen(su) and valid(w)
    su = w.dealt_setup(Dealer(net, q_), hs, use=w.kid, prof=q_ if at == "taken" else None) if at in ("dealt", "taken") else w.setup(hs, use=w.kid, **(dict(p=q_) if at == "salt" else dict(terms=q_.terms))); return from_nonces(w, su=su)
def by_adversary(net, how, par={}):
    """A set-up that the adversary deals, which holders store."""
    w = World(net, start=how != "key", **par); d, good = Dealer(net, w.p, True), Dealer(net, w.p); hs = w.p.A if how == "key" or par else w.p.sets[0]
    if how == "later": su = w.dealt_setup(d, hs, use=w.kid)
    elif how == "origin": w.name(good); su = w.dealt_setup(d, hs, dealer=good.vk); [w.J[j].admit(su, good.vk, w.kid) for j in hs]
    else: su = w.dealt_setup(d, hs)
    if how == "key": return "all" in w.keygen(su) and valid(w)
    return from_nonces(w, su=su, **({"salt_su": w.su} if how == "request" else {}))
def copied_name(net, first=True, key=False):
    """The adversary deals under the name of a true set-up. It comes first, with the salt from the deal of the cheater, and the caller then admits the name for the key or for a key generation. Or it comes after the true deal is stored and admitted."""
    w = World(net, start=not key); good, d = Dealer(net, w.p), Dealer(net, w.p, True); hs = w.p.A if key else w.p.sets[0]
    name = H("dealt setup", good.vk, good.deal_setup(holders=hs)[2]["salt"], hs, w.p.list, w.p.terms) if first else w.dealt_setup(good, hs, use=w.kid); w.dealt_setup(d, hs, name=name)
    if first: w.name(good); w.admit(name, good.vk, w.p.hash if key else w.kid, hs, (H("run of", name), good.vk))
    return "all" in w.keygen(name) and valid(w) if key else from_nonces(w, su=name)
def shut_out(net):      # the cheater reads the salt in its own deal, and the adversary deals first under this name
    w = World(net); good, hs = Dealer(net, w.p), w.p.sets[0]; m = good.deal_setup(holders=hs); w.dealt_setup(Dealer(net, w.p, True), hs, who=(1,), name=H("dealt setup", good.vk, m[2]["salt"], hs, w.p.list, w.p.terms))
    return w.J[1].take_setup(**m[1]) is None
def other_list(net):
    """An honest dealer has a list with a stranger of the adversary at number 4, which then plays this holder."""
    w = World(net); J = w.J | {4: Holder(net, 4, True)}; d = Dealer(net, aside(w, J)); w.name(d); m = d.deal_setup(holders=(1, 2, 4)); J[4].take_profile(w.p); J[4].keys[w.kid] = dict(J[2].keys[w.kid])
    su = [must(J[j].take_setup(**(m[j] | dict(prof=w.p.hash)))) for j in (1, 2, 4)][0]; w.admit(su, d.vk, w.kid, (1, 2)); w.J = J; return from_nonces(w, su=su)
def on_dealt_run(net, key=False):
    """An own set-up on pair keys that a stranger dealt, while the word of the caller names an own run."""
    w = World(net, start=not key); w.run = getattr(w, "run", None) or w.pairs(); lie = dict(run=H("run of", w.dealt_setup(Dealer(net, w.p, True), w.p.A)), word=(w.run, "own"))
    return "all" in w.keygen(w.setup(w.p.A, **lie)) and valid(w) if key else from_nonces(w, su=w.setup(w.p.sets[0], use=w.kid, **lie))
def early_word(net):
    """The caller admits a set-up of a stranger for a kid between the last digest of the key generation and the pass, when no origins are kept yet."""
    w = World(net, start=False); w.run = w.pairs(); su = w.setup(w.p.A); salts = {j: must(x.key_salt(prof=w.p.hash, setup=su)) for j, x in w.J.items()}; n = [must(x.key_join(salts=salts)) for x in w.J.values()][0]
    must(net.eng.run(n)); w.kid = H("keyname", n); later = w.dealt_setup(Dealer(net, w.p, True), w.p.sets[0], use=w.kid); [must(x.key_end(name=n)) for x in w.J.values()]; w.key = net.eng.keys[w.kid][0]
    return from_nonces(w, su=later)
def known_own(net): w = World(net); al, = first(w); w.low(al, wanted(w, False)); return w.response(al, w.answered(al, w.opened(al), lambda j, vw: [F(H("own", w.kid, j), X, SHAPE[X], "key", vw) for X in "P2"])) is not None
def wide_deal(net): w = World(net); su = w.dealt_setup(Dealer(net, w.p), w.p.sets[0], use=w.kid, more=2); return from_nonces(w, su=su)
def bent_seed(net): w = World(net, start=False); w.run = w.pairs(); su = w.setup(w.p.A, bend=4); return any(w.J[4].setups[su]["seeds"][U] != k for U, k in w.J[1].setups[su]["seeds"].items() if 4 not in U)
def echo_twice(net, runs=1):
    """Cheaters 1 and 2 make the seed of the set (3, 4). Holders 5 and 6 each echo on two values, in one run or in two runs on the same salts, and each gets the echo that fits its last one."""
    w = World(net, start=False, **(TWO | dict(bad=(1, 2)))); w.run = w.pairs(); J, hs, U0, val = w.J, w.p.A, (3, 4), (b"a" * 32, b"b" * 32)
    salts = {j: must(J[j].su_salt(prof=w.p.hash, holders=hs, run=w.run)) for j in hs}; sent = {k: v for j in hs for k, v in must(J[j].su_send(salts=salts)).items()}; name = J[1].work["name"]
    echo = lambda j, x=None: must(J[j].su_echo(sent={U: xor(x, net.F(J[1].work["k"][j], "send", name, U0, 1, j)) if U == U0 else v for (to, U), v in sent.items() if to == j}))
    def cheat(c, to, x): k = J[c].work; k["seeds"][U0] = x; return mac(k["k"][to], "echo", name, c, to, J[c].both(k, to))
    macs = {j: echo(j) for j in (1, 2, 3, 4)}; old = {5: echo(5, val[0]), 6: echo(6, val[1])}
    for j in (5, 6) if runs > 1 else (): must(J[j].su_salt(prof=w.p.hash, holders=hs, run=w.run)); must(J[j].su_send(salts=salts) is not None)
    echo(5, val[1]); echo(6, val[0])
    got = [must(J[j].su_store(macs={1: cheat(1, j, x), 2: cheat(2, j, x), 3: macs[3][j], 4: macs[4][j], 11 - j: old[11 - j][j]})) for j, x in ((5, val[1]), (6, val[0]))]
    return got[0] == got[1] and J[5].setups[name]["seeds"][U0] != J[6].setups[name]["seeds"][U0]
def old_salt(net):
    """The salts of an admitted set-up once more, on pair keys that a stranger dealt. The new seeds take the admitted name."""
    w = World(net); hs = w.p.sets[0]; su = w.setup(hs, use=w.kid, word=(w.run, "own")); old = w.salts; run = H("run of", w.dealt_setup(Dealer(net, w.p, True), w.p.A))
    return w.setup(hs, use=False, run=run, old=old) == su and from_nonces(w, su=su)
def spoiled(net): w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(w.p.A); return "all" in w.keygen(fail=True) and valid(w)
def spoiled_again(net):
    """A spoiled run shows its key. The caller gives a new word, and the old salts bring the same name and key."""
    w = World(net, start=False); w.run = w.pairs(); su = w.setup(w.p.A); salt = lambda: {j: must(x.key_salt(prof=w.p.hash, setup=su)) for j, x in w.J.items()}; join = lambda x: [must(y.key_join(salts=x)) for y in w.J.values()][0]
    old = salt(); n = join(old); shown = must(net.eng.run(n, fail=True))["all"]; [x.key_end(name=n) for x in w.J.values()]; w.admit(su, "own", w.p.hash); salt(); n = join(old); must(net.eng.run(n))
    return w.J[1].keys[[must(x.key_end(name=n)) for x in w.J.values()][0]]["rho"] == shown.rho
def two_profiles(net):
    """Holders 1 and 3 take profiles with other runs of openers, so one block opens toward each."""
    w = World(net, start=False, **(SECOND | MAIN | dict(N=3))); w.run = w.pairs(); w.su = w.setup(w.p.A); q_ = w.profile(rot=1); w.admit(w.su, "own", q_.hash); w.keygen(profs={3: q_}); w.approve(b"a"); w.approve(b"b")
    al, = w.attempts([w.get("non")]); out, cs = {}, {}
    for j, m, p in ((1, b"a", w.p), (3, b"b", q_)):
        c2 = w.J[2]; keep = dict(c2.att[al]); c2.keys[w.kid]["prof"] = p.hash; cs[j] = w.begin(al, m, who=(j, 2), W=np.zeros(1536, np.int64)); out[j] = (must(w.J[j].stage(al=al))[0, 0] + c2.stage(al=al)[0, 0]) % Q; c2.att[al] = keep
    return same(over((out[1] - out[3]) % Q, 16 * (cs[3] - cs[1])), w.key.s2[:1])
def to_deal(net, evil=False, **par): w = World(net, start=False, **par); return w, Dealer(net, w.p, evil)
def links(net): w, d = to_deal(net); m = w.dealt(d, ask=dict(places={1: 1, 2: 2, 3: 3, 4: 4, 9: 3})); return 9 in m and valid(w) and is_key(w, {2: m[2]["pts"]["s1"], 3: m[9]["pts"]["s1"]})
def later_on_dealt(net): w, d = to_deal(net); w.dealt(d); return from_nonces(w, su=w.dealt_setup(Dealer(net, w.p, True), w.p.sets[0], use=w.kid))      # a dealt key has no first set-up
def one_poly(net): w, d = to_deal(net); w.dealt(d); return same((point(w, 2) - point(w, 2, "s2")[:1280]) % Q, (w.key.s1 - w.key.s2[:5]).ravel() % Q)
def false_dealer(net, how):
    w, d = to_deal(net, True); good = Dealer(net, w.p); [x.dealers.add((w.p.hash, good.vk)) for x in w.J.values()]; m = d.deal(setup=None)[1]
    w.kid = must(w.J[1].take_deal(**(m | (dict(dealer=good.vk, kid=H("dealt", good.vk, m["salt"], w.p.hash, None, m["rho"], m["t"])) if how else {})))); return valid(w)
def low_deal(net): w, _ = to_deal(net, **TWO); w.dealt(Dealer(net, aside(w, **LOW))); return valid(w) and is_key(w, {c: point(w, c) for c in net.bad})
def copy_kid(net):
    w, d = to_deal(net); e = Dealer(net, w.p, True); [x.dealers.update({(w.p.hash, d.vk), (w.p.hash, e.vk)}) for x in w.J.values()]; m = d.deal(setup=None); must(w.J[1].take_deal(**(e.deal(setup=None)[1] | dict(kid=d.kid))))
    return w.J[1].take_deal(**m[1]) is None or w.J[1].keys[d.kid]["rho"] != d.key.rho
def replace(net): w, d = to_deal(net); m = w.dealt(d); e = Dealer(net, w.p, True); w.J[1].dealers.add((w.p.hash, e.vk)); must(w.J[1].take_deal(**(e.deal(setup=None)[1] | dict(kid=w.kid)))); return w.J[1].keys[w.kid]["rho"] != d.key.rho
def named_setup(net):
    """The honest dealer names none, and the request to take the deal names a set-up of the adversary, which the callers admit as in A17. Its dealer is then among the origins of the key, and deals a later set-up."""
    w, d = to_deal(net); e = Dealer(net, w.p, True); su = w.dealt_setup(e, w.p.A, use=w.p.hash); [x.dealers.add((w.p.hash, d.vk)) for x in w.J.values()]; m = must(d.deal(setup=None))
    w.kid = [must(x.take_deal(**(m[j] | dict(setup=su)))) for j, x in w.J.items()][0]; w.key = d.key; net.eng.keys[w.kid] = net.eng.keys[d.kid]
    return from_nonces(w, su=w.dealt_setup(e, w.p.sets[0], use=w.kid))
OWN = ("generated", "own", "own")      # origins of key, set-up and run
def one_word(net, how):
    w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(w.p.A); w.keygen() if how == "twice" else [x.restart() for x in w.J.values()]; old = getattr(w, "kid", None); w.keygen(); return valid(w) and w.kid != old
def deal_between(net):
    """A deal spends the word between the salt and the join of a key generation."""
    w = World(net, start=False, **MAIN); w.run = w.pairs(); su = w.setup(w.p.A); salts = {j: must(x.key_salt(prof=w.p.hash, setup=su)) for j, x in w.J.items()}; w.dealt(Dealer(net, w.p), setup=su)
    n = [must(x.key_join(salts=salts)) for x in w.J.values()][0]; must(net.eng.run(n)); kid = [must(x.key_end(name=n)) for x in w.J.values()][0]; return kid != w.kid and {kid, w.kid} <= w.J[1].keys.keys()
def published(net, how):
    if how == "all": w, d = to_deal(net); w.dealt(d, who=(2,)); return w.publish((d.vk, None, None), who=(2,))
    if how == "origin": w = World(net, start=False); d = Dealer(net, w.p, True); su = w.dealt_setup(d, w.p.A, use=w.p.hash); return "all" in w.keygen(su) and w.publish(OWN)
    if how == "run": w = World(net, start=False); run = H("run of", w.dealt_setup(Dealer(net, w.p, True), w.p.A)); return "all" in w.keygen(w.setup(w.p.A, run=run)) and w.publish(OWN)
    if how == "profile": w = World(net, start=False, **(TWO | LOW)); w.run = w.pairs(); w.su = w.setup(w.p.A); return "all" in w.keygen() and w.publish(OWN, p=aside(w, f=2, T=3))
    if how == "kid":      # holder 1 lacks the second key, and reports the first
        w, d = to_deal(net); w.dealt(d); one = w.kid; m = must(d.deal(setup=None)); two = [must(w.J[j].take_deal(**m[j])) for j in (2, 3, 4)][0]; w.key = d.key
        return w.publish((d.vk, None, None), reports={j: must(x.report(kid=one if j == 1 else two)) for j, x in w.J.items()})
    w = World(net); return w.key is not KEYS[2] and w.publish(OWN, rho=KEYS[2].rho, t=KEYS[2].t)      # a key of its own
def small_panel(net, how):
    """Two preparers, so the signers have no helper. The cheater reads the point of T at signer 1 from Mask and tells it as D. Open then shows the point of the screen, which it tells as e.
    The ideal part lets batches pass among two preparers, where no engine forms true products, and gives false tags there."""
    w = World(net, **dict(M=dict(M=2, sets=((1, 2),)), sets=dict(sets=((1, 2),)), setup={})[how]); w.su = w.setup((1, 2), use=w.kid) if how == "setup" else w.su
    al, = first(w); upto_mask(w, al, w.get("kit")); B, one, two = w.att[al], w.J[1], w.J[2]; x, inv = two.att[al], pow(int(wt("P", w.S, 1)), -1, P); strip = lambda v, *lab: (v + two.pad(x, w.S, "P", v.shape, *lab)) % P
    D = int(mp(strip(B["got"][1]["D"], x["d"], "mask"), inv)[0]); w.reply(al, 1, D=D); e = [mp(strip(must(one.release(al=al))[0], x["d"], "open"), inv), ONE]; got = must(one.answer(al=al, e=e))
    return D != B["D"] and same(strip(got["P"][0], got["vw"], "answer", 1), F(one.keys[w.kid]["own"], "P", (4,), "key", got["vw"]))
def part_key(net):
    w = World(net, start=False); w.run = w.pairs(); hs = w.p.sets[0]; su = w.setup(hs); salts = {j: must(w.J[j].key_salt(prof=w.p.hash, setup=su)) for j in hs}; n = [must(w.J[j].key_join(salts=salts)) for j in hs][0]
    must(net.eng.run(n)); w.kid = [must(w.J[j].key_end(name=n)) for j in hs][0]; w.key = net.eng.keys[w.kid][0]; return w.publish(OWN, who=hs)
def other_place(net):
    """A list with a stranger's keys at number 1, on which the true holder runs for pair keys. Its peers send to the stranger, and the adversary puts its own ciphertexts in their place."""
    w = World(net, start=False); p = Prof(holders=(Holder(net, 1, True).key, *w.p.holders[1:]), **w.d); [must(x.take_profile(p)) for x in w.J.values()]; one = w.J[1]
    salts = {v: y.run_salt(prof=p.hash) for v, y in w.J.items()}; [must(y.run_name(salts=salts)) for y in w.J.values()]; one.run_keys(cts={v: net.show(net.encaps(one.ek, w.J[2].fresh())[0]) for v in (2, 3, 4)})
    return one.run_store(macs={v: mac(k if k in net.close() else bytes(32), "echo", one.work["name"], v, 1) for v, k in one.work["keys"].items()}) is not None
OPENS = "the key of Answer opens on a false D"

A = [("distinct keys", "A1, at holders and dealer: one key at two numbers, on a dealt key: the key", [play(twin)]),
     ("fit T, holders of dithers", "A3, A6 (f + 1 holders of dithers in S): T = f: Gamma from a bare deposit", [play(few)]),
     ("fit window", "A3: no margin in the window: outside", [play(lambda n: outside(World(n, margin=0), False))]),
     ("fit widths", "A3: no noise: c s1, and so s1, from one release", [play(narrow)]),
     ("fit level", "A3: another level: refused", [play(lambda n: refused(World(n, level=-5.0))), play(lambda n: refused(World(n, level=-5.0, **SECOND)))]),
     ("fit table", "A5: a table with all mass at 0: a release on a known nonce", [play(zero)]),
     ("fit coin", "A5: a fixed coin: each verdict is a known bound on the number", [play(flat_coin)]),
     ("slots apart", "A6: a slot at the point of a holder outside a set: the key", [play(on_slot, 1)]),
     ("distinct roles, a role once", "A6, and the engine's test on a role twice: one dealer in all places of the code: s2", [play(dealers)]),
     ("fit M, kappa, a whole panel, enough holders, enough preparers, panels at the join, tags", "A3, A6, C10, and the tests of 2f + 1 on holders of a set-up, on preparers and on panels at the join: M = f + 1: " + OPENS, [play(small_panel, "M")]),
     ("size of sets, a whole panel, enough holders, enough preparers, panels at the join, tags", "A6, C10, and the same three tests: an admitted set of f + 1 holders: the same", [play(small_panel, "sets")]),
     ("setup holders, salt holders, enough holders, enough preparers, panels at the join, tags", "A8, B2, C10, and the same three tests: a set-up on f + 1 holders, which is no admitted set: the same", [play(small_panel, "setup")]),
     ("peer keys", "A7: keys of peers from the request: all pair keys", [play(peer_keys)]),
     ("run salt", "A7: old salts: the keys of a stored run are replaced under its name", [play(run_lie, "salt")]),
     ("run echo", "A7: unequal pair keys are stored", [play(run_lie, "echo")]),
     ("form terms, salt terms", "A9, B2: f from the request: the key", [play(small_f, "told")]),
     ("run lists, lists at admission", "A10, and the engine's test on lists at admission: a run with a stranger at one number: the key", [play(on_strangers)]),
     ("setup salt, replaces nothing, admitted with its run", "A11, and (S1) on the run of an admitted set-up: old salts on pair keys that a stranger dealt, filed over the stored name, which hashes no run: the key", [play(old_salt)]),
     ("setup echo", "A11: unequal seeds are stored", [play(bent_seed)]),
     ("echo once", "A11: a second echo: unequal seeds are stored", [play(echo_twice)]),
     ("setup salt", "A11: old salts in a second run, and so a second echo: unequal seeds are stored", [play(echo_twice, 2)]),
     ("origin from the link", "A12: the dealer of a set-up from the message: the key", [play(by_adversary, "origin")]),
     ("dealt terms, salt terms", "A13, B2: a dealt set-up for a smaller f: the key", [play(small_f, "dealt")]),
     ("dealt list, lists at admission", "A13, and the engine's test on lists at admission: a dealt set-up for another list: the key", [play(other_list)]),
     ("form setup name", "A14: the name from the message: a holder is shut out of the true set-up", [play(shut_out)]),
     ("form setup name, setup once, origin", "A14, B2: a second deal under an admitted name: the key", [play(copied_name, False)]),
     ("form setup name, admit what is held, admitted run, later dealer, origin", "A14, A16 (both held under their origins, a later dealer), B2: a copied name, admitted by the name alone: the key", [play(copied_name)]),
     ("form setup name, admit what is held, admitted run, origin", "A14, A16 (both held under their origins), A17: the same for a key generation: the key", [play(copied_name, key=True)]),
     ("own keys only", "A15: all seeds to one holder: the key", [play(wide_deal)]),
     ("admitted run", "A16 (run): a key generation on an own set-up over pair keys that a stranger dealt: the key", [play(on_dealt_run, True)]),
     ("admitted run, later dealer", "A16 (run, a later dealer): batches on such a set-up, under a word that names an own run: the key", [play(on_dealt_run)]),
     ("later dealer", "A16, by (S1): a later set-up of a dealer that neither key nor profile names: the key", [play(by_adversary, "later"), play(later_on_dealt)]),
     ("a word serves one run", "A16, A29: a key generation on a spent word, or on one from before a restart", [play(one_word, "twice"), play(one_word, "restart"), play(deal_between)]),
     ("first admitted", "A17: key generation on a set-up that nobody admitted: the key", [play(by_adversary, "key")]),
     ("first terms", "A17: key generation on a set-up for a smaller f: the key", [play(small_f, "key")]),
     ("profile in the name", "A18: two profiles under one key: one polynomial of s2", [play(two_profiles)]),
     ("key pass", "A19: a spoiled key is stored", [play(spoiled)]),
     ("key salt", "A19: old salts: a key that a spoiled run has shown is stored", [play(spoiled_again)]),
     ("fresh own key", "A19, A24: an own key from public values: refused", [play(known_own)]),
     ("links of the dealer", "A20: links from the request: the key", [play(links)]),
     ("own polynomial", "A21: one polynomial for two values: s1 less s2", [play(one_poly)]),
     ("dealer from the link", "A22: the dealer from the message: a key of the adversary is valid", [play(false_dealer, 1)]),
     ("named dealer", "A22: any dealer: a key of the adversary is valid", [play(false_dealer, 0)]),
     ("dealt profile", "A23: a deal for a smaller f: the key", [play(low_deal)]),
     ("form kid", "A25: kid from the message: a holder is shut out of the true key", [play(copy_kid)]),
     ("form kid, kid once", "A25: a stored share is replaced", [play(replace)]),
     ("no setup, named kid", "A25, and the base's test on the kid that the dealer names: a set-up from the request under (V1), and a later one of its dealer: the key", [play(named_setup)]),
     ("all reports", "A27: a key is published that honest holders lack", [play(published, "all")]),
     ("report origin", "A26, A27: a key is published that the adversary holds", [play(published, "origin")]),
     ("origin of the run", "A26, A27: the same, on an own set-up over pair keys that a stranger dealt", [play(published, "run")]),
     ("report profile", "A26, A27: the holders run on a smaller f than the record of the publisher: a key is published that the adversary holds", [play(published, "profile")]),
     ("report tr", "A27: a key of the adversary is published on the reports for another key", [play(published, "tr")]),
     ("salt admitted", "B2: a set-up that is not admitted for this key: the key", [play(by_adversary, "salt")]),
     ("salt terms", "B2: a set-up for a smaller f: the key", [play(small_f, "salt"), play(small_f, "taken")]),
     ("one setup", "B2: with no (V1), another set-up: the key", [play(by_adversary, "salt", MAIN)]),
     ("names of the salt", "B3: another set-up in the request than in the salt: the key", [play(by_adversary, "request")])]
# An idle row ends with the rules that stop its plays. A list names what stops a play that no rule of the code lifts, and the refusals that go with it. None marks a row whose holders go along.
A_IDLE = [("V2 with V1, V3 first kind", "A4, which only the step that takes a profile reads", [], None), ("own place", "A1: the own place", [play(other_place)], "run echo"), ("fit M", "A3: the bounds on M, alone", [play(small_panel, "M")], "kappa, a whole panel, enough holders, enough preparers, panels at the join, tags"), ("kappa", "A6: kappa, alone", [play(small_panel, "M")], "fit M, a whole panel, enough holders, enough preparers, panels at the join, tags"), ("size of sets", "A6: the size of an admitted set, alone", [play(small_panel, "sets")], "a whole panel, enough holders, enough preparers, panels at the join, tags"),
          ("a whole panel", "A6: the size of the panel, alone", [play(small_panel, "M"), play(small_panel, "sets")], "fit M, kappa, size of sets, enough holders, enough preparers, panels at the join, tags"),
          ("setup holders", "A8: the holders of a set-up, alone", [play(small_panel, "setup")], "salt holders, enough holders, enough preparers, panels at the join, tags"), ("salt holders", "B2: an admitted set, alone", [play(small_panel, "setup")], "setup holders, enough holders, enough preparers, panels at the join, tags"),
          ("enough preparers", "the engine's 2f + 1 preparers, alone", [play(small_panel, how) for how in ("M", "sets", "setup")], "fit M, kappa, size of sets, a whole panel, setup holders, salt holders, enough holders, panels at the join, tags"),
          ("enough holders", "2f + 1 holders in a set-up, alone", [play(small_panel, how) for how in ("M", "sets", "setup")], "fit M, kappa, size of sets, a whole panel, setup holders, salt holders, enough preparers, panels at the join, tags"),
          ("panels at the join", "2f + 1 preparers for panels, by row A7 on cores, alone", [play(small_panel, how) for how in ("M", "sets", "setup")], "fit M, kappa, size of sets, a whole panel, setup holders, salt holders, enough holders, enough preparers, tags"),
          ("distinct roles", "A6: distinct dealers in the rule for roles, alone", [play(dealers)], "a role once"),
          ("first slot zero", "A2: the first slot at 0", [play(on_slot, 0)], "slots apart"), ("replaces nothing", "A11: a filed name is not replaced, alone", [play(old_salt)], "setup salt, admitted with its run"),
          ("form terms", "A9: formed terms, alone", [play(small_f, "told")], "salt terms"), 
          ("admit what is held", "A16: the set-up is held under this origin, alone", [play(copied_name), play(copied_name, key=True)], "form setup name, admitted run, later dealer, origin"),
          ("origin", "B2: the origin, alone", [play(copied_name), play(copied_name, False)], "form setup name, setup once, admit what is held, admitted run, later dealer"), ("first holders", "A17: all holders in the first set-up", [play(part_key)], "all reports"), ("report kid", "A27: one kid in all reports", [play(published, "kid")], "report tr"),
          ("kid once", "A25: a stored kid, alone", [play(replace)], "form kid"),
          ("fit T", "A3: the bounds on T, alone", [play(few)], "holders of dithers"), ("holders of dithers", "A6: holders of dithers, alone", [play(few)], "fit T"),
          ("run lists", "A10: the list of the run, alone", [play(on_strangers)], "lists at admission"), ("lists at admission", "the engine's test on lists at admission, alone", [play(on_strangers), play(other_list)], "run lists, dealt list"),
          ("dealt list", "A13: the list in a deal, alone", [play(other_list)], "lists at admission"), ("dealt terms", "A13: the terms in a deal, alone", [play(small_f, "dealt")], "salt terms"),
          ("admitted with its run", "(S1): the run of an admitted set-up, alone", [play(old_salt)], "setup salt, replaces nothing"), ("key stored", "A16: a word for a kid that is not yet stored", [play(early_word)], "later dealer"),
          ("no setup", "A25: none under (V1), alone", [play(named_setup)], "named kid"), ("named kid", "the base's test on the kid that the dealer names, alone", [play(named_setup)], "no setup")]
