"""Plays on Table C for serac_variants_inputs.py."""
from _serac_seeds_plays_b import *

def forged(net, how, par={}):
    w = World(net, **par); ask, msg, ctx = {}, b"never approved", b""
    if how == "S": w.approve(msg, (1, 3))
    if how == "kid": w.approve(msg, kid=b"another key")
    if how in ("M", "mu"): w.approve(b"x"); ask = dict(ask=dict(M=formatted(b"", msg))) if how == "M" else dict(tell=dict(mu=mu_of(w.key.rho, w.key.t, formatted(b"", msg))))
    if how == "ctx": ctx = b"c" * 256; w.approve(b"x", ctx=ctx); ask, msg = dict(ctx=ctx), ctx + b"x"
    for _ in range(40):
        al, = w.attempts([w.get("non")])
        try: w.begin(al, b"x" if ask else msg, **ask); w.low(al); z = w.release(al)
        except Stop:
            if net.refused[-1][2] in ("window", "admitted challenge"): continue
            raise
        sig = z is not None and w.signature(al, z)
        if sig: return w.verifies(sig, msg)
def taken_back(net):
    w = World(net)
    for al, in tries(w):
        [w.J[j].take_back(w.kid, w.S, b"", b"x") for j in w.S]; w.low(al, wanted(w, True)); sig = w.signature(al, must(w.release(al)))
        if sig: return w.verifies(sig, b"x")
        w.approve(b"x")
def bare_window(net, par={}):
    """The window is tested on the sums as they come. The coordinator sends true replies and waits."""
    w = World(net, **par)
    for al, in tries(w, want=False, count=30):
        try:
            w.low(al, wanted(w, True))
            if w.release(al) is not None: return True
        except Stop: pass
def told_J(net):
    """J + 4 at all places moves the window. The coordinator waits for an attempt that passes, though its low part lies outside."""
    w = World(net); w.approve(b"x")
    for _ in range(60):
        al, = w.attempts([w.get("non")])
        try:
            w.begin(al, b"x", tell=dict(J=w.att[al]["J"] + 4)); w.low(al, wanted(w, True))
            if not true(w, al): return w.release(al) is not None
        except Stop: pass
        w.end(al)
def told_run(net):
    """Pads under a run that the adversary dealt: two openers show their points of one block under two challenges, and the points of the cheater turn them into values."""
    w = World(net, **SECOND); d = Dealer(net, w.p, True); su = w.dealt_setup(d, w.p.sets[0]); run = H("run of", su); w.approve(b"a"); w.approve(b"b"); al, = w.attempts([w.get("non")]); b, at, pts, cs = (0, 2), w.p.at(0, 2), {}, {}
    for j, m in ((1, b"a"), (3, b"b")):
        cs[j] = w.begin(al, m, who=(j,), ask=dict(run=run), W=np.zeros(1536, np.int64)); x = w.J[j].att[al]; k = net.F(w.J[j].runs[run]["keys"][4 - j], "layer", w.kid, w.su, run, [1, 3])
        if k not in net.close(): raise Stop
        pad = F(k, "q", (256,), "pad", w.kid, x["d"], "stage", b, 1, 3); pts[j] = (must(w.J[j].stage(al=al))[b] - (pad if j == 1 else -pad)) * pow(wt("q", (1, 3), j), -1, Q) % Q
    xi = w.J[2].mem[w.att[al]["blocks"][2]]["xi"]; v = {j: weigh("q", {j: pts[j], 2: (xi - 16 * cmul(cs[j], point(w, 2, "s2"))[at]) % Q}) for j in pts}
    return same(over((v[1] - v[3]) % Q, 16 * (cs[3] - cs[1])), w.key.s2[2:3])
def own_c(net): w = World(net); c = sample_in_ball(bytes(48)); al, = first(w, begin=dict(tell=dict(c=c))); w.low(al, wanted(w, True)); return w.release(al) is not None
def unfit(net):
    w = World(net); w.approve(b"x")
    for _ in range(2000):
        for al in w.attempts([w.get("non")]):
            x = item(w, (al[0], al[1:])); c = sample_in_ball(challenge(mu_of(w.key.rho, w.key.t, formatted(b"", b"x")), x["w1"].reshape(6, 256))); w.att[al]["c"] = c
            if (star(c, c)[1:128] ** 2).sum() > SC["GMAX"] and true(w, al): w.begin(al, b"x"); w.low(al, wanted(w, True)); return w.release(al) is not None
            w.end(al)
def top_twice(net): w = World(net); w.approve(b"a"); w.approve(b"b"); a, = w.attempts([w.get("non")]); w.begin(a, b"a"); one = dict(sums=w.stage(a, 0).copy(), c=w.att[a]["c"]); w.begin(a, b"b"); w.stage(a, 0); w.att["one"] = one; return s2_from(w, a, "one")
def two_messages(net):
    """Signers 1 and 2 are told other messages, beside cheater 3 and with no helper. All sums then read the challenge 2c - c', up to parts that the cheater knows. D and e are fitted to a right guess of T(c') - T(c)."""
    w = World(net, T=3, bad=(3,)); w.approve(b"x"); w.approve(b"y"); me = w.J[3]; own = me.keys[w.kid]["pts"]
    for _ in range(60):
        for al in w.attempts([w.get("non")]):
            B = w.att[al]; got = [must(w.J[j].top(al=al, ctx=b"", msg=m)) for j, m in zip(w.S, (b"x", b"y", b"x"))]; W = np.concatenate([xsum(np.array([m[b] for m in got])) for b in w.p.blocks]); B.update(W=W, sums=np.zeros(1536, np.int64))
            w1 = (W + (B["J"] >> (w.p.r - 4))) % 16; c, c2 = [sample_in_ball(challenge(mu_of(w.key.rho, w.key.t, formatted(b"", m)), w1.reshape(6, 256))) for m in (b"x", b"y")]; dc = (c2 - c) % Q
            T = lambda u, gam: int(w.p.number(c2, u, gam, 0)[0]) - int(w.p.number(c, u, gam, 0)[0]); less = 32 * cmul(dc, own["s2"])
            d = (T(item(w, B["nonce"])["u"], w.key.gam[:128] % P) + 2 * T(me.mem[B["nonce"]]["u"], own["Gam"])) * pow(3, -1, P) % P      # the point at 2 of T(c') - T(c), whose value is the guess
            try:
                [must(x) for x in [w.J[j].top_reply(al=al, W=W) for j in w.S]]; B["c"] = c; w.reply(al, 0, (w.stage(al, 0) - less[:768]) % Q); got = w.stage(al, 1, wanted(w, True, -d)(al))
                for v in (1, 2): x = B["got"][3]["tags"]; x[v] = ((x[v][0] + 2 * ntt(dc) @ own["sig", v]) % Q, x[v][1])
                w.reply(al, 1, (got - less[768:]) % Q, (B["D"] + 2 * d) % P)
            except Stop: w.end(al); continue
            e = w.opened(al); z = w.answered(al, [(e[0] + mp(me.mem[B["kit"][0], "pool"]["lam"], 2 * d % P)) % P, e[1]]); B["c"] = (c - dc) % Q
            return bool(dc.any()) and w.response(al, (z + 2 * cmul(dc, own["s1"])) % Q) is not None
def two_kits(net):
    """Two honest signers take other kits in Mask, and swap them in a second attempt. At these points both masks enter each sum with the weight 1/2."""
    w = World(net, S=(2, 3, 6), **(TWO | dict(bad=(2, 4), sets=((1, 2, 3, 4, 6),)))); k, got, A = [w.get("kit"), w.get("kit")], [], (0, 2, 4)
    for t in range(2):
        al, = first(w); w.reply(al, 0, w.stage(al, 0)); use = {j: k[t ^ (j == 6)] for j in w.S}; D = int(sum(must(w.J[j].stage(al=al, kit=use[j]))["D"] for j in w.S)[0])
        seen = sum(int(wt("P", w.S, j)) * int(l) * int(w.J[c].mem[use[j]]["r"][0]) for j in w.S for l, c in zip(weights("P", A, j)[1:], A[1:])); got.append((D - seen - T_of(w, al)) % P)
    return got[0] == got[1]
def on_a_line(net):
    """Signer j is told D + j (P + 1)/2. These values lie on a line through D, and at odd j they turn the arc by half of the cells."""
    w = World(net, **SECOND); al, = first(w); upto_mask(w, al, wanted(w, False)(al)); D1, D2, D3 = [(w.att[al]["D"] + j * ((P + 1) // 2)) % P for j in (1, 2, 3)]
    w.reply(al, 1, D=D1, who=(1, 2)); w.reply(al, 1, D=D3, who=(3,)); x = w.J[2].att[al]; x["T"] = (x["T"] + D1 - D2) % P; return w.release(al) is not None
def kit_twice(net, par={}):
    w = World(net, **par); kit, D = w.get("kit"), []
    for _ in range(2): al, = first(w); upto_mask(w, al, kit); D.append((w.att[al]["D"] - T_of(w, al)) % P); w.end(al)
    return D[0] == D[1]
def other_pool(net):      # a kit of another pool, beside the cheater as the helper
    w = World(net, S=(1, 3), **MAIN); al, = first(w); n, x = w.att[al]["nonce"], w.J[2]; kit = must(next((k for k in w.batch("kit", 16) if passes(w, al, k)), None))
    w.dep[w.info[n[0]]["pool"], n[0], "non", n[1]] = x.part(x.mem[kit[0], "pool"], n[0], "non", x.mem[n], (1, 2, 3), w.S, True); w.low(al, kit); return w.release(al) is not None
def low_on_a_line(net):
    """Signer j is told the sums plus j times a shift that moves them into the window. These values lie on a line through the true sums."""
    w = World(net, **SECOND); al, = first(w, want=False)
    for st in (0, 1):
        got = w.stage(al, st, wanted(w, True)(al) if st else None).copy(); d = centre((inward(w)(al, st, got) - got) % Q); [w.reply(al, st, (got + j * d) % Q, who=(j,)) for j in w.S]
    return w.release(al) is not None
def two_tops(net):
    """Openers 1 and 3 are told other tops, so one block opens once, under two challenges."""
    w = World(net, **SECOND); w.approve(b"x"); al, = w.attempts([w.get("non")]); B = w.att[al]; W = w.top(al, b"x"); told = {j: W ^ (np.arange(1536) == 0) * (j == 3) for j in w.S}; [must(w.J[j].top_reply(al=al, W=told[j])) for j in w.S]
    c = {j: sample_in_ball(challenge(mu_of(w.key.rho, w.key.t, formatted(b"", b"x")), ((x + (B["J"] >> (w.p.r - 4))) % 16).reshape(6, 256))) for j, x in told.items()}; xi = item(w, B["blocks"][2])["pts"]
    return same(sum(must(w.J[j].stage(al=al))[0, 2] for j in (1, 3)) % Q, sum(wt("q", (1, 3), j) * (xi[j] - 16 * cmul(c[j], point(w, j, "s2"))[w.p.at(0, 2)]) for j in (1, 3)) % Q)
def tag_again(net):
    """A false low part, and a new guess at the sum of tags after each refusal."""
    w = World(net); al, = first(w, want=False); mv = inward(w); w.reply(al, 0, mv(al, 0, w.stage(al, 0))); got = w.stage(al, 1, w.get("kit")); tags = w.att[al]["got"][2]["tags"]
    for _ in range(3):
        tags[1] = ((tags[1][0] + net.rng.integers(0, Q, 11)) % Q, tags[1][1])
        try: w.reply(al, 1, mv(al, 1, got), who=(1,)); return True
        except Stop: pass
def false_D(net, kind):
    """The verdict on a false D, read from the last values."""
    w, got = World(net, **({} if kind == 1 else SECOND)), []
    for want in (True, False, True, False):
        al, = first(w); sh = P // 64 * 21; w.low(al, wanted(w, want, sh), shift=sh); B = w.att[al]
        if kind == 1: w.answered(al, w.opened(al)); got.append(same(B["k2"][1], w.J[2].kept["keys"][1]) == want)
        else: w.second(al); got.append(same(B["last"][1], w.J[2].kept["keys"][3]) == want)
    return all(got)
def known_seeds(net): w = World(net, **SECOND); d = Dealer(net, w.p, True); su = w.dealt_setup(d, w.p.sets[0]); al, = first(w); w.low(al, wanted(w, False)); vw, x = w.J[1].att[al]["d"], w.J[1]; seeds = x.setups[su]["seeds"]; must(all(k in net.close() for k in seeds.values())); return w.release(al, setup=su, keys={1: [x.phi(x.setups[su], X, ("release", w.kid, vw, su, "key", t, 1), 1, True) for t, X in enumerate(WIRES)]}) is not None
def replaced(net):
    """A deal under the name of an own set-up that an attempt uses. Release then reads seeds that the adversary knows."""
    w = World(net, **SECOND); al, = first(w); w.low(al, wanted(w, False)); w.dealt_setup(Dealer(net, w.p, True), w.p.sets[0], name=w.su); vw, x = w.J[1].att[al]["d"], w.J[1]; su = x.setups[w.su]
    must(all(k in net.close() for k in su["seeds"].values())); return w.release(al, keys={1: [x.phi(su, X, ("release", w.kid, vw, w.su, "key", t, 1), 1, True) for t, X in enumerate(WIRES)]}) is not None
def ground(net):
    """A second Top, on a message that is picked once w1 has shown, so that the challenge begins with a zero byte."""
    w = World(net); w.approve(b"x")
    for _ in range(40):
        al, = w.attempts([w.get("non")]); w1 = (w.top(al, b"x") + (w.att[al]["J"] >> (w.p.r - 4))) % 16
        m = next(m for m in (b"%d" % i for i in range(10 ** 5)) if challenge(mu_of(w.key.rho, w.key.t, formatted(b"", m)), w1.reshape(6, 256))[0] == 0); w.approve(m)
        try: w.begin(al, m); w.low(al, wanted(w, True)); return w.release(al) is not None and w.att[al]["ct"][0] == 0
        except Stop: must(net.refused[-1][2] in ("window", "admitted challenge")); w.end(al)
def top_again(net, how):
    """Both stages and Mask run under a false top. A second reply then tells the true one, under whose challenge the low part lies outside the window or the kit refuses. The wait for this event reads the ideal part."""
    w = World(net, **SECOND); w.approve(b"x"); mu = mu_of(w.key.rho, w.key.t, formatted(b"", b"x"))
    def under(al, w1): c = w.att[al]["c"] = sample_in_ball(challenge(mu, w1.reshape(6, 256))); return (star(c, c)[1:128] ** 2).sum() <= SC["GMAX"], true(w, al)
    for _ in range(80):
        for al in w.attempts([w.get("non")]):
            B = w.att[al]; w1 = item(w, (al[0], al[1:]))["w1"]; W = (w1 - (B["J"] >> (w.p.r - 4))) % 16; fit, inside = under(al, w1); c = B["c"]      # W is the sum of Top
            lie = next((e for e in np.eye(1536, dtype=np.int64)[:40] if under(al, (w1 + e) % 16) == (True, True)), None) if fit and inside == (how == "refused") else None
            if lie is not None:
                B["c"] = c; T = T_of(w, al); w.begin(al, b"x", W=(W + lie) % 16); d = T - T_of(w, al); kit = next((k for k in w.batch("kit", 64) if passes(w, al, k) and (how == "outside" or not passes(w, al, k, d))), None)
                if kit: w.low(al, kit); B["c"] = c; [must(x) for x in [w.J[j].top_reply(al=al, W=W) for j in w.S]]; return w.release(al) is not None
            w.end(al)
def old_keys(net, again=False):      # keys of an earlier release, also from another set-up
    w = World(net, **SECOND); a, = first(w); w.low(a, wanted(w, True)); must(w.release(a)); w.su = w.setup(w.p.sets[0], use=w.kid) if again else w.su
    b, = first(w); w.low(b, wanted(w, False)); return w.release(b, keys={1: w.att[a]["keys"][1]}) is not None
def one_wire(net): w = World(net, **SECOND); al, = first(w); w.low(al, wanted(w, False)); B = w.att[al]; vw = w.J[1].att[al]["d"]; z = w.second(al); k = B["keys"][1]; return w.response(al, (z + lock("lock", vw, 1, *k) - lock("lock", vw, 1, *k[:3], k[0])) % Q) is not None
def other_batch(net):
    w = World(net); n, m = w.batch("non", 1)[0], w.batch("non", 1)[0]; al, = first(w, nonce=n); kit = w.get("kit"); upto_mask(w, al, kit); return fitted(w, al, {3: ((1, 2, 3), m)}, batch=m[0])
def answer_twice(net):
    """Two answers give factor and screen, and a false D then gives lambda."""
    w = World(net); al, = first(w); w.low(al, shift=1); e = w.opened(al); B = w.att[al]; w.answered(al, e); one = (B["kP"][1] - w.J[2].kept["keys"][0]) % P; e2 = [(e[0] + np.array([1, 0, 0, 0])) % P, e[1]]
    w.answered(al, e2); f = (B["kP"][1] - w.J[2].kept["keys"][0] - one) % P; return same((-m4(one, inv4(f))) % P, item(w, (B["kit"][0], "pool"))["lam"])
def early(net): w = World(net); al, = first(w); w.low(al, wanted(w, False)); return w.response(al, w.answered(al, [np.zeros(4, np.int64), np.zeros(52, np.int64)])) is not None
def gone(net, early, par={}):      # signer 1 drops the pool, before or after Mask
    w = World(net, **par); al, = first(w); kit = wanted(w, True)(al); drop = lambda: w.J[1].end(names=[(kit[0], "pool")])
    early and drop(); w.low(al, kit); drop(); return w.release(al) is not None
def wide(net): w = World(net); al, = first(w); upto_mask(w, al, wanted(w, True)(al)); w.reply(al, 1, D=w.att[al]["D"] + P); return w.release(al) is not None
def spoilt(net): w = World(net); net.bend = 4 * G; w.approve(b"x"); sig = w.sign(b"x", tries=30); return bool(sig) and not w.verifies(sig, b"x")
def two_setups(net):
    """Deposits of two pools, on two set-ups over one run. If pads repeat, the difference gives the point of Gamma at the helper."""
    w = World(net); ks = [w.batch("kit", 1, su=su)[0][0] for su in (w.su, w.setup(w.p.sets[0], use=w.kid))]; rows = [must(w.J[3].deposit(pool=k, batch=None)) for k in ks]
    lg, l = [(bare(w, 3, rows[0], ks[0], None, "pool", None, x) - bare(w, 3, rows[1], ks[1], None, "pool", None, x)) % P for x in ("Gam", "one")]
    return same(weigh("P", {3: mp(lg[:, 0], pow(int(l[0]), -1, P)), 2: point(w, 2, "Gam")}), w.key.gam[:128] % P)
def two_e(net, want=False):
    """Two honest signers are told other values of e, whose hidden parts cancel in the sum. The adversary takes off the parts that it knows."""
    w = World(net, S=(1, 2, 3), **TWO); al, = first(w); w.low(al, wanted(w, want)); e = w.opened(al); kit, L = w.att[al]["kit"], {j: [int(wt("P", w.S, j)) * int(x) % P for x in weights("P", (0, 2, 5), j)] for j in (1, 3)}
    d = {1: L[3][0], 2: 0, 3: P - L[1][0]}; less = sum(mp(w.J[c].mem[kit]["fP"], L[j][t] * d[j] % P) for j in L for t, c in ((1, 2), (2, 5))) % P
    return w.response(al, w.answered(al, {j: [(e[0] + np.array([d[j], 0, 0, 0])) % P, e[1]] for j in w.S}, less=less)) is not None

C = [("form setup name, setup once", "A14: a deal replaces a set-up in use: refused", [play(replaced)]),
     ("order", "Table C: a second reply to Top: outside; refused", [play(top_again, "outside"), play(top_again, "refused")]),
     ("short context", "C1: a context of 256 bytes: a forgery", [play(forged, "ctx")]),
     ("take back closes", "C1: a signature after the approval is taken back", [play(taken_back)]),
     ("J from the record", "C2: J from the request: outside", [play(told_J)]),
     ("run from the record", "C2: layer keys of a run from the request: bare points of one block under two challenges: one polynomial of s2", [play(told_run)]),
     ("setup from the record", "C2, C12: seeds of a set-up from the request: refused", [play(known_seeds)]),
     ("approved", "C3: no approval: a forgery", [play(forged, "none"), play(forged, "none", SECOND)]),
     ("approval for this S", "C3: an approval for another S: a signature by a set that it does not name", [play(forged, "S")]),
     ("approval for this kid", "C3: an approval for another key: a forgery", [play(forged, "kid")]),
     ("ready", "C3: a second Top: a release under a challenge that was ground", [play(ground)]),
     ("ready, block bound", "C3, C6: Top twice: s2", [play(top_twice)]),
     ("message in d", "C4: M' outside the digest: a release under 2c - c' with no test, on a right guess", [play(two_messages)]),
     ("form M", "C4: M' from the request: a forgery", [play(forged, "M")]),
     ("form mu", "C4: mu from the request: a forgery", [play(forged, "mu")]),
     ("form c", "C5: c from the request: a release under a chosen challenge", [play(own_c)]),
     ("admitted challenge", "C5: a release under a challenge that is not admitted", [play(unfit)]),
     ("mark the block", "C6: no mark on a block: s2", [play(lambda n: again(w := World(n), close(w)))]),
     ("window", "C7: outside", [play(lambda n: outside(World(n), False)), play(lambda n: outside(World(n, **SECOND), False))]),
     ("form psi", "C7: the window on the sums, with no term in J: outside", [play(bare_window), play(bare_window, SECOND)]),
     ("kit free", "C8: a spent kit: a difference of two T", [play(kit_twice), play(kit_twice, SECOND)]),
     ("mark the kit", "C8: no mark on a kit: the same", [play(kit_twice)]),
     ("kit S", "C8: a kit under two sets: the same", [play(two_sets, "kit", (1, 3))]),
     ("kit in d", "C8: the kit outside the digest, two kits swapped, at picked numbers: the same", [play(two_kits)]),
     ("kit kid", "C8: a release under the coin of another scale", [play(two_keys, "kit")]),
     ("tags", "C10: outside", [play(lambda n: outside(World(n)))]),
     ("sums in d", "C2: the low part outside the digest, told on a line: outside", [play(low_on_a_line)]),
     ("D in d", "C10: D outside the digest, told on a line: refused", [play(on_a_line)]),
     ("mark the nonce", "C11: two releases on one nonce", [play(lambda n: twice(World(n))), play(lambda n: twice(World(n, **SECOND)))]),
     ("close the set, nonce bound", "C11: two attempts of one set: two releases", [play(many, {}, 2), play(many, SECOND, 2)]),
     ("form keepers", "C12: keepers from the request: refused", [play(lambda n: refused(World(n, **SECOND), keepers=(2,)))]),
     ("view in Release", "C12: keys of an earlier release: refused", [play(old_keys)]),
     ("wire in Release", "C12: the first key is the fourth: refused", [play(one_wire)]),
     ("weights from the view", "C12: weights from the request: outside", [play(lambda n: outside(World(n, **SECOND), ask=dict(weights=(np.zeros((24, 52), np.int64), np.zeros((140, 11), np.int64)))))]),
     ("wrap of Release", "C12: the verdict on a false D", [play(false_D, 2)]),
     ("batch from the record", "C13: the batch from the request: the key of Answer opens on a false D, on a right guess", [play(other_batch)]),
     ("wrap of Answer", "C14: the verdict on a false D", [play(false_D, 1)]),
     ("Answer closes", "C14: two answers: lambda", [play(answer_twice)]),
     ("Verify", "C17: a cheater moves its entry at one place: a false signature goes out", [play(spoilt)])]
C_ALONG = [("W in d", "C2: the top outside the digest: one sum of a block under two challenges", [play(two_tops)]), ("pool of the nonce", "C9: a release on a kit of another pool, beside a corrupt helper", [play(other_pool)]),
           ("forms", "C10: a release on D + P", [play(wide)]), ("pool held", "C13: a release on a pool that was dropped", [play(gone, False)]), ("items drop with the pool", "B19: a release on a kit of a dropped pool, in the second kind", [play(gone, True, SECOND)])]
C_IDLE = [("setup once", "A14: a name taken once, alone", [play(replaced), play(copied_name, False)], "form setup name, origin"),
          ("block bound", "C6: a bound block, alone", [play(left_open), play(in_two)], "close at the join, block once, an item once, still locked"),
          ("kit as signer", "C8: a kit held as a signer", [play(two_sets, "kit")], "kit S"), ("kit setup", "C8: set-up of a kit", [play(known_item, "kit")], "kit kid"),
          ("a false tag closes", "C10: the close at a false tag", [play(tag_again)], ["the tags, at each new guess", "tags"]),
          ("close the set", "C11: the close of the set, alone", [play(many, {}, 2)], "nonce bound"), ("nonce bound", "C11: a bound nonce, alone", [play(many, {}, 2), play(nonce_left)], "close the set, close at the join"),
          ("setup in Release, view in Release", "V2: the set-up in labels of Release, on two set-ups, even with no view in them", [play(old_keys, True)], ["other seeds"]),
          ("run in the layer label", "V2: set-up and run in the label of a layer key", [play(two_setups)], "pool in the label"),
          ("Answer after Open", "C14: Answer after Open", [play(early)], ["a screen"]), ("e in the view", "C14: e in the view", [play(two_e)], ["a blind"])]
C_IDLE += [x + (None,) for x in C_ALONG]
def copies(net):
    """A true run beside the cheater, whose requests carry false copies."""
    w = World(net, **SECOND); su, M = w.dealt_setup(Dealer(net, w.p, True), w.p.sets[0]), formatted(b"", b"x"); w.su = w.setup(w.p.sets[0], use=w.kid, terms=(0, w.p.slots)); w.approve(b"x")
    for _ in range(40):
        al, = w.attempts([w.get("non")]); w.begin(al, b"x", ask=dict(M=b"y"), tell=dict(mu=bytes(64), c=sample_in_ball(bytes(48)))); B = w.att[al]; B["c"] = sample_in_ball(challenge(mu_of(w.key.rho, w.key.t, M), B["w1"].reshape(6, 256)))
        if true(w, al): w.low(al, wanted(w, True)); return w.release(al, setup=su) is not None
        w.end(al)
JUDGE = play(two_e, True)      # the same play on a kit that passes
