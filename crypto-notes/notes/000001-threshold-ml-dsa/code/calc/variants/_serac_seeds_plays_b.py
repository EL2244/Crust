"""Plays on Table B and on the memory rows of Table A for serac_variants_inputs.py."""
from _serac_seeds_plays_a import *

FOUR = dict(SECOND, N=4, M=4, sets=((1, 2, 3, 4),))
close = lambda w: lambda a, b: w.end(a)
def replay(net, how):
    """A recorded request for an attempt runs again. Its new block comes back under a new name, since fresh entries give another J and so another last digest."""
    w = World(net); w.approve(b"a"); w.approve(b"b"); req = w.ask("att", plan=[[w.get("non"), None, None]]); out = []
    for m in (b"a", b"b"):
        if m == b"b" and how == "tested": [w.J[j].salt(kid=w.kid, setup=w.su) for j in req["prep"]]
        a, = w.finish(req, w.joined(req)); w.begin(a, m); w.stage(a, 0); out.append(a)
    return out[0] != out[1] and s2_from(w, *out)
def restart(net): w = World(net); return again(w, lambda a, b: ([x.restart() for x in w.J.values()], w.stock.clear(), w.approve(b"b")))
def old_approval(net): w = World(net); w.approve(b"x"); [x.restart() for x in w.J.values()]; sig = w.sign(b"x"); return bool(sig) and w.verifies(sig, b"x")
def dropped_pool(net): w = World(net, **MAIN); k = w.get("kit")[0]; w.end((k, "pool")); w.batch("non", 1, pool=k); return 3 in w.raw
def named_batch(net):
    w = World(net); w.approve(b"a"); w.approve(b"b"); bl = w.batch("blk", 2, places=w.p.blocks); ns = w.batch("non", 2); rs = [w.ask("att", plan=[[ns[0], bl[0], None]])]; rid = [w.joined(rs[0])]; w.end(rid[0])
    rs.append(w.ask("att", plan=[[ns[1], bl[0], None]])); rid.append(w.joined(rs[1])); out = []
    for r, i, m in zip(rs, rid, (b"a", b"b")): al, = w.finish(r, i); w.begin(al, m); w.stage(al, 0); out.append(al)
    return s2_from(w, *out)
def rebuilt(net):
    w = World(net); k, n = w.get("kit")[0], w.get("non")[0]; one = must(w.J[3].deposit(pool=k, batch=n)); w.J[3].restart(); sh = np.arange(1, 257); two = must(w.J[3].deposit(pool=k, batch=n, shift=sh))
    d = (two[0][2]["u"] - one[0][2]["u"]) % P; return same(d[0], mp(wt("P", (1, 2, 3), 3), item(w, (k, "pool"))["pts"]["lam"][3])) and bool(d.any())
def cheaters(net): w = World(net); g = w.batch("kit", 1, S=(2,))[0][0]; return gamma(w, 1, must(w.J[1].deposit(pool=g, batch=None)), g)
def two_panels(net, V3):
    """Pool and nonce have other preparers, so a common helper takes other weights: those of the batch without (V3), and those that the request names under (V3)."""
    w = World(net, S=(1, 2, 3), **(TWO | MAIN | dict(V="3" * V3, bad=(2, 5) if V3 else (5, 6)))); other = (1, 2, 3, 4, 6); kit = w.get("kit")
    if not V3: w.J[6].mem[kit[0], "pool"] = w.J[5].mem[kit[0], "pool"]
    n = w.batch("non", 1, prep=other, **({} if V3 else {"pool": kit[0]}))[0]
    rows = must(w.J[4].deposit(pool=kit[0], batch=n[0], panel=other)) if V3 else w.raw[4]; five, pool = w.J[5], w.J[5].mem[kit[0], "pool"]
    mine = five.part(pool, n[0], "non", dict(u=item(w, n)["pts"][5], index=1), (1, 2, 3, 4, 5), w.S, True); w.dep.pop((kit[0], n[0], "non", 1), 0); w.add(kit[0], n[0], {4: rows, 5: [("non", 1, mine)]})
    al, = first(w, nonce=n, prep=other); upto_mask(w, al, kit); return fitted(w, al, {4: (other, n)})
def two_sets(net, kind, made=(1, 2)):
    """An item that was made for the set made serves (1, 2) and then (2, 3). Made for (1, 2), holder 3 has it as a helper. Made for (1, 3), both honest holders have it as signers."""
    w = World(net); x, out = w.batch(kind, 1, S=made, **({"places": w.p.blocks[:1]} if kind == "blk" else {}))[0], []
    for m, S in ((b"a", (1, 2)), (b"b", (2, 3))):
        if kind == "blk": w.approve(m, S); al, = w.attempts([w.get("non", S=S)], [[x, None]], S=S); w.begin(al, m); w.stage(al, 0); out.append(al)
        if kind == "kit": al, = first(w, msg=m, S=S); upto_mask(w, al, x); out.append((w.att[al]["D"] - T_of(w, al)) % P)
        if kind == "non": al, = first(w, msg=m, S=S, nonce=x); w.low(al, lambda a: w.get("kit", fit=lambda k: passes(w, a, k), S=S)); out.append(w.release(al) is not None)
    return s2_from(w, *out) if kind == "blk" else out[0] == out[1] if kind == "kit" else all(out)
def repeated(net, par):
    """The list of preparers has M places in order and names the cheater twice, so it is both dealers."""
    w = World(net, S=(2, 3), **(dict(M=4, sets=((1, 2, 3, 4),)) | par)); w.approve(b"x"); run = lambda kind, **k: (lambda r: w.finish(r, w.joined(r), who=(2, 3, 4)))(w.ask(kind, prep=(2, 2, 3, 4), **k))
    n = run("non", **({"pool": run("kit")[0][0]} if par else {}))[0]; al, = run("att", plan=[[n, None, None]]); return s2_under(w, al, must(w.pub["shown"] or None)[0])
def known_item(net, kind):
    """An item of another key, whose set-ups the adversary dealt."""
    w = World(net, **(SECOND if kind == "non" else {})); one = (w.kid, w.key, w.su); d = Dealer(net, w.p, True); w.keygen(w.dealt_setup(d, w.p.A, use=w.p.hash)); su = w.dealt_setup(d, w.p.sets[0], use=w.kid)
    x, = w.batch(kind, 1, su=su, **({"places": w.p.blocks[:1]} if kind == "blk" else {})); val = must(w.pub.get("all"))[0]; w.kid, w.key, w.su = one; w.approve(b"x")
    if kind == "blk": al, = w.attempts([w.get("non")], [[x, None]]); return s2_under(w, al, val["xi"])
    al, = first(w, **({"nonce": x} if kind == "non" else {}))
    if kind == "kit": upto_mask(w, al, x); return (w.att[al]["D"] - val["r"]) % P == T_of(w, al)
    w.low(al, wanted(w, True)); return w.release(al) is not None
def in_two(net):
    w = World(net); w.approve(b"a"); w.approve(b"b"); bl = w.batch("blk", 2, places=w.p.blocks); a, b = w.attempts([w.get("non"), w.get("non")], [bl, [bl[0], None]])
    for al, m in ((b, b"b"), (a, b"a")): w.begin(al, m); w.stage(al, 0)
    return s2_from(w, a, b)
def left_open(net):
    w = World(net); w.approve(b"a"); w.approve(b"b"); a, = w.attempts([w.get("non")]); b, = w.attempts([w.get("non")], [[w.att[a]["blocks"][0], None]])
    for al, m in ((b, b"b"), (a, b"a")): w.begin(al, m); w.stage(al, 0)
    return s2_from(w, a, b)
def nonce_left(net, par={}):
    w = World(net, **par); a, = first(w); w.low(a, wanted(w, True)); b, = first(w, nonce=w.att[a]["nonce"]); w.low(b, wanted(w, True)); return w.release(b) is not None and w.release(a) is not None
def side_by_side(net, both=False):      # the second batch passes after the first opening, or both pass first
    w = World(net); w.approve(b"a"); w.approve(b"b"); bl = w.batch("blk", 2, places=w.p.blocks); rs = [w.ask("att", plan=[[w.get("non"), bl[0], None]])]; rid = [w.joined(rs[0])]; n = w.get("non")
    rs.append(w.ask("att", plan=[[n, bl[0], None]])); rid.append(w.joined(rs[1])); out, als = [], (w.finish(r, i)[0] for r, i in zip(rs, rid))
    for al, m in zip(list(als)[::-1] if both else als, (b"a", b"b")): w.begin(al, m); w.stage(al, 0); out.append(al)
    return s2_from(w, *out)
def two_keys(net, kind, par=SECOND):
    """An item of another key, at another scale for a kit."""
    w = World(net, **par); one = (w.p, w.kid, w.key, w.su); w.p = w.profile(k=320) if kind == "kit" else w.p; f = w.setup(w.p.A); w.keygen(f); w.admit(one[3], "own", w.kid, w.p.sets[0])
    x = w.batch(kind, 12 if kind == "kit" else 2); w.p, w.kid, w.key, w.su = one
    al, = first(w, **({"nonce": x[0]} if kind == "non" else {})); w.low(al, (lambda a: must(next((k for k in x if passes(w, a, k)), None))) if kind == "kit" else wanted(w, True)); return w.release(al) is not None
def other_cut(net):
    """A block of another key, whose profile keeps as many digits of a coarser position (b = 7), so its lift has a wider range than the window allows for."""
    w = World(net, **SECOND); one = (w.p, w.kid, w.key, w.su); w.p = w.profile(b=7); w.keygen(w.setup(w.p.A)); w.admit(one[3], "own", w.kid, w.p.sets[0]); x, = w.batch("blk", 1, places=w.p.blocks[:1]); w.p, w.kid, w.key, w.su = one
    for al, in tries(w, blocks=[[x] + [None] * 5], count=80):
        if false_lift(w, al): w.low(al, wanted(w, True)); return w.release(al) is not None
def outside_S(net):
    """A run with a stranger at number 4 serves a set-up on 1, 2 and 3. A pool for S = (2, 4) then has a helper whose pads are known."""
    w = World(net); B = strangers(w); su = w.setup((1, 2, 3), use=w.kid, run=B.run, word=(B.run, "own")); g = w.batch("kit", 1, S=(2, 4), su=su)[0][0]; rows = must(w.J[1].deposit(pool=g, batch=None))[0][2]
    keys = {l: net.F(B.J[l].runs[B.run]["keys"][1], "layer", w.kid, su, B.run, [1, l]) for l in (2, 4)}; lg, l1 = [(rows[x] - sum(F(k, "P", rows[x].shape, *hand(net, g, None, 1, l, "pool", None, x)) for l, k in keys.items())) % P for x in ("Gam", "one")]
    return same(weigh("P", {1: mp(lg[:, 0], pow(int(l1[0]), -1, P)), 2: point(w, 2, "Gam")}), w.key.gam[:128] % P)
def moved(net):
    """One block at two positions of a stage, which other signers open."""
    w = World(net, **SECOND); w.approve(b"x"); x, = w.batch("blk", 1, places=[(0, 0)]); al, = must(w.attempts([w.get("non")], [[x, x] + [None] * 4]) or None); c = w.begin(al, b"x"); v = w.stage(al, 0)
    return same(over((v[256:512] - v[:256]) % Q, 16 * c)[0], w.key.s2[0] - w.key.s2[1])
def other_preparers(net, kind):      # the cheater takes the place of a preparer of the item
    w = World(net, **dict(FOUR, N=5, bad=(4,), V="4", m0=1, sets=None)); x, = w.batch(kind, 1, prep=(1, 2, 3, 5), **({"places": w.p.blocks[:1]} if kind == "blk" else {})); w.J[4].mem[x] = w.J[5].mem[x]
    al, = first(w, **({"nonce": x} if kind == "non" else {"blocks": [[x] + [None] * 5]})); w.low(al, wanted(w, True)); return w.release(al) is not None
def above_m0(net, par, n):
    w = World(net, **par)
    for als in tries(w, want=None, n=n):
        for al in als:
            if true(w, al): w.low(al, wanted(w, True)); return w.release(al) is not None
def asked(net, par, kind, count=1, **more): return bool(World(net, **par).batch(kind, count, **more))      # the batch passes
def unhashed(net):
    """Holder 4 is told S = (1, 2, 4) and a nonce of this set, and the others S = (1, 2, 3). One new block then opens toward 3 and toward 4, each beside the cheater.
    Entries and J have no check. On an engine both requests give one program only if roles read S for the dithers alone, put these at the first two signers, and the place of the cells moves no other pad."""
    w = World(net, **FOUR); other = (1, 2, 4); w.approve(b"a"); w.approve(b"b", other); plan = lambda **k: [[w.get("non", **k)] + [None] * 6]; told = {4: dict(S=other, plan=plan(S=other))}
    req = w.ask("att", plan=plan()); al, = w.finish(req, w.joined(req, told)); out, c2 = [], w.J[2]
    for j, m, S in ((3, b"a", w.S), (4, b"b", other)):
        keep = dict(c2.att[al]); c2.att[al]["S"] = S; c = w.begin(al, m, who=(j, 2), W=np.zeros(1536, np.int64)); out.append((c, must(w.J[j].stage(al=al))[0, 1] + c2.stage(al=al)[0, 1])); c2.att[al] = keep
    return same(over((out[0][1] - out[1][1]) % Q, 16 * (out[1][0] - out[0][0])), w.key.s2[1:2])
def same_index(net): w = World(net, **MAIN); g = w.batch("non", 2, index=[1, 1])[0][0]; rows, us = w.raw[3], [y["u"] for y in w.J[3].mem[g, "batch"]["items"]]; return ratio((rows[0][2]["u"] - rows[1][2]["u"]) % P, (us[0] - us[1]) % P)
def old_noise(net):
    """Two responses on one noise differ by a multiple of the step, known parts of the cheater and (c - c') s1, up to a rounding error under 1. Least squares then give s1."""
    w = World(net, **MAIN); w.approve(b"x"); me, turn = w.J[2], np.exp(1j * np.pi * np.arange(256) / 256)
    for _ in range(200):
        als = w.attempts([w.get("non"), w.get("non")]); cs = [w.begin(al, b"x") for al in als]
        if len(als) == 2 and all(true(w, al) for al in als):
            z = [must(w.low(al, wanted(w, True)) or w.release(al)) - me.att[al]["y"] + Q * me.mem[w.att[al]["nonce"]]["a"] / 2 ** 17 for al in als]; d = (z[0] - z[1] + Q / 2) % Q - Q / 2
            v, c = np.fft.fft((d - w.p.step * np.rint(d / w.p.step)).reshape(5, 256) * turn), np.fft.fft(centre((cs[0] - cs[1]) % Q) * turn)
            return same(np.rint((np.fft.ifft(v * c.conj() / (abs(c) ** 2 + .025)) / turn).real), w.key.s1)
        w.end(*als)
def false_lift(w, al): x = item(w, (al[0], al[1:])); return bool(((x["x"] + Q * ((x["U"] - x["x"]) * pow(Q, -1, 16) % 16)) // Q != x["w1"]).any())
def off_grid(net): w = World(net); al, = first(w, end=dict(off=1)); w.low(al, wanted(w, True)); return w.release(al) is not None and false_lift(w, al)
def renumbered(net): w = World(net); k, n = w.get("kit")[0], w.get("non")[0]; one = must(w.J[3].deposit(pool=k, batch=n)); w.J[3].end(names=[(n, 1)]); two = must(w.J[3].deposit(pool=k, batch=n)); u = lambda i: item(w, (n, i))["pts"][3]; return ratio((one[0][2]["u"] - two[0][2]["u"]) % P, (u(1) - u(2)) % P)
def lied(net):
    w = World(net); ks = w.batch("kit", 40, end=dict(lie="cells")); al, = first(w); T = T_of(w, al)
    def pick(a):
        for k in ks:
            on_ = w.p.cells((T + item(w, k)["r"]) % P)
            if not on_[item(w, k)["cell"]] and on_[0] != on_[33]: return k
        raise Stop
    w.low(al, pick); return w.release(al) is not None
def void(net):
    w = World(net); w.approve(b"x")
    for _ in range(40):
        n = w.get("non"); w.attempts([n], end=dict(void=(0,))); al = (w.pub["g"], "att", 1); w.att[al] = dict(nonce=n, S=w.S, J=w.pub["J"][0], kid=w.kid, p=w.p, key=w.key, blocks=w.J[2].att[al]["blocks"]); w.begin(al, b"x")
        if true(w, al): w.low(al, wanted(w, True)); return w.release(al) is not None
        w.end(al)
def failed(net):
    w = World(net); n, bl = w.get("non"), w.batch("blk", 2, places=w.p.blocks); req = w.ask("att", plan=[[n, *bl]]); rid = w.joined(req); net.eng.run(rid, fail=True); [w.J[j].verdict(rid=rid) for j in req["prep"]]
    net.refused.clear(); al, = first(w, nonce=n, blocks=[bl]); w.low(al, wanted(w, True)); return w.release(al) is not None
def short_nonce(net):      # the cheater takes the place of a signer whose share it lacks
    w = World(net, bad=(4,), **FOUR); S = (1, 2, 4); al, = first(w, nonce=w.get("non"), S=S); w.low(al, lambda a: w.get("kit", fit=lambda k: passes(w, a, k), S=S)); return w.release(al) is not None
def by_signer(net): w = World(net); g = w.get("kit")[0]; return gamma(w, 1, must(w.J[1].deposit(pool=g, batch=None)), g)
def labels(net, how):
    w = World(net); k, n, h = w.get("kit")[0], w.get("non")[0], 3; u = lambda g, i=1: item(w, (g, i))["pts"][h]; dep = lambda a, b, **x: must(w.J[h].deposit(pool=a, batch=b, **x)); one = dep(k, n)
    if how == "pool": k2 = w.batch("kit", 1)[0][0]; return ratio((bare(w, h, one, k, n, "non", 1, "u") - bare(w, h, dep(k2, n), k2, n, "non", 1, "u")) % P, u(n))
    if how == "batch": n2 = w.batch("non", 1)[0][0]; return ratio((bare(w, h, one, k, n, "non", 1, "u") - bare(w, h, dep(k, n2), k, n2, "non", 1, "u")) % P, (u(n) - u(n2)) % P)
    if how == "index": return ratio((bare(w, h, one, k, n, "non", 1, "u") - bare(w, h, one, k, n, "non", 2, "u")) % P, (u(n) - u(n, 2)) % P)
    if how == "panel": return ratio((one[0][2]["u"] - dep(k, n, panel=(1, 3, 4))[0][2]["u"]) % P, u(n))
    rows = dep(k, None); d = (bare(w, h, rows, k, None, "pool", None, "Gam")[0] - bare(w, h, rows, k, None, "pool", None, "one")) % P
    g0 = at_honest(w, h, {2: point(w, 2, "Gam")[:1]}, w.key.gam[:1] % P)      # if the pads were equal, d would be a weight times lambda (Gamma_0 - 1) at h, and the value of Gamma_0 is the guess
    return same(weigh("P", {h: mp(d, pow(int(mp(wt("P", (1, 2, 3), h), (g0 - 1) % P)[0]), -1, P)), 2: w.J[2].mem[k, "pool"]["lam"]}), item(w, (k, "pool"))["lam"])
def pool_S(net):
    """A batch of nonces names a pool of another S. The helper comes from the batch, and its pads go to the signers of the pool."""
    w = World(net, **MAIN); k = w.get("kit")[0]; n = w.batch("non", 1, pool=k, S=(2, 3))[0][0]; return ratio(bare(w, 1, must(w.raw.get(1)), k, n, "non", 1, "u"), item(w, (n, 1))["pts"][1])
def known_pool(net, V):
    """A pool of another key, whose set-ups and pair keys the adversary dealt. A deposit on it has known pads."""
    w = World(net, V=V); one = (w.kid, w.key, w.su); d = Dealer(net, w.p, True); w.keygen(w.dealt_setup(d, w.p.A, use=w.p.hash)); su = w.dealt_setup(d, w.p.sets[0], use=w.kid); k = w.batch("kit", 1, su=su)[0][0]; keys = {l: w.J[l].layer(w.kid, su, 3) for l in w.S}
    w.kid, w.key, w.su = one; n = w.batch("non", 1, **({} if "3" in V else {"pool": k}))[0][0]; v = (must(w.J[3].deposit(pool=k, batch=n)) if "3" in V else w.raw[3])[0][2]["u"]; must(all(x in net.close() for x in keys.values()))
    return ratio((v - sum(F(x, "P", v.shape, *hand(net, k, n, 3, l, "non", 1, "u")) for l, x in keys.items())) % P, item(w, (n, 1))["pts"][3])
def dropped(net, how):
    w = World(net); a, = first(w); n = w.att[a]["nonce"]; w.low(a, wanted(w, True))
    if how == "drop": w.J[1].end(names=[n]); return w.release(a) is not None      # a release on a nonce that signer 1 has dropped
    rs = [w.ask("att", plan=[[n, None, None]] * 3)]; rid = [w.joined(rs[0])]; w.end(a); rs.append(w.ask("att", plan=[[n, None, None]] * 3)); rid.append(w.joined(rs[1])); out = []
    for als in [w.finish(r, i) for r, i in zip(rs, rid)]:      # one release in each batch
        b = must(next((al for al in als if w.begin(al, b"x") is not None and true(w, al)), None)); w.low(b, wanted(w, True)); out.append(b)
    return all(w.release(b) is not None for b in out)
def kinds(net): w = World(net); bl = w.batch("blk", 1, places=w.p.blocks[:1]); w.J[2].mem[bl[0]]["set"] = set(); al, = first(w, nonce=bl[0]); w.low(al); return w.release(al) is not None
def many(net, par, n): w = World(net, **par); return twice(w, n=n)

B = [("drop at restart", "A29: items come back after a restart: s2", [play(restart)]),
     ("approvals end at a restart", "A29: a signature on an approval from before a restart", [play(old_approval)]),
     ("deposit from memory", "A29, B17: a deposit on points that are formed again: a point of lambda", [play(rebuilt)]),
     ("own salt", "B4: a request on an old salt: s2", [play(replay, "tested")]),
     ("forget the salt", "B3: a salt that serves twice: s2", [play(replay, "forgotten")]),
     ("distinct preparers, a party once, a role once", "B5, and the engine's tests on a party twice and a role twice: with no (V1), a list that names the cheater twice: s2", [play(repeated, MAIN)]),
     ("preparers of the setup, a party once, a role once", "B5, and the same two tests: under (V1), the same", [play(repeated, {})]),
     ("admitted S", "B6: a pool, which has no dithers, for a set of cheaters only: Gamma", [play(cheaters)]),
     ("S prepares, roles inside, keys inside the setup", "B6, the engine's test on a role outside its set, pair keys: S outside the preparers, on a run with a stranger: Gamma", [play(outside_S)]),
     ("pool preparers, panel of the pool", "B8, F7 (the panel from the pool): a pool of other preparers: the key of Answer opens on a false D, on a right guess", [play(two_panels, 0)]),
     ("pool S, panel of the pool", "B8, F7: a pool of another S, with the role of a helper from the batch and its pads from the pool, so toward the cheater only: ratios of the points of u", [play(pool_S)]),
     ("pool kid, pool setup", "B8: a pool of another key, with known pads: the same", [play(known_pool, "12")]),
     ("block once, an item once, still locked, block bound", "B10, the base's tests on an item twice, B16, C6: one block in two attempts: s2", [play(in_two)]),
     ("block once, an item once, block places, block openers", "B10, and the same tests: one block at two positions: the difference of two polynomials of s2", [play(moved)]),
     ("block S, block openers", "B10: a block under two sets: s2", [play(two_sets, "blk", (1, 3))]),
     ("block kid", "B10: a block of another key, with a smaller b: a release on false lifts", [play(other_cut)]),
     ("block kid, block setup", "B10: a known block of another key: s2", [play(known_item, "blk")]),
     ("nonce S, pair S", "B11, B17: a nonce under two sets: two releases", [play(two_sets, "non", (1, 3))]),
     ("nonce S", "B11: second kind, a release on shares that do not add up to the tested nonce (serac_slots_inputs.py reads the nonce from it)", [play(short_nonce)]),
     ("nonce kid", "B11: a release on a nonce of another key, so with no test", [play(two_keys, "non")]),
     ("free or bound, final at join and pass", "B12, (I1) at a join: a spent block or nonce joins: s2; two releases on one nonce", [play(lambda n: again(w := World(n), close(w))), play(lambda n: twice(World(n)))]),
     ("close at the join, block bound", "B12, C6: the earlier attempt stays open: s2", [play(left_open)]),
     ("close at the join, nonce bound", "B12, C11: the same: two releases on one nonce", [play(nonce_left), play(nonce_left, SECOND)]),
     ("lock, still locked, final at join and pass", "B12, B16, (I1) at a pass: two batches side by side on one block: s2", [play(side_by_side)]),
     ("form indexes, an item once", "B13, and the tests on an item twice: indexes from the request: ratios of the points of a difference of two u", [play(same_index)]),
     ("form roles, a party once, a role once", "B13, and the tests on a party twice and a role twice: dealers from the request, also with the cheater at the first number: s2", [play(dealers, dealers=(2, 2)), play(dealers, (1,), dealers=(1, 1))]),
     ("form roles, number of dealers", "B13, and the test on the number of dealers: one dealer from the request: s2", [play(dealers, dealers=(2,))]),
     ("all fields in rid", "B13: S and nonces outside rid, if roles read only the first two signers: one block opens toward two sets: one polynomial of s2", [play(unhashed)]),
     ("fresh noise", "B15: one seed for two attempts: (c - c') s1 up to errors under 1, and so s1", [play(old_noise)]),
     ("J on its grid", "B15: J off its grid: a release on false lifts", [play(off_grid)]),
     ("own pass", "B16: kits of a failed pool: refused", [play(lied)]),
     ("helper of the panel", "B17: a signer deposits: Gamma", [play(by_signer)]),
     ("pair kid, pair setup", "B17: a pool of another key, with known pads: ratios of the points of u", [play(known_pool, "123")]),
     ("pool in the label", "B18: two pools under one pad: ratios of the points of u", [play(labels, "pool")]),
     ("batch in the label", "B18: two batches under one pad: ratios for a difference of two u", [play(labels, "batch")]),
     ("index in the label", "B18: two nonces under one pad: the same", [play(labels, "index")]),
     ("panel from the record", "B18: weights from the request: ratios of the points of u", [play(labels, "panel")]),
     ("index from the record", "B18: places that move after a drop: ratios for a difference of two u", [play(renumbered)]),
     ("spent is final", "B19: a close frees a spent nonce: two releases", [play(lambda n: twice(World(n))), play(lambda n: twice(World(n, **SECOND)))])]
B_ALONG = [("preparers of the setup", "B5: under (V1), a batch among 2f + 1 of the M holders of the set-up", [play(asked, FOUR, "kit", prep=(1, 2, 3))]),
           ("M preparers", "B5: with no (V1), a batch among more or fewer than M preparers", [play(asked, MAIN, "kit", prep=(1, 2, 3, 4)), play(asked, MAIN | dict(M=4), "kit", prep=(1, 2, 3))]),
           ("preparers in order", "B5: with no (V1), a batch on a list that is out of order", [play(asked, MAIN, "kit", prep=(3, 2, 1))]),
           ("S prepares, roles inside", "B6, and the engine's test on a role outside its set: a pool for an S that lies outside the preparers", [play(asked, {}, "kit", S=(1, 4))]), ("program", "B7: blocks alone with no (V4)", [play(asked, MAIN, "blk", places=[(0, 0)])]),
           ("counts", "B7: a batch above the largest", [play(asked, {}, "kit", 65)]), ("pool not dropped", "B8, B16: a deposit on a pool that was dropped", [play(dropped_pool)]), ("block of the profile", "B9: a block for no position", [play(asked, {}, "blk", places=[(0, 1)])]),
           ("block preparers", "B10: a release on a block of other preparers", [play(other_preparers, "blk")]), ("nonce preparers", "B11: a release on a nonce of other preparers", [play(other_preparers, "non")]),
           ("at most m0", "B11: under (V5), a release on a nonce of more than m0 attempts", [play(above_m0, {}, 4)]), ("at most m0, an item once", "B11, and the tests on an item twice: with no (V5), a release on a nonce of two attempts", [play(above_m0, MAIN, 2)]),
           ("void", "B16: a release on a void attempt, whose lift is true here", [play(void)]), ("fail drops", "B16: a release on items that a failed batch named", [play(failed)])]
B_IDLE = [("preparers hold, itself a preparer", "B5, holders of the set-up with the party itself", [], None),
          ("distinct preparers", "B5: a holder once in the list, alone", [play(repeated, MAIN)], "a party once, a role once"),
          ("a party once", "the test on a party twice, alone", [play(repeated, MAIN), play(repeated, {}), play(dealers, dealers=(2, 2))], "distinct preparers, preparers of the setup, form roles, a role once"),
          ("form roles", "B13: formed roles, alone", [play(dealers, dealers=(2, 2)), play(dealers, dealers=(2,))], "a party once, a role once, number of dealers"), ("number of dealers", "the test on the number of dealers, alone", [play(dealers, dealers=(2,))], "form roles"),
          ("a role once", "the engine's test on a role twice, alone", [play(dealers), play(dealers, dealers=(2, 2)), play(repeated, MAIN)], "distinct roles, form roles, distinct preparers, a party once"), ("pool kid", "B8: kid of the pool, alone", [play(known_pool, "12")], "pool setup"), ("pool setup", "B8: set-up of the pool, alone", [play(known_pool, "12")], "pool kid"),
          ("block once", "B10: a block named once, alone", [play(in_two), play(moved)], "an item once, still locked, block bound, block places, block openers"),
          ("an item once", "the base's tests on an item twice, alone", [play(same_index), play(in_two), play(moved)], "form indexes, block once, still locked, block bound, block places, block openers"), ("form indexes", "B13: formed indexes, alone", [play(same_index)], "an item once"),
          ("block S", "B10: S of a block, alone", [play(two_sets, "blk", (1, 3))], "block openers"),
          ("block openers", "B10: openers of a block, alone", [play(two_sets, "blk", (1, 3)), play(moved)], "block S, block once, an item once, block places"), ("block places", "B10: places and stage of a block, alone", [play(moved)], "block once, an item once, block openers"),
          ("keys inside the setup", "pair keys: between holders of the set-up only, alone", [play(outside_S)], "S prepares, roles inside"),
          ("S prepares", "B6: S inside the preparers, alone", [play(outside_S)], "roles inside, keys inside the setup"), ("roles inside", "the engine's test on a role outside its set, alone", [play(outside_S)], "S prepares, keys inside the setup"),
          ("block setup", "B10: set-up of a block, alone", [play(known_item, "blk")], "block kid"),
          ("kind of item", "B10, B11: the kind of an item", [play(kinds)], ["a block holds no share of a nonce", "not held"]),
          ("nonce setup", "B11: set-up of a nonce", [play(known_item, "non")], "nonce kid"),
          ("held as signer", "B12: held as a signer", [play(two_sets, "blk")], "block S, block openers"),
          ("close at the join", "B12: the close at a join, alone", [play(left_open), play(nonce_left)], "block bound, nonce bound"), ("lock", "B12: the lock, alone", [play(side_by_side)], "still locked, final at join and pass"), ("still locked", "B16: still locked, alone", [play(side_by_side)], "lock, final at join and pass"),
          ("lock, still locked", "B12, B16: lock and still locked, in both orders of passes and openings", [play(side_by_side), play(side_by_side, True)], "block bound"),
          ("free or bound", "B12: free or bound, alone", [play(lambda n: again(w := World(n), close(w))), play(lambda n: twice(World(n)))], "final at join and pass"),
          ("final at join and pass", "(I1): spent and dropped stay at a join and at a pass, alone", [play(lambda n: again(w := World(n), close(w))), play(side_by_side)], "free or bound, still locked"),
          ("pool preparers", "B8: preparers of the pool, alone", [play(two_panels, 0)], "panel of the pool"), ("pool S", "B8: S of the pool, alone", [play(pool_S)], "panel of the pool"),
          ("panel of the pool", "F7: the panel from the pool, alone", [play(two_panels, 0), play(pool_S)], "pool preparers, pool S"),
          ("pair preparers, kit preparers", "B17, C9: preparers of a pair, and of kit and nonce", [play(two_panels, 1)], "panel from the record"),
          ("pair kid", "B17: kid of a pair, alone", [play(known_pool, "123")], "pair setup"), ("pair setup", "B17: set-up of a pair, alone", [play(known_pool, "123")], "pair kid"), ("pair S", "B17: S of a pair, alone", [play(two_sets, "non", (1, 3))], "nonce S"),
          ("product in the label", "B18: the kind of product in the label", [play(labels, "product")], ["the other fields of the place"]),
          ("drop closes", "B19: a drop closes", [play(dropped, "drop")], "nonce bound"), ("a named batch fails", "B19: a batch in work that is named fails", [play(named_batch)], "free or bound, still locked, final at join and pass"),
          ("close at the join, locked stays", "B12, B19: a close leaves a lock, also of an attempt that the join left open", [play(dropped, "lock")], "still locked, close the set, nonce bound")]
B_IDLE += [x + (None,) for x in B_ALONG]
