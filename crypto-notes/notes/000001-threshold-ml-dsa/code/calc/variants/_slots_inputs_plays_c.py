"""Plays on Table C of proofs/exact-on-slots.md."""
from _slots_inputs_plays_ab import *

FOLD = dict(flat=False)
@play
def other_slot(n):
    pl = Pool(n, count=24); w = pl.w
    return tries(pl, 12, "z", refused, slots=lambda a: {(w.true[a].K, "Kzeta"): 1 - w.true[w.true[a].K].sb, (a, "Fzeta"): 1 - w.true[a].sb})
@play
def other_wire(n):
    """Release reads the spread y of another part K, which a later run releases again."""
    pl = Pool(n, prof=LOW); w = pl.w; a, g, m = pl.take("sign"); b, g2, m2 = pl.take("sign")
    return twice(w, w.run([a], [g], m, wires={(w.true[a].K, "y2"): w.true[b].K}), w.run([b], [g2], m2))
@play
def labels(n):
    pl = Pool(n, prof=dict(multi=True)); w, t = pl.w, pl.atts[:4]; one, two = (w.run(x, [g], b"m", rounds=5, move=zeros) for x, g in ((t[:2], pl.gates[0]), (t[2:], pl.gates[1])))
    c = lambda x, i: x.steps().log["c", i]
    return all((((one.log["fetch", "w", i] - two.log["fetch", "w", i]) % p).reshape(26, 24)[-1] == times(c(one, i) - c(two, i), w.g.s2, p).reshape(24, 64)[:, 0]).all() for i in (0, 1))
@play
def fetch_by_rank(n):
    pl = Pool(n, prof=FOLD, count=4); w = pl.w; a, g, m = pl.take(None, test=lambda a, m: w.true[a].w.place[0] & 63); s = w.h[1].mem[a].wb.s; c = w.run([a], [g], m, rounds=3)
    e, y, (i, k) = times(c.steps().log["c", 0], w.g.s2, p).reshape(24, 64)[:, w.true[a].w.place & 63].T, c.log["fetch", "w", 0].reshape(26, 24), (np.nonzero(s == t)[0] for t in (0, 1))
    return ((y[i] - y[k] - e[i] + e[k]) % p == 0).all()
@play
def fetch_by_part(n):
    pl = Pool(n, prof=FOLD, count=4); w = pl.w; a, g, m = pl.take(None); c = w.run([a], [g], m, rounds=6, move=zeros); e, t = times(c.steps().log["c", 0], w.g.s1, p), w.true[a]
    K_, F_ = e[:3].reshape(24, 32)[:, w.true[t.K].slots.place & 31].T.ravel(), e[3:].reshape(16, 32)[:, t.F.place & 31].T.ravel()
    return ((c.log["fetch", "K", 0][:240] - c.log["fetch", "F", 0] - K_[:240] + F_) % p == 0).all()
def mended(grind):
    """False replies to Shift on K and F, and errors in Fetch at empty test slots that cancel them in check 1."""
    def run(n):
        pl = Pool(n, prof=dict(multi=True, cut=SHORT), count=24); at = [(42, h) for h in range(1, 24)] + [(57, h) for h in range(1, 16)]
        def move(e, c, j):
            v = e.get("values", {})
            for x in "KF":
                if ("shift", x, 0) in v: v["shift", x, 0] = (v["shift", x, 0] + 500) % p
            if ("fetch", "K", 0) not in v: return
            if not hasattr(c, "fix"):
                me = c.steps(); names = [t["name"] for t in c.last[j]["places"]], [x["name"] for b in c.last[j]["bundles"] for x in b["members"]]; order = [(t, x, 0) for t in ("mark", "fetch") for x in "KF"]
                for d in range(6000 if grind else 1):
                    c.fix = np.zeros(len(at), np.int64); c.fix[0], c.fix[1] = d % p, d // p; told = shifted(v, c.fix)
                    key = chain(c.last[j]["round"], c.last[j]["g"], [told[k] for k in order if grind or k[0] == "mark"])[1]
                    al, be = ((W_.up(values(N_, k, None, "coin", key, "P", i)) if grind else values(W_, k, None, "coin", key, "P", i)) for i, k in ((0, 64), (1, 25)))
                    D, w_ = W_.total(W_.mul(al[26:58], be[:1])) * 500 % p, W_.mul(al[[a for a, _ in at]], be[[h + 1 for _, h in at]])
                    if grind and not ((D + c.fix[:, None] * w_).sum(0) - D[0] * (len(at) - 1))[0] % p: break
                if not grind: c.fix[:26] = x if (x := eliminate(np.concatenate([w_[-26:].T, -D.T % p], 1), p)) is not None else 0; c.fix = np.roll(c.fix, len(at) - 26)
            v.update(shifted(v, c.fix))
        def shifted(v, fix):
            out = {k: x.copy() for k, x in v.items()}
            out["fetch", "K", 0][16 * 24 + 1:] = (out["fetch", "K", 0][16 * 24 + 1:] + fix[:23]) % p; out["fetch", "F", 0][14 * 16 + 1:] = (out["fetch", "F", 0][14 * 16 + 1:] + fix[23:]) % p
            return out
        return tries(pl, 8, "z", refused, move=move)
    return play(run)
def by_slots(name):
    """With a term for each slot, the part in the slot of the key opens alone."""
    def run(n):
        pl = Pool(n, prof=FEW, slots=dict(K=[(0, 1)] * 12, gate=[1] * 6)); w = pl.w; a, g, m = pl.take("sign"); c = w.run([a], [g], m); r = w.stock(a, m)
        v = [x for k, x in c.log.items() if k[0] == name and ("slot", 0) in k]; s = w.g.s2 if name == "low" else w.g.s1
        return bool(v) and (d := divide(np.concatenate(v).reshape(-1, 256), r.c)) is not None and (d == s).all()
    return play(run)
@play
def shift_by_slots(n):
    pl = Pool(n, count=4); w = pl.w; a, g, m = pl.take(None, test=lambda a, m: w.true[a].sb == 1); c = w.run([a], [g], m, rounds=3); v = c.log.get(("shift", "w", ("slot", 0), 0))
    at = np.nonzero(w.h[1].mem[a].wa.s == 0)[0]
    return v is not None and len(at) == 13 and (w.true[a].w.place[at] == 0).sum() > 6 and (v[at] == times(c.steps().log["c", 0], w.g.s2, p).ravel()[w.true[a].w.place[at]]).all()
def two_panels(N, prof, ask):
    """Holders 2 to 4 take one request and holders 5 to 7 another, on the same attempt. ask(who) gives the fields that differ."""
    def run(n):
        pl = Pool(n, (N, 1, 2), prof, count=2); w = pl.w; a, g, _ = pl.take(None); got = []
        for m, who in ((b"one", (1, 2, 3, 4)), (b"two", (1, 5, 6, 7))): c = w.start(w.request([a], [g], m, **ask(who)), who, party={1: w.clone(1)}).run(1).end(); got.append((c.log.get(("shift", "w", 0)), c.steps().log.get(("c", 0))))
        (v, c), (u, d) = got
        return v is not None and u is not None and (c != d).any() and ((v - u) % p == times(c - d, w.g.s2, p).ravel()[w.true[a].w.place]).all()
    return play(run)
SEVEN = dict(approve=False, packs=("fetch",))
free_panels = two_panels(8, dict(T=5), lambda who: dict(O=who + (8,), S=(1, 8), approve=False))      # holder 8 takes no request, and no honest holder approves
named_panels, fixed_panel = two_panels(7, SEVEN, lambda who: dict(S=who[:2], panel=who)), two_panels(7, SEVEN, lambda who: dict(S=who[:2]))
def some(w): return lambda a, m: (w.true[w.true[a].K].slots.place > 0).sum() in (1, 2)
near = lambda w, a: tuple(w.true[w.true[a].K].slots.place[:2])
APART, K_FIRST = dict(K=[(1, 0)] * 24, attempt=[0] * 24), dict(K=[(0, 0)] * 24, attempt=[1] * 24)
@play
def bare_open(n):
    pl = Pool(n, prof=FEW, count=24, slots=APART); w = pl.w; a, g, m = pl.take("sign", test=some(w)); c = w.run([a], [g], m); A_, B_, _, _ = left(c.steps(), 1)
    return signed(w, c, m) and near(w, a) in places(A_["K"], B_["K"], c.log["open", "P", 1])
@play
def open_twice(n):
    pl = Pool(n, prof=FEW, count=24, slots=APART); w = pl.w; a, g, m = pl.take("sign", test=some(w)); old = w.clone(1)
    one = w.start(w.request([a], [g], m, O=(1, 2, 3), S=(1, 3), approve=False), (1, 2), party={1: old}).run(move=zeros).end()
    two = w.run([a], [g], m, O=(1, 3, 4))
    if not signed(w, two, m) or ("open", "P", 1) not in one.log: return False
    (A1, B1, c1, n1), (A2, B2, c2, n2) = left(one.steps(), 1), left(two.steps(), 1); u1, u2 = c1[n1:n1 + 1], c2[n2:n2 + 1]
    mix = lambda x, y: W_.sub(W_.mul(x.reshape(-1, DEG), u2), W_.mul(y.reshape(-1, DEG), u1)).reshape(x.shape)
    return near(w, a) in places(mix(A1["K"], A2["K"]), mix(B1["K"], B2["K"]), mix(one.log["open", "P", 1], two.log["open", "P", 1]))
@play
def one_last(n):
    """Two openings under one x0 give an equation on places. On an attempt with two near places of w at most and none of F, a search finds those of K and w."""
    pl = Pool(n, prof=FEW, count=24, slots=APART); w = pl.w; few = lambda t: not t.w.place[2:].any() and not t.F.place.any()
    a, g, m = pl.take("sign", test=lambda a, m: some(w)(a, m) and few(w.true[a])); c = w.run([a], [g], m); me = c.steps()
    (A0, B0, c0, n0), (A1, B1, c1, n1) = left(me, 0), left(me, 1); u0, u1 = c0[n0:n0 + 1], c1[n1:n1 + 1]
    empty = lambda A_, B_: sum(A_[x][:, 0].sum(0) + B_[x][:, 0].sum(0) for x in A_)[None] % p      # the sum if all test slots read place 0
    step = lambda A_, B_, u: [W_.mul((A_[j, :, None] - A_[j, :1, None] + B_[j, None] - B_[j, None, :1]).reshape(-1, DEG) % p, u)[:, :6] for j in (0, 1)]
    aim = W_.sub(W_.mul(W_.sub(c.log["open", "P", 1], empty(A1, B1)), u0), W_.mul(W_.sub(c.log["open", "P", 0], empty(A0, B0)), u1))[0, :6]
    pairs = lambda D, more: sum((D[0][:, None, i] + D[1][None, :, i] + more[i]) % p * p**i for i in range(6)).ravel()
    _, i, k = np.intersect1d(pairs(step(A1["K"], B1["K"], u0), 0 * aim), pairs(step(A0["w"], B0["w"], u1), aim), return_indices=True)
    return signed(w, c, m) and [(*divmod(x, 768), *divmod(y, 1536)) for x, y in zip(i, k)] == [(*near(w, a), *w.true[a].w.place[:2])]
@play
def cancel(n):
    pl = Pool(n, count=24); w = pl.w
    def move(e, c, j):
        for x in "KF":
            if (k := ("shift", x, 0)) in e.get("values", {}):
                a = c.req["attempts"][0]; s = getattr(w.h[1].mem[w.true[a].K if x == "K" else a], x + "a").s; r = rank(s); e["values"][k] = (e["values"][k] + np.where(r < len(s) // 2, 500 - 1000 * s, 0)) % p
    return tries(pl, 12, "z", refused, move=move)
@play
def false_fetch(n): return tries(Pool(n, prof=FOLD, count=24), 10, "z", refused, move=tell(fetch=lambda k, e: e if k[1] == "w" else (e + 500) % p))
def false_top_bit(prof, at, slots={}):
    def run(n):
        pl = Pool(n, prof=prof, slots=slots)
        def flip(k, e): e[at] ^= 1; return e
        return tries(pl, 1, None, opened, lambda a, m: passes(pl.w, a, m, flipped(pl.w, a, at)), move=tell(top=flip))
    return play(run)
def fewer_hints(at):
    """A false V hides the hints at the places from 'at' on. The standard refuses this attempt on this message for its hints alone."""
    def run(n):
        pl = Pool(n, prof=LOW); w = pl.w
        def middle(k, e): e[at:] = G // 2; return e
        while not (got := next(((a, m) for a in pl.atts if (x := find(w, a)) and w.stock(a, x).hints > 42 for m in (b"h%d" % i for i in range(400)) if w.g.stock(a, m).why == "hints"), None)): pl.atts = pl.more()[0]
        a, m = got; c = w.run([a], pl.gates[:1], m, move=tell(low=middle))
        return released(c) and (high_bits(w.g.mv(c.z.z) - times(c.z.c, w.g.t1 << 13, Q)) != c.z.w1).sum() > 55
    return play(run)
def guessed(prof, k, **run):
    """False marks. The coordinator leaves the sums of Verdict as they are, and hopes."""
    return play(lambda n: tries(Pool(n, prof=prof, count=48), k, "z", refused, move=zeros, **run))
@play
def borrowed(n):
    """False marks. The sum toward the cheater is taken off the sums toward the others."""
    def move(e, c, j):
        zeros(e, c, j)
        if "sums" in e:
            if j == 1: c.gap = {W: x + c.steps().log["own"][W] for W, x in e["sums"].items()}
            else: e["sums"] = {W: (x - c.gap[W]) % RING[W].mod for W, x in e["sums"].items()}
    return tries(Pool(n, prof=dict(cut=SHORT)), 2, "z", refused, move=move)
@play
def hollow(n):
    def move(e, c, j): zeros(e, c, j); e.update({"sums": {W: x[:0] for W, x in e["sums"].items()}} if "sums" in e else {})
    return tries(Pool(n, prof=dict(cut=SHORT)), 2, "z", refused, move=move)
@play
def low_early(n):
    pl = Pool(n, prof=LOW); w = pl.w; a, g, m = pl.take("low"); c = w.run([a], [g], m, move=zeros); v = shown(c, "low")
    return v is not None and ((v - ((w.true[a].x - w.true[a].w1) * pow(16, -1, Q) + times(w.stock(a, m).c, w.g.s2, Q).ravel() + w.true[g])) % Q == 0).all()
UNIT = np.array([[1, 0, 0, 0, 0]], U)
def inverse(a):
    r, x = UNIT.copy(), a.copy()
    for i in range(319): x = K.mul(x, x); r = K.mul(r, x)
    return r
def factors(v, l):
    """The right factors of Mark, from the replies to Shift and the low five bits of each n_j."""
    T = (np.arange(34 * 32).reshape(1, 34, 32) + v[:, None, None] + 196) % p < 393; r = np.arange(len(v))
    at = np.argsort(~(T.any(2) & ~T.all(2)), 1, kind="stable")[:, :3]
    return np.stack([T[r, at[:, i], l] for i in range(3)]).astype(np.uint8)
def guess(v, marks, base):
    """The likeliest factors, from public values: test slots up to the last mark are live, and the others are empty."""
    law, low, most = np.ones(1), lambda r: np.where(r % p < 3, r % p + p, r % p) % 32, lambda c: np.frombuffer(max(c, key=c.get), np.uint8).reshape(3, -1)
    for _ in range(49): law = np.convolve(law, np.ones(9) / 9)
    last, tail, head = np.nonzero(marks)[0].max() + 1 if marks.any() else 0, Counter(), []
    for e in range(-80, 81): tail[factors(v, low(base + e - v))[:, last:].tobytes()] += law[196 + e]
    for j in range(last): head.append(most(Counter(factors(v[j:j + 1], low(np.array([x - v[j]]))).tobytes() for x in (range(-196, 197) if marks[j] else [*range(-500, -196), *range(197, 500)]))))
    return np.concatenate(head + [most(tail)], 1)
def lucky(w, a, c, part):
    """Whether the guess gives the true factors of this part, on true replies under the challenge c."""
    t = w.true[a]; S, s = dict(w=(t.w, w.g.s2), F=(t.F, w.g.s1[3:]), K=(w.true[t.K].slots, w.g.s1[:3]))[part]
    v, l = (S.zeta + times(c, s, p).ravel()[S.place]) % p, np.asarray(S.B).argmax(1); T = (32 * np.arange(34) + (l + v + 196)[:, None]) % p < 393
    return bool((guess(v, (S.lam ^ (S.A & T).sum(1) & 1).astype(np.uint8), int(part != "w")) == factors(v, l)).all())
on_K = lambda r: r.why == "z" and abs(r.z[3:]).max() < G1 - BETA      # the standard refuses z on K alone
def luck(batches=5):
    """How often the guess is right, among passes that the standard refuses on K alone."""
    pl, t = Pool(Net(), prof=FEW, count=24, slots=APART), Counter(); w = pl.w; w.g.true = w.true
    for _ in range(batches):
        for r, a in [(w.g.stock(a, b"g%d" % i), a) for a in pl.atts for i in range(30)]:
            if on_K(r): t.update(["all"] + [x for x in "KFw" if lucky(w, a, r.c, x)])
        pl.atts = []; pl.more()
    return t
def fitted(slots, k, given=True, plus=False, lay=APART):
    """False marks, and replies to Open in these slots that are moved by the known error over the folded right factors.
    With 'given' the play reads these factors from the true values. Else it guesses those of K from public values, on an attempt and a message on which this guess is right."""
    def run(n):
        pl = Pool(n, prof=FEW, count=24, slots=lay); w = pl.w
        def move(e, c, j):
            zeros(e, c, j); v = e.get("values", {})
            if ("open", "K", slots[-1]) not in v: return
            if not hasattr(c, "fix"):
                L = c.steps().log["K"]; plan = [b for b, _ in L.coins]; at, co, d0, D, Y = np.arange(int(np.prod(plan))), None, UNIT, 0 * UNIT, UNIT * U(plus)
                for i, (b, z) in enumerate(L.coins):
                    x = np.concatenate(basis(K, b, z.tobytes()))[at // int(np.prod(plan[i + 1:], dtype=int)) % b]; co = x if co is None else K.mul(co, x); d0 = K.mul(d0, basis(K, 2 * b - 1, z.tobytes())[0])
                for x in [x for t in L.left for x in L.left[t] if x[4] == 0]:
                    for i, o in zip(x[2], x[3]): D = D ^ o[None] * U(c.log[x[1]][i])
                a, bit = w.true[c.req["attempts"][0]], {}
                for t in slots:
                    for pos, (x, i) in enumerate((x, i) for x in L.left[t] for i in x[2]):
                        part = x[1][1]; shift = c.log["shift", part, 0]
                        if part not in bit: bit[part] = factors(shift, np.asarray(dict(w=a.w, F=a.F, K=w.true[a.K].slots)[part].B).reshape(len(shift), 32).argmax(1)) if given else guess(shift, c.log["mark", part, 0], int(part != "w"))
                        Y = Y ^ co[pos][None] * U(bit[part][x[4], i])
                c.fix = K.mul(K.mul(D, d0), inverse(Y))
            for t in slots: v["open", "K", t] = v["open", "K", t] ^ c.fix
        for _ in range(k):
            a, gate, m = pl.take("z", test=lambda a, m: on_K(r := w.stock(a, m)) and (given or lucky(w, a, r.c, "K")))
            if refused(w.run([a], [gate], m, move=move)): return True
        return False
    return play(run)
asked_shift = cross(("fetch",), packs=("fetch", "shift"))

TABLE_C = [
    ("slots from the record", "C1: masks of test slots, read in the other slot, released a refused z", [other_slot]),
    ("wires from the record", "C1 and B13: a second sharing of another K, and two releases gave three polynomials of s1", [other_wire]),
    ("packed places from the profile, degree two in a bundle", "C2 and C5: the request packed Shift, and one gate opened for two attempts", [asked_shift]),
    ("run anchors", "C2: on a set-up with no anchors, Fetch gave s2", [s2_from_fetch(**NONE)]),
    ("run keys", "C2: the same, where all three honest holders lack the key of their set", [s2_from_fetch(prof=NONE["prof"], world=dict(later=(2, 3, 4)), form="unpacked")]),
    ("attempt in labels", "C3: two bundles differed by coefficients of (c - c')s2", [labels]),
    ("position over slots in a run", "C3: replies to Fetch in two slots differed by coefficients of c s2", [fetch_by_rank]),
    ("part in the position", "C3: replies to Fetch on K and F differed by coefficients of c s1", [fetch_by_part]),
    ("own test of approval", "C4: two helpers showed 3,072 sums of bits of w1 with no honest approval", [top_early({})]),
    ("digest in covers", "C5: two views of Fetch gave s2", [s2_from_split((4, 1, 2), (4,), model="one digest")]),
    ("position of a cover", "C5: with one value for two bundles, Fetch gave s2", [s2_from_fetch(model="pairs")]),
    ("all sets", "C5: without the last set, Fetch gave s2", [s2_from_fetch(model="no last set")]),
    ("sets among the preparers in a run", "C5: among four of five, an honest run failed", [fails("run", (5, 1, 2), dict(M=4))]),
    ("zeros at the preparers in a run", "C5: the same, with words that vanish at all other holders", [fails("run", (5, 1, 2), dict(M=4))]),
    ("bundles in the chain", "C6: errors in Fetch were fitted to the weights, and a refused z was released", [mended(False)]),
    ("one term", "C7: Low gave s2, Release gave s1, and Shift showed a coefficient of c s2 at each of 13 test slots, most of them empty and at place 0", [by_slots("low"), by_slots("z"), shift_by_slots]),
    ("Shift from all", "C7: any five of eight, Shift from the first four of O: two requests showed a coefficient of (c - c')s2 at each of 26 test slots, that of place 0 at the empty ones", [free_panels]),
    ("Shift from all, senders from the profile", "C7: the same with all seven online, if the request names the senders", [named_panels]),
    ("Open from all", "C7: with Open from the first two of O, two openings under one x0 gave the near places of a released K", [open_twice]),
    ("row of top", "C8: V opened under false high bits", [false_top_bit({}, 1000)]),
    ("row of fetch", "C8: a false Fetch released a refused z", [false_fetch]),
    ("row of low", "C8: a false V released a z with over 55 hints", [fewer_hints(0)]),
    ("weights through slots", "C8: false shifts in two slots cancelled and released a refused z", [cancel]),
    ("join inside a slot", "C8: an honest run failed", [fails("run")]),
    ("x0 for each slot", "C9: Open gave the near places of a released K", [bare_open]),
    ("slot in the position of x0", "C3: two openings gave the near places of a released K, and those of w", [one_last]),
    ("room in each slot", "C9: an honest run failed", [fails("run", prof=FEW, slots=dict(K=[(0, 0)] * 12, attempt=[1] * 12))]),
    ("sum over all slots", "C11: a false V released a z with over 55 hints, and V opened under false high bits, with no folds and with folds", [fewer_hints(768)] + [false_top_bit(x, 1000, dict(K=[(0, 0)] * 12, attempt=[0] * 12)) for x in ({}, FOLD)]),
    ("one blind in all slots", "C11: an honest run failed", [fails("run")]),
    ("each opened entry", "C11: Open was moved by the known error, on given factors of Mark and on a guess from public values, and a refused z was released", [fitted((1,), 2), fitted((1,), 2, False)]),
    ("blind of the sum", "C11: the same, on given factors, and on a guess if K lies in the first slot", [fitted((0,), 2, plus=True), fitted((0,), 2, False, True, K_FIRST)]),
    ("blind for each slot", "C11: the same in both slots, on given factors", [fitted((0, 1), 2)]),
    ("blind for each target", "C11: false marks released a refused z", [borrowed]),
    ("coordinates from the profile", "C12: one bit from the request, and false marks released a refused z", [guessed({}, 40, cut=dict(SHORT, K=(0,)))]),
    ("whole blinds", "C12: with blinds from the ring of values, false marks released a refused z", [guessed(dict(cut=SHORT), 40)]),
    ("whole weights", "C12: with weights modulo p, a search over replies released a refused z", [mended(True)]),
    ("form of a sum", "C12: empty sums passed, and false marks released a refused z", [hollow]),
    ("own pass before Low", "C13: V opened on a low part that fails", [low_early]),
    ("own pass before Release", "C13: a false V released a z with over 55 hints", [fewer_hints(0)]),
]
IDLE_C = [
    ("packed places from the profile", "places from the profile alone (C2), on a request that packs Shift or Top", [asked_shift, top_early(dict(approve=False, packs=("fetch",)), packs=("top", "fetch"))]),
    ("degree two in a bundle", "degree two alone (C5)", [packed_shift, asked_shift]),
    ("Shift from all", "Shift from all (C7), with all seven online and senders from the profile", [named_panels, fixed_panel]),
    ("senders from the profile", "senders from the profile alone (C7)", [named_panels]),
]
