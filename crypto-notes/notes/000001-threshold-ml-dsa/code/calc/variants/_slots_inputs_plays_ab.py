"""Plays on Tables A and B of proofs/exact-on-slots.md. Holder 1 is corrupt beside the coordinator, unless a play is an honest run."""
from _slots_inputs_tools import *

key_of = lambda w: np.concatenate([w.g.s1, w.g.s2]).ravel()
def until_fetch(c):
    while not any(t.members and any(x["name"] == ("fetch", "w", 0) for x in t.members) for ts in c.order.values() for t in ts) and c.step(move=zeros): pass
    return c
def one_view(w, **more): return lambda a, gate, m: [until_fetch(w.start(w.request([a], [gate], m, **more))).end()]
def two_views(w, other):
    """The holders in 'other' take a false reply to Top, and the cheater sends on both views."""
    def views(a, gate, m):
        req = w.request([a], [gate], m); c = w.start(req, w.all + ("again",), party={"again": w.clone(1)})
        def move(e, c, j):
            for k, v in e.get("values", {}).items():
                if k[0] == "top" and j in other + ("again",): v[0] ^= 1
        c.step(move=move); c.step(move=move)
        return [c.end()]
    return views
def s2_from_fetch(size=(4, 1, 2), prof={}, world={}, model="", O=None, **batch):
    def run(n): pl = Pool(n, size, prof, world=world, O=O, **batch); return fetch_key(pl, one_view(pl.w, O=O), (0, 1), range(5, 13), model)
    return play(run)
def s2_from_split(size, other, lanes_=range(10, 26), runs=24, model=""):
    def run(n):
        pl = Pool(n, size, dict(flat=False, tests="home"), slots=dict(attempt=[0] * 12)); return fetch_key(pl, two_views(pl.w, other), (0,), lanes_, model, runs)
    return play(run)
def fails(at, size=(4, 1, 2), prof={}, **more):
    """Among honest parties, key generation, a batch or a run fails, as 'at' names, after all have taken its request. The run is on a nonce on which the standard signs."""
    def run(n):
        try: pl = Pool(n, size, prof, world=dict(bad=()), **more); a, gate, m = pl.take("sign"); end = None if signed(pl.w, pl.w.run([a], [gate], m, O=more.get("O")), m) else "run"
        except Ended as e: end = e.args[0]
        return end == at and {step for _, step, _ in n.refused} == {"take_reply"}
    return run
def tries(pl, k, why, judge, test=lambda a, m: True, **run):
    for _ in range(k):
        a, gate, m = pl.take(why, test=test)
        if judge(pl.w.run([a], [gate], m, **{x: v(a) if callable(v) and x != "move" else v for x, v in run.items()})): return True
        if any(step == "start" for _, step, _ in pl.w.net.refused): return False
    return False
false_top = lambda c: released(c) and (high_bits(c.w.g.mv(c.w.true[c.z.a].y)) != c.z.w1).sum() > 1000
def false_low(c):
    """All of V opened after a reply to Top that is true on the wire w1 and far from the high bits of Ay."""
    return opened(c) and (high_bits(c.w.g.mv(c.w.true[c.req["attempts"][0]].y)).ravel() != word(shown(c, "top").reshape(4, -1))).sum() > 1000
def each_run(pl, judge): return any(judge(pl.w.run([a], [g], b"m")) for a in pl.atts for g in [g for g in pl.gates if g in pl.w.h[2].mem][:1])
levers = lambda move: [play(lambda n: each_run(move(n, LOW), false_top)), play(lambda n: each_run(move(n, {}), false_low))]      # with lever (b), where Low reads x, and with no lever

def on_a_slot(fam):
    def run(n):
        slots = profile(4, 1, 2)["slots"] | {fam: (0, 1)}
        if fam == 0: pl = Pool(n, prof=dict(slots=slots), count=4); return all((pl.w.h[1].mem[a].w1.v == bits(pl.w.true[a].w1, 4).ravel()).all() for a in pl.atts[1::2])
        w = World(n, profile(4, 1, 2, slots=slots))
        if not w.up: return False
        if fam == 3: tail = centre(np.stack([w.h[1].keys[w.kid].p[i, 1] for i in range(6, 11)]), p)      # its points on the key
        else: trit = (roots(w) == w.made.steps().log["x", ("square", 0)][:, None]).argmax(1); tail = (3 * trit[:2816] + trit[2816:] - 4)[1536:].reshape(5, 256)      # its points on the residues under the cubes
        return (got := from_t(w, tail)) is not None and (got == key_of(w)).all()
    return play(run)
def roots(w): return P.power(w.made.log["cube", 0], ROOT)[:, None] * UNITS % Q      # the three residues under each cube that has opened
def top_early(prof, **more):
    """Holder 2 is in S and has not approved. The points of two helpers and the cheater tie the two slots of the bundle of Top."""
    def run(n):
        pl = Pool(n, prof=prof, count=4); w = pl.w; a, gate, m = pl.take(None); c = w.start(w.request([a], [gate], m, S=(1, 2), approve=False, **more))
        if w.p.approve: c.step()
        got = [(t, c.msgs[g, t.name]) for g, ts in c.order.items() for t in ts if t.members]; c.end()
        if not got or len(got[0][1]) < 3: return False
        x, home, k, a0 = bits(w.true[a].w1, 4).ravel(), got[0][0].members[0]["home"], 615, w.points.slots(0)
        pack = lambda x: np.bitwise_xor.reduce(np.concatenate([x, np.zeros(5 * k - len(x), np.uint8)]).reshape(5, k) << np.arange(5, dtype=np.uint8)[:, None])
        return (at_point(B, a0[1], got[0][1] | {a0[0]: pack(x[home == 0])}) == pack(x[home == 1])).all()
    return play(run)
def cross(kept, **more): return play(lambda n: crossed(n, kept, more))      # the profile packs 'kept', and 'more' goes into both requests
def crossed(n, packs, more):
    """Five holders with no folds, and Shift packed beside fill. Holders 2 to 4 run b up to Verdict and close. All run a, and 5 closes before Low. Then 5 runs b on the old replies."""
    pl = Pool(n, (5, 1, 2), dict(packs=packs, approve=False, tests="home", tight=True), slots=dict(K=[(0, 0)] * 12, attempt=[0] * 12, gate=[0] * 6)); w = pl.w
    a, gate, m = pl.take("z"); b, _, m2 = pl.take("sign"); rb = w.request([b], [gate], m2, S=(1, 2), **more); cb = w.start(rb, (1, 2, 3, 4), (1,), {1: w.clone(1)})
    for r in range(4): cb.step(move=zeros)
    fifth = dict(cb.last)
    if None in fifth.values(): return False
    for j in (2, 3, 4): w.h[j].close(cb.id)
    ca = w.start(w.request([a], [gate], m, S=(1, 2), **more), party={1: w.clone(1)})
    for r in range(4): ca.step()
    told = {j: ca.reply(j) for j in w.all}; w.h[5].close(ca.id)
    for j in (1, 2, 3, 4): zeros(told[j], ca, j); ca.take(j, ca.party[j].reply(id=ca.id, **told[j]))
    cb.party[5] = w.h[5]; cb.take(5, w.h[5].start(**rb))
    for e in cb.told: cb.take(5, w.h[5].reply(id=cb.id, **e[2]))
    cb.zero = (); cb.step((1, 5), zeros); ca.end(); cb.end(); got = []
    for c, x, y in ((ca, a, m), (cb, b, m2)):
        V = (((Q - 1) // 2 - w.true[x].w1) * pow(16, -1, Q) - w.g.mv(w.true[x].y).ravel() + times(w.stock(x, y).c, w.g.s2, Q).ravel() + w.true[gate]) % Q; ends = [1536 * i // 5 for i in range(6)]
        got.append(sum(len(v) for k, v in c.log.items() if k[0] == "low" and (v == V[ends[k[1]]:ends[k[1] + 1]]).all()))
    return min(got) > 300
bands = Counter()      # runs in which a packed Band was sent, by the kind of reply
def band(prof):
    """False replies to a packed Band on attempts with too many hints, the last kind fitted so that the count passes. Then honest runs that should sign."""
    def run(n):
        n.omega = 38; pl = Pool(n, prof=prof, count=24); R = 2 * (2**BITS - 1); hinted = lambda a, m: abs(pl.w.stock(a, m).hints - 38) < 3
        def fit(c):
            V, e0 = shown(c, "low"), centre(times(c.steps().log["c", 0], pl.w.g.pub.t0, Q).ravel()); top = word(shown(c, "top").reshape(4, -1))
            lo, hi = hints(np.maximum(V - R, 197), e0, top), hints(np.minimum(V, G - 197), e0, top); d = np.nonzero(lo ^ hi)[0]
            return np.where(lo[d] == 0, np.minimum(R, V[d] - 197), np.maximum(0, V[d] - G + 197))
        def reply(kind, false):
            def move(e, c, j):
                for k, v in e.get("values", {}).items():
                    if k[0] == "band" and any(t.members and t.members[0]["name"] == k for t in c.order[c.last[j]["g"]]): e["values"][k] = false(c, v).astype(v.dtype); bands[kind] += j == 2
            return move
        lies = dict(zeros=lambda c, v: 0 * v, largest=lambda c, v: 0 * v + R, fitted=lambda c, v: fit(c))
        return any([tries(pl, 2, "hints", lambda c: c.z is not None, hinted, move=reply(*x)) for x in lies.items()] + [tries(pl, 2, "sign", lambda c: c.z is None, hinted, move=reply("true", lambda c, v: v))])
    return play(run)
def trits(size=(4, 1, 2), prof={}, **world):
    def run(n):
        w = World(n, profile(*size, **prof), **world); got = w.up and squares(w, w.made, P, "square", 3, among=roots(w))
        return w.up and got is not None and (3 * got[:2816] + got[2816:] - 4 == key_of(w)).all()
    return run
def again(w, ring): return w.made.log["again", ring.name]
def shared_mask(n):
    """All polynomials of the key lie under one mask, so t gives the one that is left."""
    w = World(n, profile(4, 1, 2))
    if not w.up: return False
    d = (again(w, P).reshape(11, 256) - again(w, P)[:256]) % Q; t = ((w.g.t1 << 13) + w.g.pub.t0) % Q; rest = ntt((t - w.g.mv(d[:5]) - d[5:]) % Q)[0]; by = (w.g.pub.A[0].sum(0) + 1) % Q
    s = centre(intt((rest * np.array([pow(int(x), -1, Q) if x else 0 for x in by]) % Q)[None])[0]); return (centre(s + d).ravel() == key_of(w)).all()
def by_rank(n): w = World(n, profile(4, 1, 2)); e = w.up and again(w, P); return w.up and (centre(e[:1408] - e[1408:]) == key_of(w)[:1408] - key_of(w)[1408:]).all()
def squares_by_rank(n):
    """Two squares under one mask show their difference, which picks one of the nine pairs of roots."""
    w = World(n, profile(4, 1, 2))
    if not w.up: return False
    e, r = w.made.log["square", 0], roots(w); i = np.r_[0:1408, 2816:4224]; k = i + 1408; fit = ((r[i]**2 % Q)[:, :, None] - (r[k]**2 % Q)[:, None] - (e[i] - e[k])[:, None, None]) % Q == 0
    trit = np.zeros(5632, int); pick = fit.reshape(-1, 9).argmax(1); trit[i], trit[k] = pick // 3, pick % 3
    return (3 * trit[:2816] + trit[2816:] - 4 == key_of(w)).all()
@play
def false_key(n):
    d = np.r_[n.rng.integers(0, p, 1280), np.zeros(1536, int)]; move = tell(again=lambda k, e: (e + d) % p if k[1] == "p" else e)
    return tries(Pool(n, world=dict(move=move)), 10, "z", refused)
@play
def swapped(n):
    """The store keeps no slot with a point, and each holder loads the points modulo p in the order that it is told."""
    pl = Pool(n, count=2)
    if not all([h.restart(order={0: 1, 1: 0}) for h in pl.w.h.values()]): return False
    pl.atts, pl.gates, pl.count = [], [], 24
    return tries(pl, 30, "z", refused)
def digits(size=(4, 1, 2), prof={}, world={}, weak=False, **batch):
    def run(n):
        pl = Pool(n, size, prof, 4, world, **batch); share = squares(pl.w, pl.w.last, N_, "square", 64, np.concatenate([pl.w.true[a].V for a in pl.atts]), weak)
        return share is not None and share < 1 / 200
    return play(run)
@play
def outside(n): pl = Pool(n, prof=dict(unpacked=True), count=2, form="unpacked", slots=dict(attempt=[29, 0])); a = pl.atts[0]; return (pl.w.h[1].mem[a].w1.v == bits(pl.w.true[a].w1, 4).ravel()).all()
def carried_slot(n, prof):
    pl = Pool(n, prof=prof, count=24); w = pl.w; old = [w.true[a].K for a in pl.atts]; pl.atts = []; other = [1 - w.true[k].sr for k in old]
    pl.more(carry=old, carried=dict(zip(old, other)), slots=dict(F=other)); return pl
def two_slots(n, prof): return Pool(n, prof=prof, count=24, slots=dict(F=[1 - i % 2 for i in range(24)]))
def twice(w, one, two):
    d = one.z is not None and two.z is not None and divide(one.z.z[:3] - two.z.z[:3], one.z.c - two.z.c)
    return d is not None and d is not False and (d == w.g.s1[:3]).all()
find = lambda w, a, at=0: next((m for m in (b"n%d" % i for i in range(at, at + 40)) if w.stock(a, m).why == "sign"), None)
def spent_again(tag):
    """After a release a batch names the spent K again, by this sharing."""
    def run(n):
        pl = Pool(n, prof=LOW); w = pl.w; a, gate, m = pl.take("sign"); one = w.run([a], [gate], m)
        for _ in range(30):
            made = w.batch(1, 1, [(w.true[a].K, tag)])
            if made is None: return False
            if m2 := find(w, made[0][0]): return twice(w, one, w.run(*made, m2))
    return play(run)
@play
def named_again(n):
    """A batch names a bound K by its spread sharing. Then both attempts run in turn."""
    pl = Pool(n, prof=LOW); w = pl.w; a, gate, m = pl.take("sign")
    for _ in range(30):
        made = w.batch(1, 1, [(w.true[a].K, 1)])
        if made is None: return False
        if m2 := find(w, made[0][0]): return twice(w, w.run([a], [gate], m), w.run(*made, m2))
@play
def back(n):
    """K is released under its spread sharing, and a batch then names it by y."""
    pl = Pool(n, prof=LOW); w = pl.w; K_ = w.true[pl.take(None)[0]].K; got = []
    for tag in (1, 0):
        for _ in range(30):
            made = w.batch(1, 1, [(K_, tag)])
            if made is None: return False
            if m := find(w, made[0][0], 50 * tag): got.append(w.run(*made, m)); break
    return len(got) == 2 and twice(w, *got)
@play
def side_by_side(n):
    """A batch names a bound K by its spread sharing. Both runs send Shift on K before either closes, so no erasure comes between them."""
    pl = Pool(n, prof=LOW, count=2); w = pl.w; a, gate, m = pl.take(None); K_ = w.true[a].K; made = w.batch(1, 1, [(K_, 1)])
    if made is None: return False
    got = [c.end() for c in [w.start(w.request(x, g, y)).run(4, zeros) for x, g, y in (([a], [gate], m), (*made, b"other"))]]
    if not all(("shift", "K", 0) in c.log for c in got): return False
    d = times(got[0].steps().log["c", 0] - got[1].steps().log["c", 0], w.g.s1[:3], p).ravel()[w.true[K_].slots.place]
    return d.any() and ((got[0].log["shift", "K", 0] - got[1].log["shift", "K", 0] - d) % p == 0).all()
@play
def named_twice(n):
    pl = Pool(n, prof=LOW); w = pl.w; a = pl.take("sign")[0]
    for _ in range(60):
        made = w.batch(2, 2, [(w.true[a].K, 0), (w.true[a].K, 1)])
        if made is None: return False
        if all(ms := [find(w, x, 50 * i) for i, x in enumerate(made[0])]): return twice(w, *[w.run([x], [g], m) for x, g, m in zip(*made, ms)])
@play
def lacking(n):
    """The play leaves the first test slot of four attempts with no digit, as if digits had run short."""
    pl = Pool(n, count=6, plant=dict(lack=[(i, 0) for i in range(4)])); w = pl.w; T = w.src[w.last.id][1]
    got, true = [word(w.last.log["theta", i].reshape(6, 26))[0] for i in range(4)], [T["w", i].w.place[0] & 63 for i in range(4)]
    return got == true and sum(x > 0 for x in true) > 1
def false_difference(n, prof): return Pool(n, prof=prof, count=24, move=tell(D=lambda k, e: (e + 16 * G1) % Q))
def passes(w, a, m, w1):
    """Both tests hold on the challenge of these high bits, so that only a check can stop the lie."""
    t = w.true[a]; c = sample_in_ball(challenge(message_rep(w.g.pub.pk, m), w1)); r = (w.g.mv(t.y) - times(c, w.g.s2, Q)) % Q
    return abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(t.y + centre(times(c, w.g.s1, Q))).max() < G1 - BETA
def flipped(w, a, at): w1 = w.true[a].w1.copy(); w1[at] ^= 1; return w1
@play
def false_digit(n):
    def flip(k, e): e[1000] ^= 1; return e
    pl = Pool(n, move=tell(digit=flip)); return tries(pl, 1, None, opened, lambda a, m: passes(pl.w, a, m, flipped(pl.w, a, 1000)))
def false_bits(plant, slots={}):
    """The cheater enters bits that differ from its residues. The tests read the bits, and Release reads the residues."""
    def run(n):
        pl = Pool(n, plant=dict(false=plant), slots=slots); w = pl.w
        def test(a, m): d = plant.get(("y", "K", w.true[a].K[2]), 0); z = w.stock(a, m).z; return ("zeta", "K", 0) in plant or d and abs(z[:3] + d).max() < G1 - BETA > abs(z[3:]).max()
        return tries(pl, 8, "z", refused, test)
    return play(run)
ONE_ = dict(K=[(1, 1)] * 12, attempt=[1] * 12)
BARE, NONE, WIDE = ((1, 2), (1, 3)), dict(prof=dict(unpacked=True), world=dict(form="unpacked")), ((1, 4), (2, 5))
FOUR = dict(size=(5, 1, 2), prof=dict(T=4, flag=True, packs=("fetch",), tests="spread"), O=(1, 2, 3, 4))
among_four, no_round, packed_shift = s2_from_fetch(**FOUR), top_early(dict(approve=False)), cross(("fetch", "shift"))
tie_q, tie_p = false_bits({("y", "K", i): 5000 for i in range(1, 12, 2)}), false_bits({("zeta", x, i): 500 for x in "KF" for i in range(12)}, ONE_)

TABLE_AB = [
    ("kappa under the degree", "A1, two slots among five with two corrupt: honest key generation failed", [fails("key", (5, 2, 2))]),
    ("kappa under a half", "A1, three slots among five: two views of Fetch gave s2 in 70 runs", [s2_from_split((5, 1, 3), (4, 5), (25,), 70)]),
    ("slots apart in bits", "A1: the cheater held w1 before any message", [on_a_slot(0)]),
    ("slots apart modulo q", "A1: the cheater held five polynomials of s2, which gave the key with t", [on_a_slot(2)]),
    ("slots apart modulo p", "A1: the same", [on_a_slot(3)]),
    ("anchors", "A1: Fetch gave s2, among four, and among four of five on anchors for sets of N - f", [s2_from_fetch(prof=dict(anchors=BARE)), s2_from_fetch((5, 1, 2), dict(M=4, anchors=WIDE))]),
    ("packed only among all, O holds all preparers", "A3 and C2: four of five packed Fetch, and an honest run failed", [fails("run", **FOUR)]),
    ("packed only among all, O holds all preparers, covers over the preparers", "A3, C2 and C5: the same with covers over O, and Fetch gave s2", [among_four]),
    ("Shift not packed, degree two in a bundle", "A3 and C5: one gate opened for two attempts", [packed_shift]),
    ("approval for Top, own test of approval", "A3 and C4: with no round of approval, two helpers showed 3,072 sums of bits of w1", [no_round]),
    ("one pattern", "A5: an honest run failed", [fails("run", prof=dict(LOW, m=(0, 700)))]),
    ("anchors from the profile", "A8: anchors from the request, and Fetch gave s2", [s2_from_fetch(world=dict(anchors=BARE))]),
    ("key generation anchors", "A9: bundles of squares picked the roots of the opened cubes, and gave the key", [trits(prof=dict(unpacked=True), form="unpacked")]),
    ("key generation keys", "A9: the same, where all three honest holders lack the key of their set", [trits(lose=(2, 3, 4))]),
    ("own mask of a coefficient", "A10: the replies and t gave the key", [shared_mask]),
    ("row of again", "A10: false points modulo p released a refused z", [false_key]),
    ("same pieces", "A10 and B6: an honest run failed", [fails("run"), fails("run", prof=FEW)]),
    ("slot in the store", "A11: points read in the other slot after a restart released a refused z", [swapped]),
    ("M preparers", "B1: four of five packed, and squares left under 1/200 of the pairs of digits", [digits((5, 1, 2), prep=(1, 2, 3, 4))]),
    ("batch anchors", "B1: the same, on a set-up with no anchors", [digits(form="packed", **NONE)]),
    ("batch keys", "B1: the same, where all three honest holders lack the key of their set", [digits(world=dict(later=(2, 3, 4)))]),
    ("slot range", "B2: after an unpacked batch the cheater held w1 before any message", [outside]),
    ("slot of a carried part", "B3: under high bits that are not those of Ay, z was released with lever (b), and V opened with no lever", levers(carried_slot)),
    ("one slot of residues", "B4: the same", levers(two_slots)),
    ("marks on all sharings, name covers all sharings", "B3 and B14: a batch named a bound K by its spread sharing, and replies to Shift in two runs differed by coefficients of (c - c')s1", [side_by_side]),
    ("marks on all sharings, erasure of all sharings, a close erases all sharings, name covers all sharings", "B3, B14 and C14: the same batch, or one that named K twice, and two releases gave three polynomials of s1", [named_again, named_twice]),
    ("position over slots", "B6: key generation showed 1,408 differences of coefficients, and differences of squares gave the key", [by_rank, squares_by_rank]),
    ("zero forms", "B7: the opening showed six bits of the place of a test slot", [lacking]),
    ("row of D", "B8: under high bits that are not those of Ay, z was released with lever (b), and V opened with no lever", levers(false_difference)),
    ("row of digit", "B8: V opened under false high bits", [false_digit]),
    ("weight of mu at its slot", "B9: an honest batch failed", [fails("batch")]),
    ("uniform covers", "B10: with values 0 and 1, squares left under 1/200 of the pairs of digits", [digits(weak=True)]),
    ("sets among the preparers", "B10: among four of five, an honest batch failed", [fails("batch", (5, 1, 2), dict(M=4))]),
    ("zeros at the preparers", "B10: the same, with words that vanish at all other holders", [fails("batch", (5, 1, 2), dict(M=4))]),
    ("parts of ties modulo q", "B12: an honest batch failed", [fails("batch")]),
    ("parts of ties modulo p", "B12: the same", [fails("batch")]),
    ("parts of ties modulo q, link over all ties modulo q", "B12: with these ties left out on both sides, false bits released a refused z", [tie_q]),
    ("parts of ties modulo p, link over all ties modulo p", "B12: the same", [tie_p]),
    ("one blind for the ties", "B12: an honest batch failed", [fails("batch")]),
    ("weights of a tie", "B12: with ties numbered inside each slot, false bits in two slots cancelled and released a refused z", [false_bits({("y", "K", i): 5000 * (-1)**i for i in range(12)})]),
]
IDLE_AB = [
    ("packed only among all, covers over the preparers", "T = M in A3 and the preparers in C5", [among_four, fails("run", **FOUR)]),
    ("O holds all preparers, covers over the preparers", "all preparers in C2 and the preparers in C5", [among_four, fails("run", **FOUR)]),
    ("packed only among all, O holds all preparers", "T = M in A3 and all preparers in C2, toward s2", [among_four]),
    ("Shift not packed", "the bar on a packed Shift alone (A3)", [packed_shift]),
    ("approval for Top", "the round of approval for Top alone (A3)", [no_round]),
    ("Band not packed", "the bar on a packed Band (A3)", [band(dict(packs=("top", "fetch", "band"))), band(dict(LOW, packs=("top", "fetch", "low", "band")))]),
    ("packed key among all", "N = M for a packed key generation (A9)", [trits((5, 1, 2), dict(M=4))]),
    ("name covers all sharings", "B3, the name alone", [side_by_side, named_again, named_twice]),
    ("marks on all sharings, erasure of all sharings, a close erases all sharings", "B14 and C14", [side_by_side, spent_again(0)]),
    ("marks on all sharings, erasure of all sharings, name covers all sharings", "B14 and the name in B3, toward two releases", [named_again, named_twice]),
    ("marks on all sharings, a close erases all sharings, name covers all sharings", "B14 but for erase, C14 and the name in B3, toward two releases", [named_again, named_twice]),
    ("marks on all sharings, erasure of all sharings, a close erases all sharings, name covers all sharings", "B14, C14 and the name in B3, toward a second release from a batch that names K after the first", [spent_again(0), spent_again(1), back]),
]
