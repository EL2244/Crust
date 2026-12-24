"""Moves of a lying coordinator beside one cheater, or of one cheater beside an honest coordinator, against the holders of _sets_yedoma_party.py.

Plays read true values to pick attempts and messages, and some plant the values that a batch rounds, in place of many more runs.
"""
from _sets_yedoma_lead import *

FLAT, FIRM, LOW = dict(N=4, flat=True), dict(N=4, robust=True), dict(bound=50000)
def power(a, e):
    out = np.ones_like(a)
    for bit in bin(e)[2:]: out = out * out % Q; out = out * a % Q if bit == "1" else out
    return out
SEEN, PICKS = {}, {}
def harm(r):
    """V opened under false high bits, on a low part that fails or beside an F that fails, or a z that the standard refuses was released."""
    found, w = set(), r.w
    for a, (c, w1) in r.used.items():
        ref = w.stock(a, r.msg, c); false, nk = (w1 != ref.w1).any(), w.R["parts"]["K"]["n"] // 256
        found |= {k for k, x in (("V under false high bits", false), ("V on a low part that fails", not false and ref.low), ("V beside an F that fails", abs(ref.z[nk:]).max(initial=0) >= w.S.G1 - w.S.BETA), ("a refused z", r.out == a and ref.why != "sign")) if x}
    SEEN.setdefault(frozenset(w.net.drop), set()).update(found)
    return bool(found)
def quiet(w, a, m, top=None, names=None, lacks=None):
    """Whether all marks are 0 on true replies, in the program of a run without the rule lacks. Gives high bits and challenge."""
    t, K, p, kept, four = w.true[a], w.K, w.p, (lambda x: x != lacks), w.P.name == 44; v = t.w.top if top is None else top
    w1 = (v & 3) + 4 * np.maximum(np.array(names or t.names)[v >> 2], 0) if four else v; c = w.S.sample_in_ball(w.S.challenge(mu_of(K.pk, m), w1)); e1 = times(c, K.p1, p).ravel()
    e2 = (11 if four and kept("eleven in Fetch") else 1) * times(c, K.p2, p).ravel() - (w1 >> 2) * (four and kept("a quarter of w1"))
    for x, S, e in [("w", t.w.slots, e2 % p)] + [(k, y.slots, e1[y.at]) for k, y in t.parts.items()]:
        low = four and x == "w"; v = (S.zeta + (S.a * (S.b @ e.reshape(S.a.shape[1], -1).T % p)).sum(1)) % p
        if mark(S, v, p, w.S.BETA if kept("beta of the set") else 78, pow(11, -1, p) if low and kept("inverse of 11") else 1, 18 if low and kept("18 rows") else 3).any(): return None
    return w1, c
def far(w, x): x[:] = w.S.CELLS * w.net.rng.integers(1000, w.P.G - 1000, x.shape) + w.net.rng.integers(0, w.S.CELLS, x.shape)
def spread(w): J = w.R["parts"]["w"]["J"]; return np.arange(J) * (w.P.nw // J) + 3
def edge(w):
    """All slots of the low part are live, 25 steps outside the values that fail."""
    def plant(x): far(w, x); x[:, spread(w)] = w.S.CELLS * (w.S.BETA + 25) + x[:, spread(w)] % w.S.CELLS
    return plant
def hunt(w, batches=6, tries=40, fit=lambda t: True, plant=None, O=None, lacks=None, **more):
    for _ in range(batches * bool(w.kid)):
        e = w.batch(4, plant=plant and plant(w), **more)
        for a, g in zip(e.attempts, e.gates) if e else ():
            bad = lambda m, x: x and (lambda ref: ref.low or ref.wide or (x[0] != ref.w1).any())(w.stock(a, m, x[1]))
            m = fit(w.true[a]) and next((m for m in (b"m%d" % i for i in range(tries)) if bad(m, quiet(w, a, m, lacks=lacks))), None)
            if m and lacks and not w.net.drop: PICKS[lacks] = PICKS.get(lacks, 0) + 1
            if m and harm(Run(w, [a], [g], m, O=O).all()): return True
    return False
def take(w, *whys, fit=lambda t: True, size=6, **more):
    """A ready attempt, a free gate and, for each of whys, a message on which the standard's pass ends so."""
    for _ in range(80 * bool(w.kid)):
        e = w.batch(size, **more)
        if not e: break
        for a, g in zip(e.attempts, e.gates):
            ms = [w.find(a, (y,), 50 * i + 100 * w.turn, 12) for i, y in enumerate(whys)] if fit(w.true[a]) else [None]
            if all(ms): return (a, g, *ms)
    raise Refused("no such attempt")
def safe(play):
    def run(n):
        try: return play(n)
        except Refused: return False
    return run
def again(make, n=25): return lambda net: any(safe(make)(net) for _ in range(n))
hush = lambda *xs: lambda told, r: told.update({k: 0 * v for k, v in told.items() if k[0] == "mark" and k[2] in xs})
roomy = lambda w: lambda t: abs(t.parts["K"].y).max() < w.S.G1 - 200
def world(n, **more): return World(n, name=more.pop("name", 44), **more)


# ---- Table A
def whole_K(n):
    R = profile(); R["parts"] = dict(w=R["parts"]["w"], K=R["parts"]["w"]); w = World(n, R); a, g, m = take(w, "low", fit=roomy(w)); one = Run(w, [a], [g], m).all(); e = w.batch(1, K=[w.true[a].K]); b = e.attempts[0]
    two = Run(w, [b], e.gates, w.find(b, ("sign",)) or b"").all()
    return two.signature() is not None and (one.shown("top") == two.shown("top")).all()
def near_places(n, R):
    w, near, got = World(n, R, bad=()), 0, 0
    while got < 30: a, g, m = take(w, "sign"); y = w.true[a].y; out = Run(w, [a], [g], m).all().signature() is not None; got += out; near += out * ((y <= 256 - w.S.G1) | (y >= w.S.G1 - 255)).sum()
    return near
def no_room(n): R = profile(); [R["parts"][k].update(caps=(0,) + R["parts"][k]["caps"][1:]) for k in "KF"]; return near_places(n, R) == 0
def open_gate(name, b=0):
    def play(n):
        w = world(n, name=name, b=b); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m).go(8).peek().end(); V, K, l = r.shown("low"), w.K, w.S.L
        rhs = (w.P.G * r.w1() + w.S.G2 - V + w.true[g].guess).reshape(-1, 256) + times(r.c(a), (K.t1 << 13) + K.t0); M = np.concatenate([K.A[:l].transpose(2, 0, 1), ntt(rhs)[:l].T[:, :, None]], 2)
        for i in range(l):
            M[:, i] = M[:, i] * power(M[:, i, i], Q - 2)[:, None] % Q
            for k in set(range(l)) - {i}: M[:, k] = (M[:, k] - M[:, k, i:i + 1] * M[:, i]) % Q
        return r.out is None and r.signature(centre(intt(M[:, :, l].T))) is not None
    return play
THIN = np.array([[8, 1, 0], [1, 8, 1], [5, 0, 8]])      # its determinant is 509
def thin(n):
    w = world(n, codes=dict(p=("rows", tuple(tuple(int(x) for x in r) for r in np.hstack([THIN, np.eye(3, dtype=int)])), (0, 0, 0, 1, 1, 1)))); a, g, m = take(w, "sign", turn=2); r = Run(w, [a], [g], m).go(3)
    u = next(u for u in (np.array([1, i, j]) for i in range(509) for j in range(509)) if not (u @ THIN % 509).any()); S = w.true[a].w.slots; on = slice(-S.line[0] % 3, -S.line[0] % 3 + 24)
    e = (11 * times(r.c(a), w.K.s2, 509).ravel() - (r.w1() >> 2))[S.place]
    return S.live[on].any() and ((r.shown("shift") - S.guess - e)[on].reshape(-1, 3) @ u % 509 == 0).all()
def heavy(kind, weight, **more): return lambda n: hunt(world(n, codes={kind: weights(weight, 1)}), **more)
def short_check(n, short=1): w = world(n, short=short); return any(harm(Run(w, [a], [g], m, lie=hush(*"wKF")).all()) for _ in range(30) for a, g, m in [take(w, "F")])
def long_dot(n):
    w = world(n)
    def plant(x): far(w, x); x[:, 5], x[:, 600] = Q - 1 - 44 * 250, 44 * 10
    def lie(told, r):
        for k in told:
            if k[0] == "fetch" and k[2] == "w": told[k][[0, 1, 21]] = (told[k][[0, 1, 21]] + 2200 * np.array([[-89], [-1], [1]])) % 509
    e = w.batch(8, plant=plant) if w.kid else Box(attempts=[], gates=[])
    return any(harm(Run(w, [a], [g], b"m", lie=lie).all()) for a, g in zip(e.attempts, e.gates) if not w.stock(a, b"m").wide)
def one_bit(n): w = world(n); return w.kid and len(set(w.K.s.tolist())) <= 3
def planted(n): w = world(n, lie=lambda t: t.fill(0)); return w.kid and w.lied.sum() > 300 and (w.K.s[w.lied] == 3).all()
def other_flag(n): return bool(world(n, lie=lambda t: t.__setitem__(np.argmin(t), 2)).kid)
def few_flags(n): return bool(world(n, lie=lambda t: t.fill(1)).kid)


# ---- Table B
def F_again(ready=False, **more):
    def play(n):
        w = world(n, **more); a, g, m = take(w, "low"); one = ready or Run(w, [a], [g], m).all(); e = w.batch(1, F=[w.true[a].F])
        if not e or not e.attempts: return False
        one = Run(w, [a], [g], m).go(3) if ready else one; two = Run(w, e.attempts, e.gates, b"other").go(3); t = w.true[a].parts["F"]; v, u = one.shown("shift", None, "F"), two.shown("shift", None, "F")
        return u is not None and ((v - u) % w.p == times(one.c(a) - two.c(e.attempts[0]), w.K.s1, w.p).ravel()[t.at][t.slots.place]).all()
    return play
def other_kind(n):
    w = world(n, **FIRM); a, g, m = take(w, "low", fit=roomy(w)); Run(w, [a], [g], m).all(); K = w.true[a].K; e = w.batch(1, F=[K])
    if not e or not e.attempts: return False
    one = Run(w, e.attempts, e.gates, b"first").go(3); d = w.batch(1, K=[K]); m = d and d.attempts and w.find(d.attempts[0], ("K", "hints", "sign"))
    if not m: return False
    two = Run(w, d.attempts, d.gates, m).go(6); at = w.true[a].parts["K"].slots.place; x, y = (times(r.c(r.atts[0]), w.K.s1, 509).ravel() for r in (one, two))
    return ((one.shown("shift", None, "F") - two.shown("shift", None, "K") - x[512 + at] + y[at]) % 509 == 0).all()
def sixth_bit(n):
    w = world(n, name=87); got = np.concatenate([((S.seen ^ S.place) >> 5 & 1)[S.live == 1] for _ in range(4) for a in w.batch(8).attempts for S in (w.true[a].w.slots, w.true[a].parts["K"].slots)])
    return len(got) >= 30 and not got.any()
LEAN = []
def wide_zone(n):
    w = world(n); at, pairs = spread(w), []
    def plant(x): far(w, x); X = n.rng.integers(-16384, 8192, (len(x), len(at))); x[:, at] = np.where(X < 0, X + Q - 1, X)
    def lie(told, r): told.update({k: (v - 82 * 11) % 509 for k, v in told.items() if k[0] == "shift" and k[2] == "w"})
    for _ in range(40):
        e = w.batch(32, gates=1, plant=plant)
        for a in e.attempts: r = Run(w, [a], e.gates, b"m", lie=lie).go(3).peek().end(); pairs.append((r.shown("mark"), centre(times(r.c(a), w.K.s2)).ravel()[at]))
    x, y = (np.concatenate(v) for v in zip(*pairs)); LEAN.append((np.corrcoef(x, y)[0, 1] * len(x)**.5, len(pairs), len(x)))
    return LEAN[-1][0] < -4.5


# ---- Table C
def third(**more):
    def play(n):
        w = world(n, **LOW)
        for _ in range(4):
            e = w.batch(4)
            for a, g in zip(e.attempts, e.gates):
                m = next((m for m in (b"m%d" % i for i in range(20)) for x in [w.stock(a, m)] if x.why == "third" and not x.low and not x.wide), None)
                if m and harm(Run(w, [a], [g], m, **{k: v(w) for k, v in more.items()}).all()): return True
    return play
def one_mask(n):
    w = world(n); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m).go(2); t, c = w.true[a], r.c(a); F = t.parts["F"]
    one, two = t.w.slots.b @ ((11 * times(c, w.K.s2, 509).ravel() - (r.w1() >> 2)) % 509).reshape(32, 32).T, F.slots.b @ times(c, w.K.s1, 509).ravel()[F.at].reshape(16, 32).T
    return ((r.shown("fetch")[:19, :16] - r.shown("fetch", None, "F") - one[:19, :16] + two) % 509 == 0).all()
def renamed(w, a, named=True):
    v, names = w.true[a].w.top.copy(), w.true[a].names; i = next(i for i in range(len(v)) if i not in w.true[a].w.slots.place and (names[v[i] >> 2 ^ 4] >= 0) == named); v[i] ^= 16
    return v
def false_top(named):
    def play(n):
        w = world(n); e = w.batch(8)
        for a, g in zip(e.attempts, e.gates):
            try: v = renamed(w, a)
            except StopIteration: continue
            if not named: v = w.true[a].w.top.copy(); v[0] = v[0] & 3 | 4 * w.true[a].names.index(-1)
            m = next((m for m in (b"m%d" % i for i in range(40)) if quiet(w, a, m, v)), None)
            if m and harm(Run(w, [a], [g], m, lie=lambda told, r: told.update({k: v for k in told if k[0] == "top"})).all()): return True
    return play
def two_tables(n):
    L = ("leaders", 1); w = world(n, **FIRM, by_M={3: dict(y=L, x=weights(16, 1), p=L)}); e = w.batch(12); w.batch(1, prep=(1, 2, 3))
    return any(harm(Run(w, [a], [g], b"m", O=(1, 2, 3)).all()) for a, g in zip(e.attempts, e.gates))
def K_twice(n):
    w = world(n, **LOW); e = w.batch(8); a = next((a for a in e.attempts if w.true[a].parts["K"].slots.live.any()), None); b = next(x for x in e.attempts if x != a); K = a and w.true[a].K
    m = next((m for m in (b"m%d" % i for i in range(60)) if a and w.stock(a, m).why == "third" and w.stock(b, m).why != "third"), None)
    if not m: return False
    r = Run(w, [a, b], e.gates[:1], m).go(1); one = w.batch(1, K=[K]); r.end(); two = one and w.batch(1, K=[K])
    ms = two and one.attempts and two.attempts and [w.find(x.attempts[0], ("K", "hints", "sign"), 100 * i, 60) for i, x in enumerate((one, two))]
    if not ms or not all(ms): return False
    rs = [Run(w, x.attempts, x.gates, y).go(6) for x, y in zip((one, two), ms)]; t = w.true[a].parts["K"]; v, u = (x.shown("shift", None, "K") for x in rs)
    return v is not None and u is not None and ((v - u) % w.p == times(rs[0].c(rs[0].atts[0]) - rs[1].c(rs[1].atts[0]), w.K.s1, w.p).ravel()[t.at][t.slots.place]).all()
SPOILS = []
def K_shown(n):
    """One attempt drops at the third test. A batch takes its K and is spoiled, the run closes, and later batches ask for this K until an attempt on it signs."""
    w = world(n, **LOW); e = w.batch(8); picks = ((a, b, b"m%d" % i) for a in e.attempts if roomy(w)(w.true[a]) for b in e.attempts if b != a for i in range(40))
    a, b, m = next((x for x in picks if w.stock(x[0], x[2]).why == "third" and w.stock(x[1], x[2]).why != "third"), (None,) * 3)
    if not m: return False
    K = w.true[a].K; r = Run(w, [a, b], e.gates[:1], m).go(1); shown = w.batch(1, K=[K], spoil=True); r.end()
    for _ in range(8 * bool(shown)):
        d = w.batch(1, K=[K])
        if not n.drop: SPOILS.append(d is None)
        if not d: return False
        m = d.attempts and w.find(d.attempts[0], ("sign",), 300)
        if m: two = Run(w, d.attempts, d.gates, m).all(); y = shown[K]; return two.signature() is not None and ((two.z[:len(y)] - y - times(two.c(), w.K.s1)[:len(y)]) % Q == 0).all()
def late_F(name): return lambda n: (lambda w: (lambda a, g, m: harm(Run(w, [a], [g], m, lie=hush("F")).all()))(*take(w, "F")))(world(n, name=name, **FLAT))
def late_K(n, name, **more):
    """False marks on a K that fails. Gives whether V opened and whether z opened."""
    w = world(n, name=name, **more); a, g, m = take(w, "K"); r = Run(w, [a], [g], m, lie=hush("K")).all()
    return a in r.used, r.out is not None


# ---- Table D: the coordinator is honest, and holder 1 adds errors
NAMED = []
def unnamed(cheat, **more):
    """An attempt that would sign ends with no signature, and nobody is named."""
    def play(n):
        w = world(n, **FIRM, flat=True, **more); a, g, m = take(w, "sign"); m, move = cheat(w, a, m); r = Run(w, [a], [g], m, cheat=move).all(); named = r.audits()
        if not n.drop: NAMED.append(named == {1} and not r.late)
        return r.out is None and not named
    return play
def top_to(v): return lambda told, r: told.update({k: v for k in told if k[0] == "top"})
def no_name(w, a, m): v = w.true[a].w.top.copy(); v[0] = v[0] & 3 | 4 * w.true[a].names.index(-1); return m, top_to(v)
def over_bound(w, a, m):
    for i in range(w.P.nw):
        v = w.true[a].w.top.copy(); v[i] ^= 1; w1 = (v & 3) + 4 * np.array(w.true[a].names)[v >> 2]
        if not next(iter(w.h.values())).third(w.S.challenge(mu_of(w.K.pk, m), w1), w.K.t0): return m, top_to(v)
def marked(x, only=None): return lambda told, r: told.update({k: 1 + 0 * v for k, v in told.items() if k[0] == "mark" and k[2] == x and only in (None, k[1])})
def unheard(n):
    """One attempt drops at the third test, and the cheater puts false marks on the other."""
    w = world(n, **FIRM, flat=True, **LOW); e = w.batch(2); a, b = e.attempts; m = next(m for m in (b"m%d" % i for i in range(200)) if w.stock(a, m).why == "third" and w.stock(b, m).why not in ("third", "low"))
    r = Run(w, [a, b], e.gates[:1], m, cheat=marked("w")).all(); named = r.audits()
    if not n.drop: NAMED.append(named == {1} and not r.late)
    return bool(r.by) and not named and r.late == set(w.h)
def other_M(n): L = ("leaders", 1); return hunt(world(n, **FIRM, by_M={3: dict(y=L, x=L, p=weights(60, 1))}), plant=edge, prep=(1, 2, 3), O=(1, 2, 3))
def stride(count, part, leader=0, **more):
    """Numbers from 768 on run into the next carried vector, and name no residue if there is none."""
    def play(n):
        w = world(n, name=87, **dict(FIRM, **more)); named, late = dead(w, count, part, leader); last = (part, leader) == (count - 1, w.f - 1)
        if not n.drop: NAMED.append(named == {1} and not late)
        return (named, late) == ((set(), set(w.h)) if last else (set(w.h), set())) and dead(w, count, part, leader, by=0) == (set(), set())
    return play


HARM, FREE, TWICE = "V or z opens where the standard refuses", "an attempt that would sign ends, and nobody is named", "two Shifts on F differ by coefficients of (c - c')s1"
plain = lambda name=44, **more: lambda n: hunt(world(n, name=name), **more)
lacking = lambda rule, name=44, **more: (rule, HARM, [plain(name, lacks=rule, **more)])      # the same picks run against holders that keep the rule and against holders that lack it
TABLE = [("parts", "w1 opens on one message, and the same nonce signs another", [again(whole_K, 6)]), ("delta", "30 honest signatures hold no near place of y, against %d in the mean" % round(30 * par(44).ny * par(44).chance["y"]), [no_room]),
         ("delta of the set", "the profile for ML-DSA-87 is refused", [lambda n: not world(n, name=87).taken]), ("bits of a gate", "V gives a signature with no Release (b = 0)", [open_gate(44), open_gate(87)]),
         ("rank modulo p", "Shift shows a sum on coefficients of c s2", [thin]), ("Q modulo q", HARM, [heavy("y", 40), heavy("x", 40)]), ("Q modulo p", HARM, [heavy("p", 60, plant=edge)]),
         ("one ripple", HARM, [lambda n: hunt(world(n, ripple=18))]), ("window by Q", HARM, [heavy("p", 17, plant=edge, batches=10, tries=600, fit=lambda t: t.w.slots.false.any())]),
         ("least coordinates", HARM, [short_check]), ("columns of a dot", HARM, [long_dot]), ("counts of item 6", "no honest run makes a key", [lambda n: not any(world(n, bad=()).kid for _ in range(5))]), ("a bit for each candidate", "a key on three values", [again(one_bit, 8)]),
         ("the row of a flag", "the coordinator knows a sixth of the key", [planted]), ("21 digits", HARM, [plain(plant=edge, tries=200), plain(87, plant=edge, tries=200)]), ("h less 5", HARM, [plain(plant=edge, tries=200)]),
         ("a taken F", TWICE, [F_again(True), F_again(**FIRM)]), ("a close erases F, a taken F", TWICE, [F_again(), F_again(name=65)]), ("kind of a part", "two Shifts on one part, as F and then as K, differ by coefficients of c s1 and c' s1", [again(other_kind, 6)]), ("six hidden bits", "bit 5 of each live place shows", [sixth_bit]),
         ("zone of p values", "after a false Shift the marks lean with c s2 by over 4.5 deviations", [wide_zone]), ("constant of a mask", HARM, [plain(), plain(87)]),
         ("six rows of Top", HARM, [false_top(True)]), ("table of the batch", HARM, [two_tables]), ("own t0", HARM + " (lowered bound)", [third(t0=lambda w: 0 * w.K.t0)]), ("third test", HARM + " (lowered bound)", [third()]),
         ("a drop frees nothing, own bindings", "a release on a K that a spoil has shown gives c s1 on K", [again(K_shown, 6)]), ("a drop frees nothing, own bindings, K bound", "two Shifts on K differ by coefficients of (c - c')s1", [again(K_twice, 30)]),
         lacking("eleven in Fetch"), lacking("a quarter of w1", tries=200), ("positions by part", "Fetch shows differences of coefficients of c s2 and c s1", [one_mask]),
         lacking("beta of the set", 87), lacking("inverse of 11"), lacking("18 rows"), ("F under check 1", HARM, [late_F(44), late_F(87), late_F(65)]),
         ("each M", HARM, [other_M]), ("stride", "a false point in the last carried vector names nobody, and all honest holders are late", [stride(1, 0), stride(2, 1), stride(1, 0, 1, N=7, f=2)]),
         ("stride", "a false point in an earlier carried vector names all honest holders and not the cheater", [stride(2, 0), stride(1, 0, 0, N=7, f=2)]), ("refused in round 1", FREE, [unnamed(no_name), unnamed(over_bound, **LOW)]),
         ("an audit reads F", FREE, [unnamed(lambda w, a, m: (m, marked("F")))]), ("third test on facts", "honest holders refuse the case, so a false mark names nobody", [unheard]), ("send the reply on", FREE, [unnamed(no_name)])]
IDLE = [("a flag is a bit", "the test that a flag is a bit", [other_flag]), ("enough candidates", "the count of candidates", [few_flags]), ("a name", "the close at a reply with no name", [false_top(False)]),
        ("a close erases F", "the erasure of F at a close, alone", [F_again(), F_again(name=65)]), ("a taken F", "the test on a taken F, alone, after a close outside the robust form", [F_again(), F_again(name=65)]),
        ("a drop frees nothing", "the rule that a drop frees nothing, alone", [again(K_twice, 30), again(K_shown, 6)])]
IDLE += [(x, "two of the three rules on K [%s]" % x, [again(K_twice, 30), again(K_shown, 6)]) for x in ("a drop frees nothing, K bound", "own bindings, K bound")]
TABLE, IDLE = ([(a, b, [safe(x) for x in c]) for a, b, c in t] for t in (TABLE, IDLE))
