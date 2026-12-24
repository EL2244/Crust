"""Plays on runs, checks, audits, openings and accounts (Tables C and D of proofs/exact-no-clock.md). A play gives True if its move worked."""
from _names_noclock_plays import *

ok55 = lambda w: lambda a, m: w.stock(a, m, 55).why == "sign"
top = lambda w, j, r, **q: w.say(j, "ask", chain=r.name, r=1, **q)
zero_marks = lambda e: {x: 0 * v if x[0] == "mark" else v for x, v in e.items()}
shut = lambda r, who: [r.say(j, "reply", chain=r.name, r=99, values={}) for j in who]      # a malformed reply closes the run
def opens(w, r, a, gate, m, i=0): V = bare(r, "opening", i, what="low"); return V is not None and (V == (low_of(w, a, m)[0] + gate_of(w, gate)) % Q).all()
def moved(w, T, v1, v2, c, s): return c.any() and ((v1 - v2).ravel() % p == ((T.a @ times(c, s, p).reshape(T.a.shape[1], -1)) * T.b).sum(1) % p).all()
def passed(r, n, i=0): C = folded(r, n, ("run", r.name, i)); return passes(C, ends_(C))

def split(net):      # two honest holders hold two requests
    w = World(net); a, gate, m = w.fit(None, gates=1); one, two = run(w, (a,), (gate,), m, (1, 2), (2,)), run(w, (a,), (gate,), b"other", (3,), (3,))
    return (w1_of([{j: top(w, j, r, kk=1)[("top", 0), 0] for j, r in ((1, one), (2, one), (3, two))}]) == w.true(a).w1).all()
@needs
def two_forms(net):      # one honest holder approves, and answers on one slot and on two
    w = World(net); a, gate, m = w.fit(None, gates=1, k=2, at=0); r = run(w, (a,), (gate,), m, (1, 2), (2,)); A = (slot(0, 0), slot(0, 1)); x = r.c.now[0]
    m0, m01 = top(w, 2, r, kk=1)[x.name, 0], top(w, 2, r, kk=2)[x.name, 0]; true = pump(rounds(s := NP(NEv(w.keys, 0), 2, 0, r.c.d.tr, Drop(net)), r.c.d), s).all[1, x.name]
    at2 = [mix(B, {A[t]: true.terms(t)[0], 1: w.h[1].ch[r.name].now[0].terms(t)[0]}, 2) for t in (0, 1)]
    return (m01 ^ EM[2 ^ A[1], m0] == EM[lag(0, 2, A[0], A) ^ 2 ^ A[1], at2[0]] ^ EM[lag(0, 2, A[1], A), at2[1]]).all()
def three_forms(net):      # among seven one honest holder approves, and five of its answers on one, two and three slots read three points and two masks
    w = World(net, 7, 2, (1, 2)); a, gate, m = w.fit(None, gates=1, k=3, at=0); r = run(w, (a,), (gate,), m, (1, 2, 3), (3,)); A, M, v = [slot(0, t) for t in range(3)], [], []
    for kk, b in ((1, 0), (1, 1), (2, 0), (2, 1), (3, 0)):
        S, zero = bundles(3, kk)[b], 1
        for t in S: zero = smul(0, zero, 3 ^ A[t])
        M.append(np.array([lag(0, 3, A[t], tuple(A[u] for u in S)) if t in S else 0 for t in range(3)] + [zero * (b == u) for u in (0, 1)], np.uint8)); v.append(top(w, 3, r, kk=kk)[("top", 0), b])
    for i in range(5):      # elimination over the field of 32 elements
        j = next(j for j in range(i, 5) if M[j][i]); M[i], M[j], v[i], v[j] = M[j], M[i], v[j], v[i]; u = sinv(0, int(M[i][i])); M[i], v[i] = EM[u, M[i]], EM[u, v[i]]
        for j in set(range(5)) - {i}: u = M[j][i]; M[j], v[j] = M[j] ^ EM[u, M[i]], v[j] ^ EM[u, v[i]]
    return (w1_of([{j: w.h[j].ch[r.name].now[0].terms(t)[0] for j in (1, 2)} | {3: v[t]} for t in range(3)]) == w.true(a).w1).all()
def own_bundles(net):      # one honest holder approves, and the request names the slots of a position
    w = World(net); a, gate, m = w.fit(None, gates=1, k=2, at=0); r = run(w, (a,), (gate,), m, (1, 2), (2,)); at = (slot(0, 0), slot(0, 1)); m0, m1, m01 = (top(w, 2, r, kk=1, some=(0,), sigma=S)[("top", 0), 0] for S in ((0,), (1,), (0, 1)))
    rho = EM[sinv(0, smul(0, 2 ^ at[0], 2 ^ at[1])), m01 ^ EM[lag(0, 2, at[0], at), m0] ^ EM[lag(0, 2, at[1], at), m1]]
    return (w1_of([{1: w.h[1].ch[r.name].now[0].terms(t)[0], 2: x ^ EM[2 ^ at[t], rho]} for t, x in enumerate((m0, m1))]) == w.true(a).w1).all()
def fewer(net):      # holders 1 and 2 of seven are corrupt, and two honest holders approve
    w = World(net, 7, 2, (1, 2)); a, gate, m = w.fit("sign", gates=1); r = run(w, (a,), (gate,), b"other", (1, 2, 3, 4), (3, 4))
    seen = (w1_of([{j: top(w, j, r, kk=1)[("top", 0), 0] for j in (1, 2, 3, 4)}]) == w.true(a).w1).all(); s, z = signs(w, (a,), (gate,), m, who=(1, 2, 5, 6, 7)); return seen and verifies(w, s, z, m)
def one_mask(net):
    w = World(net); a, b, g, h, m = w.fit(None, None, gates=2); e = [run(w, (x,), (y,), m).go(2) for x, y in ((a, g), (b, h))]
    t = [(w.true(x).w.b @ times(r.c.p.head[0].c, w.g.s2, p).reshape(24, 64).T).ravel() for x, r in zip((a, b), e)]
    return ((e[0].log[1]["fetch", "w", 0] - e[1].log[1]["fetch", "w", 0]).ravel() % p == (t[0] - t[1]) % p).all()
def many_runs(net):      # each run is released after Fetch. Its last slot is empty and reads the places 0, 64, 128 and 192 of each polynomial of c s2, under the mask of the first run
    w = World(net); atts, gates = w.fill(65, 1); A, b, at = [], [], np.arange(0, 256, 64)[:, None] - np.arange(256)
    for a in atts:
        r = run(w, (a,), gates, b"m").go(2); A.append(np.where(at < 0, -1, 1) * r.c.p.head[0].c[at % 256]); b.append(r.log[1]["fetch", "w", 0].reshape(26, 6, 4)[-1]); r.tell("release", chain=r.name)
    A, b = np.concatenate(A[1:] - A[0]), np.concatenate(b[1:] - b[0], 1); return all((centre(solve(A, v, p)[0], p) == s).all() for v, s in zip(b, w.g.s2))
@needs
def old_round(net): w = World(net); a, g, m = w.fit(None, gates=1); r = run(w, (a,), (g,), m); r.step(change=lambda e: {x: 0 * v for x, v in e.items()}); return (top(w, 2, r, kk=1)[("top", 0), 0] != r.got[2][("top", 0), 0]).any()
def carry(w, K_):
    """Batches carry K until an attempt on it has a message with no mark on its low part."""
    while True:
        new = w.fill(1, 1, carry=(K_,))
        if not new: return None
        (b,), (gate,) = new; n = w.find(b, "z") or w.find(b, "sign")
        if n: return b, gate, n
        run(w, (b,), (gate,), w.find(b, "low")).go(4)
def twice_on_K(how):
    """Shift runs on one K for two attempts."""
    def play(net):
        w = World(net); a, x, gate, spare, m = w.fit("z", "low" if how == "close" else "z", gates=2); K_ = w.h[0].items[a].K
        if how == "batch": r = run(w, (a,), (gate,), m).go(4); b, g, n = carry(w, K_); r.go(2)
        if how == "mark": r = run(w, (a,), (gate,), m).go(); b, g, n = carry(w, K_)
        if how == "wires": r = run(w, (x,), (gate,), m, wires=[K_]).go(6); b, g, n = a, spare, m
        if how == "close":      # a second close of a refusal frees the K that a later attempt holds
            K_ = w.h[0].items[x].K; old = run(w, (x,), (gate,), m).go(); a, g, m = carry(w, K_); r = run(w, (a,), (g,), m); old.tell("release", chain=old.name); old.say(0, "release", chain=old.name); w.h[0].items[K_].state = "free"; b, g, n = carry(w, K_); r.go(6)
        s = run(w, (b,), (g,), n).go(6); return moved(w, w.g.part("K", w.reg[K_]).slots, r.log[5]["shift", "K", 0], s.log[5]["shift", "K", 0], r.c.p.head[0].c - s.c.p.head[0].c, w.g.s1[:3])
    return needs(play)
@needs
def skip(net):      # nobody is asked for rounds 5 to 7, audits show their true replies, and the kept part serves again
    w = World(net); a, gate, m = w.fit("z", gates=1); K_ = w.h[0].items[a].K; r = run(w, (a,), (gate,), m).go(4); r.go(2, send=False); r.step(False, lambda e: {x: v | 1 for x, v in e.items()})
    b, g, n = carry(w, K_); s = run(w, (b,), (g,), n).go(6); v2, A, y, base_ = s.log[5]["shift", "K", 0].ravel(), [], [], ("audit", ((r.name, 0),))
    at, sh = ([i for i, x in enumerate(r.c.p.by[0]) if x.fam == 3 and x.kind == kind][1:] for kind in ("tensor", "plain")); u = {j: pow(j * int(np.prod([j - l for l in (1, 2, 3) if l != j])), -1, p) for j in (1, 2, 3)}
    for t in range(27):
        got = r.tell("check", (1, 2, 3), base=base_, n=10 + t, kind="all"); y.append(sum(u[j] * j * got[j]["points"]["P"][0] for j in got) * pow(sum(u.values()), -1, p) % p); key = ("weights", w.h[1].ch[base_, 10 + t].d.tr.g[0])
        co = [(values(W_, J, None, "w", key, i, 0), values(W_, h, None, "w", key, i, 1)) for i, (J, h) in zip(at, ((17, 24), (15, 16)))]
        A.append(np.concatenate([W_.mul(np.repeat(al, len(be), 0), np.tile(be, (len(al), 1))) for al, be in co] + [values(W_, J, None, "w", key, i) for i, J in zip(sh, (17, 15))]).T)
    x = solve(np.concatenate(A), np.concatenate(y), p)[0]; T = w.g.part("K", w.reg[K_]).slots
    return moved(w, T, x[648:665] + (T.a * x[:408].reshape(17, 24)).sum(1), v2, r.c.p.head[0].c - s.c.p.head[0].c, w.g.s1[:3])
@needs
def only_sent(net):      # all send round 5, nobody gets its reply, and the kept part serves again
    w = World(net); a, gate, m = w.fit("z", gates=1); K_ = w.h[0].items[a].K; r = run(w, (a,), (gate,), m).go(4); r.step(to=(0,)); w.h[0].items[K_].state = "bound"; b, g, n = carry(w, K_); s = run(w, (b,), (g,), n).go(6)
    T = w.g.part("K", w.reg[K_]).slots; t = [(T.b @ times(x.c.p.head[0].c, w.g.s1[:3], p).reshape(24, 32).T).ravel() for x in (r, s)]; return ((r.log[4]["fetch", "K", 0] - s.log[4]["fetch", "K", 0]).ravel() % p == (t[0] - t[1]) % p).all()
def wide(v):      # a value near 2^63 that keeps the row of Shift true, and blanks the table of Mark when it is read as a float
    u = 2**63 + 2**20; u += (v + 2**64 - u) % p
    while min((int(float(u)) + d) % p for d in (-2048, 0, 2048, 4096)) < 393: u += p
    return u
def released(why, change=None, check=lambda r: by_all_(r, 1), omega=55, end=finish, **more):
    """An attempt that the standard refuses is released."""
    def play(net):
        w = World(net, omega=omega); a, gate, spare, m = w.fit(why(w) if callable(why) else why, gates=2, n=20 if callable(why) else None); r = run(w, (a,), (gate,), m, **more)
        r.a, r.gate = a, gate; r.go(change=change); check(r); z, true = end(r), w.stock(a, m); return z is not None and true.why != "sign" and (centre(z.reshape(5, 256)) == true.z).all()
    return needs(play)
widened = lambda e: {x: np.array([[wide(int(u))] for u in v.ravel()], np.uint64) if x[0] == "shift" else v for x, v in e.items()}
def unapproved(net): w = World(net); a, gate, m = w.fit("sign", gates=1); r, z = signs(w, (a,), (gate,), m, approve=()); return verifies(w, r, z, m)
@needs
def other_challenge(net):
    w = World(net); a, gate, m = w.fit("sign", gates=1); r = run(w, (a,), (gate,), b"approved"); w1 = w1_of([{j: top(w, j, r, kk=1)[("top", 0), 0] for j in w.all}])
    r.step(ct=challenge(message_rep(w.g.pub.pk, m), w1)); r.go(); by_all_(r, 1); return verifies(w, r, finish(r), m)
def twice_on_w(how):
    def play(net):
        w = World(net); a, g, h, m = w.fit(None, gates=2)
        if how == "named": r = run(w, (a, a), (g, h), m); r.step(change=lambda e: e | {("top", 1): 0 * e["top", 1]}); r.go(2); v, c = [r.log[2]["shift", "w", i] for i in (0, 1)], [r.c.p.head[i].c for i in (0, 1)]
        else:
            r = run(w, (a,), (g,), m).go(3); how == "closed" and shut(r, w.good); s = run(w, (a,), (h,), b"other").go(3); v, c = [x.log[2]["shift", "w", 0] for x in (r, s)], [x.c.p.head[0].c for x in (r, s)]
        return moved(w, w.true(a).w, *v, c[0] - c[1], w.g.s2)
    return needs(play)
@needs
def many_named(net):      # each run names its attempt twice and is released after Shift. The last slot is empty and reads the first coefficient of c s2
    w = World(net); atts, gates = w.fill(256, 2); A, b, at = [], [], -np.arange(256)
    for a in atts:
        r = run(w, (a, a), gates, b"m"); r.step(change=lambda e: e | {("top", 1): 0 * e["top", 1]}); r.go(2); r.tell("release", chain=r.name)
        A.append(np.where(at < 0, -1, 1) * (r.c.p.head[0].c - r.c.p.head[1].c)[at % 256]); b.append(r.log[2]["shift", "w", 0][-1, 0] - r.log[2]["shift", "w", 1][-1, 0])
    return (centre(solve(np.array(A), np.array(b), p)[0], p) == w.g.s2[0]).all()
@needs
def part_as_gate(net):
    w = World(net); a, m = w.fit("sign"); r = run(w, (a,), parts(w)[0][:1], m).go(); by_all_(r, 1); V, u = bare(r, "opening", what="low"), low_of(w, a, m)[0]; return ((V[:768] - V[768:] - u[:768] + u[768:]) % Q == 0).all()
def second_low(gates, order=True):
    """Two attempts of one run reach Low. The second reads the first gate again, or none."""
    def play(net):
        w = World(net, omega=10); a, b, g, h, m = w.fit(ok55(w), ok55(w), gates=2); r = run(w, (a, b), [(g, h)[i] for i in gates], m).go()
        if gates: by_all_(r, 1); one = bare(r, "opening", what="low"); order and accept(r, "low", one); by_all_(r, 1, ("run", r.name, 1))
        else: by_all_(r, 1)
        i = bool(gates); V, u = bare(r, "opening", int(i), what="low"), low_of(w, (a, b)[i], m)[0]
        return (V == u).all() or i and (V == (u + gate_of(w, g)) % Q).all() and (one == (low_of(w, a, m)[0] + gate_of(w, g)) % Q).all()
    return needs(play)
def one_gate(how):
    """Low opens in two runs under one gate."""
    def play(net):
        w = World(net); x, a, b, gate, m = w.fit("low", "sign", "sign", gates=1); late = (1, 3, 4)
        if how == "locked": r, s = run(w, (a,), (gate,), m), run(w, (b,), (gate,), m)
        if how == "early": r = run(w, (x, a), (gate,), m).go(4); s = run(w, (b,), (gate,), m)
        if how == "again": old = run(w, (x,), (gate,), m).go(); r = run(w, (a,), (gate,), m); old.tell("release", chain=old.name); s = run(w, (b,), (gate,), m)
        if how == "dropped": r = run(w, (a,), (gate,), m); r.tell("discard", items=(gate,)); s = run(w, (b,), (gate,), m)
        if how in ("locked", "early", "again", "dropped"): i = int(how == "early"); return passed(r.go(), 1, i) and passed(s.go(), 1) and opens(w, r, a, gate, m, i) and opens(w, s, b, gate, m)
        r = run(w, (a,), (gate,), m).go()
        if how == "unmarked": by_all_(r, 1, to=(2,)); shut(r, (3, 4)); s = run(w, (b,), (gate,), m, late)
        if how == "echoed": C = folded(r, 1); passes(C, ends_(C), (2,)); shut(r, (3, 4)); s = run(w, (b,), (gate,), m, late)
        if how == "closed": shut(r, (3, 4)); s = run(w, (b,), (gate,), m, late); by_all_(r, 1, to=(2,))
        if how == "levels": C = folded(r, 1, upto=1); shut(r, (3, 4)); s = run(w, (b,), (gate,), m, late); C.step(); passes(C, ends_(C), (2,))
        return opens(w, r, a, gate, m) and passed(s.go(), 1) and opens(w, s, b, gate, m)
    return needs(play)
@needs
def other_slot(net):      # the first gate that the run names lies in slot 2 and the attempt in slot 1
    w = World(net); a, g, h, m = w.fit(lambda a, m: w.stock(a, m).why == "sign" and w.h[0].items[a].slot == 0, gates=2, k=2, n=10); r = run(w, (a,), (h, g), m).go(); by_all_(r, 1); pts = r.tell("opening", run=r.name, i=0, what="low"); e = w.h[1].ch[r.name].end[0]
    return ((2 * (e.low - e.m) + e.m - 2 * (pts[2] - pts[1])) % Q == (2 * low_of(w, a, m)[0] + gate_of(w, h)) % Q).all()
@needs
def crossed(net):      # two attempts in two slots, and the request names the gate of the second slot first
    w = World(net); at = lambda t, why: lambda a, m: why in (None, w.stock(a, m).why) and w.h[0].items[a].slot == t
    a, b, g, h, m = w.fit(at(0, "sign"), at(1, None), gates=2, k=2, n=10); r = run(w, (a, b), (h, g), m).go(); by_all_(r, 1); pts = r.tell("opening", run=r.name, i=0, what="low"); e = w.h[1].ch[r.name].end[0]
    return ((2 * (e.low - e.m) + e.m - 2 * (pts[2] - pts[1])) % Q == (2 * low_of(w, a, m)[0] + gate_of(w, h)) % Q).all()
def low_shows(why, change, then):
    """Low opens on an attempt that fails on its low part."""
    def play(net): w = World(net); a, gate, m = w.fit(why, gates=1); r = run(w, (a,), (gate,), m).go(change=change); then(r); return opens(w, r, a, gate, m)
    return needs(play)
def audited(r): C = folded(r, 1, ("audit", ((r.name, 0),))); got = ends_(C); C.tell("tagged", check=C.name, kind="ends", got={}); [C.say(j, "tagged", check=C.name, kind="ends", got=toward(j, got)) for j in r.w.all]; r.w.h[1].ch[r.name].passed.add(0)
def mirror(r):      # each holder gets its own values and tags back
    got = r.tell("check", base=("run", r.name, 0), n=1, kind="all"); [r.say(j, "tagged", check=(("run", r.name, 0), 1), kind="all", got={l: (got[j]["points"], got[j]["tags"][l]) for l in got if l != j}) for j in got]
def late_pass(r): C = folded(r, 1); got = ends_(C); shut(r, r.w.good); passes(C, got)
@needs
def early_test(net):
    w = World(net); a, gate, m = w.fit("low", gates=1); r = run(w, (a,), (gate,), m).go(change=zero_marks); got = r.tell("opened", (1, 2), run=r.name, i=0, what="low", values=np.zeros(1536, np.int64))
    return (mix(F, {j: x["points"]["F"] for j, x in got.items()}, 0) == F.total(F.sc((low_of(w, a, m)[0] + gate_of(w, gate)) % Q, values(F, 1536, None, "chi", got[2]["h"])))).all()
@needs
def nonce(net): w = World(net); a, gate, m = w.fit("sign", gates=1); r = run(w, (a,), (gate,), m).go(); by_all_(r, 1); return (bare(r, "opening", what="y") == w.true(a).y.ravel() % Q).all()
doubt = lambda V, e, w1: np.nonzero(hints(np.maximum(V - 2046, 197), e, w1) ^ hints(np.minimum(V, G - 197), e, w1))[0]
def band(made_up):
    """Band is asked on a made-up reply to Low that no test accepts, or on the true reply after a decided count.
    The move works if the gate opens off the true places in doubt, or at all after a decided count, where V, z and t must give the same values."""
    def play(net):
        w = World(net); a, gate, spare, m = w.fit(lambda a, m: w.stock(a, m).why == "sign" and not banded(w)(a, m), gates=2)      # Low decides the count
        r = run(w, (a,), (gate,), m).go(); by_all_(r, 1); u, e, w1 = low_of(w, a, m); V = true = bare(r, "opening", what="low")
        if made_up: V = np.full(1536, G // 2); at = np.nonzero(e > 300)[0][:300]; V[at] = e[at] + 100
        accept(r, "low", V); got, at = bare(r, "opening", what="band"), doubt(V, e, w1)
        if got is None or not len(at) or (got != gate_of(w, gate)[at]).any(): return False
        if made_up: return len(np.setdiff1d(at, doubt(true, e, w1))) > 0
        low = ((Q - 1) // 2 - w1) * pow(16, -1, Q) - (w.g.mv(bare(r, "sign").reshape(5, 256)) - times(r.c.p.head[0].c, (w.g.t1 << 13) + w.g.pub.t0, Q)).ravel(); return (got == (V - low)[at] % Q).all()
    return needs(play)
@needs
def low_again(net):      # the true reply to Low is accepted and leaves the count undecided, and a made-up reply follows
    w = World(net, omega=38); a, gate, spare, m = w.fit(banded(w, "hints"), gates=2, n=20); r = run(w, (a,), (gate,), m).go(); by_all_(r, 1); true = bare(r, "opening", what="low"); accept(r, "low", true); _, e, w1 = low_of(w, a, m)
    V = np.full(1536, G // 2); at = np.nonzero(e > 300)[0][:300]; V[at] = e[at] + 100; r.tell("opened", run=r.name, i=0, what="low", values=V); got = mix(P, r.tell("opening", w.good, run=r.name, i=0, what="band"), slot(2, 0))
    return len(got) == len(at) and (got == gate_of(w, gate)[at]).all() and len(np.setdiff1d(at, doubt(true, e, w1))) > 0
def folded_band(w):      # the count after Band passes the bound, but not without the places where c t0 is positive
    def want(a, m):
        if not banded(w, "hints")(a, m): return False
        u, e, w1 = low_of(w, a, m); V = u + w.g.part("gate", w.next["gate"] - 2); lo, hi = hints(np.maximum(V - 2046, 197), e, w1), hints(np.minimum(V, G - 197), e, w1); return (lo & hi).sum() + ((lo ^ hi) & (e < 0) & hints(u, e, w1)).sum() <= w.p["omega"]
    return want
def second_form(r):
    V = bare(r, "opening", what="low"); accept(r, "low", V); u = bare(r, "opening", what="band"); e = low_of(r.w, r.a, r.m)[1][r.w.h[1].ch[r.name].end[0].doubt]; accept(r, "band", u - Q * (e > 0)); return bare(r, "sign")
MID = np.full(1536, G // 2)
def false_V(how):
    def end(r):
        got = r.tell("opened", run=r.name, i=0, what="low", values=MID); h, want, w = got[2]["h"], F.total(F.sc(MID, values(F, 1536, None, "chi", got[2]["h"]))), r.w
        for j in w.good:
            on = lambda l: {"F": mix(F, {0: want, j: got[j]["points"]["F"]}, l)}
            r.say(j, "tested", run=r.name, i=0, h=h, got=toward(j, got) if how == "true" else {1: (on(1), w.h[1].tag(1, j, "test", h, on(1)))} if how == "one" else {l: (on(l), b"") for l in w.all} if how == "no tags" else {})
        return bare(r, "sign")
    return released("hints", omega=30, end=end)
@needs
def early_check(net):      # the check by all runs after round 4, and false marks follow
    w = World(net); a, gate, m = w.fit("z", gates=1); r = run(w, (a,), (gate,), m).go(4); by_all_(r, 1); r.go(change=zero_marks); return refused(finish(r))
@needs
def early_audit(net):      # an audit by all runs on the open attempt after round 4, and false marks follow
    w = World(net); a, gate, m = w.fit("z", gates=1); r = run(w, (a,), (gate,), m).go(4); by_all_(r, 1, ("audit", ((r.name, 0),))); r.go(change=zero_marks); return refused(finish(r))
def left_out(r):
    def fake(got): x = {W: mix(RING[W], {j: got[j]["points"][W] for j in (2, 3)}, 1) for W in got[2]["points"]}; return got | {1: dict(points=x, tags=r.w.h[1].tags("all", r.w.h[1].ch[("run", r.name, 0), 1].d.tr.g[0], x))}
    by_all_(r, 1, to=(2, 3), by=(1, 2, 3), change=fake)
def emptied(r):
    def fake(got): x = {W: v[:0] for W, v in got[1]["points"].items()}; return got | {1: dict(points=x, tags=r.w.h[1].tags("all", r.w.h[1].ch[("run", r.name, 0), 1].d.tr.g[0], x))}
    by_all_(r, 1, change=fake)
def copy_all(r):      # each holder gets its own values back from all others, with no tags
    b = ("run", r.name, 0); got = r.tell("check", base=b, n=1, kind="all"); [r.say(j, "tagged", check=(b, 1), kind="all", got={l: (got[j]["points"], b"") for l in got if l != j}) for j in got]
def two_points(r, forged=False):      # the cheater fits its last points to those of each honest holder. forged: it adds a third point on this line, with no tag
    C = folded(r, 1); got = ends_(C); w = r.w
    for j in w.good:
        x = {}
        for a, v in got[1]["points"].items(): W, u = RING[a], got[j]["points"][a]; at = lambda i: mix(W, {1: v[i:i + 1], j: u[i:i + 1]}, 0); x[a] = np.concatenate([v[:2], mix(W, {0: W.mul(at(0), at(1)), j: u[2:]}, 1)])
        l = 2 + (j - 1) % 3; third = {l: ({a: mix(RING[a], {1: v, j: got[j]["points"][a]}, l) for a, v in x.items()}, b"")} if forged else {}
        C.say(j, "tagged", check=C.name, kind="ends", got={1: (x, w.h[1].tag(1, j, "ends", C.c.d.tr.g[-1], x))} | third)
    w.h[1].good(w.h[1].ch[C.name])
@needs
def other_key(net):      # a second dealer copies rho and deals the key 0, and a run under its name reads an attempt of the first key
    w = World(net); x, gate, m = w.fit("low", gates=1); K_ = w.h[0].items[x].K; run(w, (x,), (gate,), m).go(); pub = w.g.plainpub | dict(t0=0 * w.g.pub.t0, pk=pk_encode(w.g.pub.pk[:32], 0 * w.g.t1))
    key = {a: dict(fam=v["fam"], label=None, shape=v["shape"], e=0 * v["e"]) for a, v in w.g.plainkey.items()}; kid = [w.h[j].dealt(dealer=b"other", salt=b"", profile=w.p, setup=w.keys.kid, number=j, key=key, pub=pub) for j in w.h][0]
    for _ in range(40):
        (b,), (g,) = w.fill(1, 1, carry=(K_,)); y = w.true(b).y; v = w.g.mv(y)
        if abs(centre(v - G * high_bits(v))).max() < G2 - BETA and abs(y).max() < G1 - BETA: r, z = signs(w, (b,), (g,), m, kid=kid); return z is not None and (z == y).all()
        r = run(w, (b,), (g,), m); r.tell("release", chain=r.name); r.say(0, "release", chain=r.name)

def shows(w, views):      # two sets of last points under one mask
    got = []
    for pts, c in views:
        L, u = c.p.log["plan", 3], W_.up(N_.at(1))
        for i, (b, z) in enumerate(zip(L.plan, L.coins)): u = W_.mul(u, basis(W_, b, z.tobytes())[L.at[0] // int(np.prod(L.plan[i + 1:], dtype=int)) % b])
        got.append((u, mix(W_, {j: m["points"]["P"][:1] for j, m in pts.items()}, 0), clear(w, c, "last masks")["check"].ends[W_][:1]))
    (u1, x1, t1), (u2, x2, t2) = got; true = W_.sub(W_.mul(u2, t1), W_.mul(u1, t2))
    return true.any() and (W_.sub(W_.mul(u2, x1), W_.mul(u1, x2)) == true).all()
bumped = lambda e: {x: bump(v) for x, v in e.items()}
@needs
def two_views(net, stranger=False, early=False):      # holder 3 gets another reply at the last level. early: it gets the echoes that have left with the request
    w = World(net); a, gate, m = w.fit("sign", gates=1); t = w.twin(1, "twin"); r = run(w, (a,), (gate,), m, (1, 2, 3, 4, t)).go(by=w.all); C = folded(r, 1, upto=99)
    C.go(len(C.c.p.log["plan", 3].plan) - 1, by=w.all); e = C.step(to=(0, 1, 2, 4), by=w.all); one = echoes(C); two = echoes(C, {j: C.say(j, "reply", chain=C.name, r=len(C.log), values=bumped(e)) for j in (3, t)})
    if stranger: two[5] = {j: w.h[1].tag(5, j, "echo", w.h[t].ch[C.name].d.tr.g[-1]) for j in w.all}      # a number with no pair key, which the toy reads as the empty key
    if early: two = echoes(C, C.first) | two
    A, B_ = ends_(C, one | {3: two[3]}, (1, 2)), ends_(C, one | two, (t, 3)); return shows(w, ((A, w.h[2].ch[C.name]), (B_, w.h[3].ch[C.name])))
def again(second, why="sign", release=False, pair=False):
    """A second check by folds on the same chain of weights, with another reply at the last level."""
    def play(net):
        w = World(net, omega=10 if pair else 55); a, b, g, h, m = w.fit(*[ok55(w)] * 2 if pair else (why, None), gates=2); r = run(w, (a, b)[:1 + pair], (g, h)[:1 + pair], m).go(); views = []
        for i, n in enumerate((1, second)):
            C = folded(r, n, ("audit", ((r.name, 0),)) if release else ("run", r.name, i * pair), 1); C.step(change=bumped if i and not pair else None); got = ends_(C); views.append(({j: got[j] for j in (1, 2)}, w.h[2].ch[C.name]))
            if release: C.tell("release", chain=C.name)
            if pair and not i: passes(C, got); accept(r, "low", bare(r, "opening", what="low"))
        return shows(w, views)
    return needs(play)
def inner(which):
    def play(net):
        w = World(net); a, gate, m = w.fit("sign", gates=1, k=2, at=0); r = run(w, (a,), (gate,), m).go(); C = folded(r, 1); got = ends_(C); c = clear(w, C.c)["check"]; at = lambda i, t: mix(W_, {j: got[j]["points"]["P"][i:][:1] for j in (1, 2)}, slot(3, t))
        shown = lambda x, true: true.any() and (x == true).all()
        if which == "last": return shown(at(0, 0), clear(w, C.c, "last masks")["check"].ends[W_][:1])
        if which == "level": t = c.all[1, ("level", 3, 0)].terms(1); return shown(C.log[0]["level", 3, 0][:, 1], val(W_, (0 * t[0],) + t[1:]))
        u, L = W_.up(N_.at(1)), C.c.p.log["plan", 3]
        for b, z in zip(L.plan, L.coins): u = W_.mul(u, basis(W_, 2 * b - 1, z.tobytes())[0])
        return shown(at(-1, 1), W_.mul(u, W_.dot(*(v[1] for v in c.log["first", 3]))))
    return play
@needs
def second_release(net): w = World(net); a, g, m = w.fit("sign", gates=1); r, z = signs(w, (a,), (g,), m); y = bare(r, "sign"); return y is not None and (divided(y.reshape(5, 256) - z, r.c.p.head[0].c) == w.g.s1 % Q).all()

FETCH = lambda r, b=0: [(r.name, 2, ("fetch", "w", 0), 1, b)]
ONE_P = W_.up(N_.at(1))
def checked(net, k=1): w = World(net); a, gate, m = w.fit("sign", gates=1, k=k, at=0); r = run(w, (a,), (gate,), m).go(); return w, r, folded(r, 1)
def factor(w, c, sm, ev, ring="P"):
    """The last right factor of an account, on true values (ev None) or on the points of a corrupt holder."""
    ev = ev or NEv(w.keys, 0, sm["j"], drop=Drop(w.net)); q = Box(**sm); delta(q.j, ev, replay(ev, c.d, ev.drop), q.names, q); return q.Y[ring]
moved_x = lambda sm: sm | dict(x={"P": W_.add(sm["x"]["P"], ONE_P)})
def two_answers(j, l, how):
    """Two summaries for j that differ in x, both answered by l, give a point of the factor that reads c s2."""
    def play(net):
        w, r, C = checked(net); me = w.h[1]; pf = C.say(1, "account", check=C.name, names=FETCH(r)); sm = pf["sm"] if j == 1 else w.h[0].summarize(j, C.c, FETCH(r), [np.zeros(624, np.int64)], pf); two = [sm, moved_x(sm)]; more = [{}, {}]
        if how == "old": old = C.say(2, "account", check=C.name, names=FETCH(r)); tag, more = [old["tags"][l]] * 2, [dict(seal=me.seal(old["sm"]))] * 2
        else: tag = [me.tag(1, l, "account", me.seal(x)) if j == 1 else b"" for x in two]
        if how == "form": x = sm | dict(x={"P": np.concatenate([u["x"]["P"] for u in two])}); d = C.say(l, "summary", sm=x, tag=me.tag(1, l, "account", me.seal(x)))["points"]["P"]; got = [d[:1], d[1:]]
        else: got = [C.say(l, "summary", sm=x, tag=t, **u)["points"]["P"] for x, t, u in zip(two, tag, more)]
        if how == "forged": got = [W_.sub(d, mix(W_, {j: W_.zero(1), 1: me.ev(j).omega(W_, ("van", j, me.seal(x)))}, l)) for d, x in zip(got, two)]
        y, true, cut = mix(W_, {1: factor(w, me.ch[C.name], sm, me.ev(j)), l: W_.sub(got[1], got[0])}, 0), factor(w, C.c, sm, None), int(how == "part")
        return true.any() and (y[:, cut:] == true[:, cut:]).all()
    return needs(play)
@needs
def other_names(net):      # the tag of an honest prover goes with another element
    w, r, C = checked(net, 2); pf = C.say(2, "account", check=C.name, names=FETCH(r)); sm = pf["sm"] | dict(names=FETCH(r, 1)); me = w.h[1]
    d = {l: C.say(l, "summary", sm=sm, tag=pf["tags"][l])["points"]["P"] for l in (1, 3)}; q = Box(**sm); ev = w.h[2].ev(); true = W_.add(delta(2, ev, replay(ev, w.h[2].ch[C.name].d, ev.drop), q.names, q)[W_], q.c["P"])
    return true.any() and (mix(W_, d, 2) == true).all()
def other_view(late):
    """Holders 2 and 3 hold two views and answer under one mask. late: the views part after a refusal, and its audit names a Mark of the next attempt."""
    def play(net):
        w = World(net); x, a, gate, m = w.fit("low", "z", gates=1); t = w.twin(1, "twin"); r = run(w, (x, a)[1 - late:], (gate,), m, (1, 2, 3, 4, t)); A, B_, W = Lead(w, r.name, (1, 2)), Lead(w, r.name, (t, 3)), (W_, K)[late]
        if late: r.go(5, by=w.all); C = folded(r, 1, ("audit", ((r.name, 0),)), 99).go(by=w.all); A.go(send=False); B_.step(False, lambda e: {u: v + 500 for u, v in e.items()}); B_.go(send=False); w.say(1, "ask", chain=r.name, r=7, kk=1)
        else: A.step(False); B_.step(False, lambda e: {u: v + 1 for u, v in e.items()}); [u.go(1).go(send=False) for u in (A, B_)]; C = [folded(u, 1, upto=99).go(send=False) for u in (A, B_)][0]
        sm = C.say(1, "account", check=C.name, names=[(r.name, 7, ("mark", "K", 1), 1, 0)] if late else FETCH(r))["sm"]; one = W.up(PT[W.fam].at(1)); two = [sm, sm | dict(x={W.name: W.add(sm["x"][W.name], one)})]; me = w.h[1]
        d = {l: W.sub(*[C.say(l, "summary", sm=u, tag=me.tag(1, l, "account", me.seal(u)))["points"][W.name] for u in two[::-1]]) for l in (2, 3)}; over = lambda v, l: mult(W, sinv(W.fam, lag(W.fam, l, 0, (0, 1))), v)
        own = {l: factor(w, w.h[u].ch[C.name], sm, w.h[u].ev(), W.name) for l, u in ((2, 1), (3, t))}; true = W.sub(*[factor(w, w.h[l].ch[C.name], sm, None, W.name) for l in (2, 3)])
        return true.any() and (W.sub(*[W.add(over(W.sub(d[l], own[l]), l), own[l]) for l in (2, 3)]) == true).all()
    return needs(play)
KEY = [("key", 0, ("k",), 1, 0)]
@needs
def nine(net):
    w, r, C = checked(net); own = P.at(int(w.h[1].ev().wire(w.g.mine.q1)[0, 0]))
    return [s for s in range(-4, 5) if C.say(2, "account", check=C.name, names=KEY, msgs=[mix(P, {0: P.at(s % Q), 1: own}, 2)])] == [int(w.g.s1[0, 0])]
@needs
def key_row(net):      # a corrupt prover names a row on the key, and the mask hides the answer
    w, r, C = checked(net); pf = C.say(1, "account", check=C.name, names=KEY, msgs=[np.zeros(1, np.int64)]); d = C.say(2, "summary", sm=pf["sm"], tag=pf["tags"][2])["points"]["F"]
    o = values(F, 1, None, "w", ("acct", pf["sm"]["st"]), 0); return (mix(F, {1: F.up(P.at(int(w.h[1].ev().wire(w.g.mine.q1)[0, 0]))), 2: F.mul(d, F.inv(o))}, 0) == F.up(P.at(int(w.g.s1[0, 0]) % Q))).all()

W1, SH, GATE, LOW, Z, HINT, TWO, FAC = ("w1 opened on too few approvals", "two replies to Shift under one mask differed by a coefficient of (c - c')s in each slot", "two low parts opened under one gate, or one under none", "Low opened on an attempt that the standard refuses",
    "z was released on an attempt that the standard refuses", "too many hints were released", "two sets of last points under one mask showed a sum of hidden factors", "answers on accounts showed a factor that reads c s2")
folds_true, negative, closed_pass = lambda r: passed(r, 1), released(folded_band, omega=38, end=second_form), low_shows("low", None, audited)
TABLE = [("digest in zeros", W1, [split]), ("the name of a run reads the message", W1, [split]), ("slots in zeros", "one sum for each pair of elements of w1 opened on too few approvals", [two_forms]), ("slots in zeros", W1 + ", among seven on three slots", [three_forms]), ("bundles by the rule", W1, [own_bundles]), ("f terms", W1 + ", and five of seven signed another message", [fewer]),
    ("digest in masks", "two replies to Fetch differed by coefficients of c s2 and c' s2", [one_mask]), ("digest in masks", "the replies to Fetch in 65 runs gave s2", [many_runs]), ("approval", "a message with no approval was signed", [unapproved]), ("the challenge is formed", "a message with no approval was signed", [other_challenge]),
    ("attempts once", SH, [twice_on_w("named")]), ("attempts once", "such replies in 256 runs gave the first polynomial of s2", [many_named]), ("ready", SH, [twice_on_w("two runs")]), ("K on taking round 5", SH + ", after 27 audits, which give the first reply as one of 24 values for each slot", [skip]), ("K on sending round 5, K on taking round 5", SH, [twice_on_K("mark")]),
    ("the chain is open, K is bound", SH, [twice_on_K("batch")]), ("a batch closes the bound attempt, K is bound", SH, [twice_on_K("batch")]), ("wires from the record, K is bound", SH, [twice_on_K("wires")]), ("a close acts once, a close frees its own items, K is bound", SH, [twice_on_K("close")]),
    ("gates free", GATE, [one_gate("locked")]), ("a run locks its gates", GATE, [one_gate("locked")]), ("gates wait for the whole run", GATE, [one_gate("early")]), ("a close acts once, a close frees its own items", GATE, [one_gate("again")]),
    ("the gate is marked by all", GATE, [one_gate("unmarked")]), ("the gate is marked at the echo", GATE, [one_gate("echoed")]), ("an open attempt", GATE, [one_gate("closed")]), ("a close ends checks", GATE, [one_gate("levels")]), ("a gate serves one attempt", GATE, [second_low((0, 1))]),
    ("no gate closes the run", GATE, [second_low((0,))]), ("a gate for each slot, no gate closes the run", GATE, [second_low(())]), ("kind of a gate", "a part, read twice over, served as a gate, and differences of the low part showed", [part_as_gate]), ("slot at the pick", "twice the low part opened under one gate", [crossed]),
    ("Low after the own pass", LOW, [low_shows("low", zero_marks, lambda r: 0)]), ("test points after the own pass", "one hashed sum on V showed on an attempt that the standard refuses", [early_test]), ("sender and receiver", LOW, [low_shows("low", zero_marks, mirror)]),
    ("the vector is formed", "the nonce opened", [nonce]), ("the count reads accepted values", "the gate opened on places that are not in doubt", [low_again]),
    ("Band on an undecided count", "the gate opened after a decided count, on values that V, z and t give too", [band(False)]),
    ("a mark closes", Z, [released("z")]), ("form of a reply", Z + ", on values near 2^63 that rows read as integers and tables as floats", [released("z", widened)]), ("after the last Mark", Z, [early_check]), ("closed at a mark, no pass in an audit", Z, [early_audit]), ("all N values", Z, [released("z", zero_marks, left_out)]), ("values fit", Z, [released("z", zero_marks)]),
    ("form of points", Z + ", on empty values, which the toy lets fit", [released("z", zero_marks, emptied)]), ("tags on values", Z, [released("z", zero_marks, copy_all)]), ("points of 2f others", Z, [released("z", zero_marks, two_points)]), ("tags on last points", Z, [released("z", zero_marks, lambda r: two_points(r, True))]), ("the equation", Z, [released("z", zero_marks, folds_true)]), ("Release on a decided count", Z, [released("z", zero_marks, lambda r: 0, end=lambda r: bare(r, "sign"))]),
    ("t from the store", HINT, [released("hints", omega=30, t0=np.zeros((6, 256), np.int64))]), ("the count", HINT, [released("hints", omega=30)]), ("the count reads accepted values", HINT, [false_V("none")]), ("the value of a test", HINT, [false_V("true")]),
    ("test points of 2f others", HINT, [false_V("one")]), ("tags on test points", HINT, [false_V("no tags")]), ("form of an opening, range at Band", HINT, [negative]),
    ("the echo reads the last digest", TWO, [two_views]), ("echoes of 2f others", TWO, [two_views]), ("tags of other holders", TWO + ", if a number outside the group has the empty key", [needs(lambda net: two_views.play(net, True))]), ("numbers rise", TWO, [again(1)]), ("form of the number", TWO + ", if the chain hashes the number modulo 2^64", [again(2**64 + 1)]),
    ("numbers outlive a release", TWO, [again(1, "low", True)]), ("g names attempt and gate", TWO + ", on two attempts of a run", [again(1, pair=True)]),
    ("entries for Z", "the inner product of one slot showed", [inner("Z")]), ("a mask for each slot", "the products of one slot showed", [inner("level")]), ("last masks", "a hidden factor showed", [inner("last")]),
    ("the mask on answers", FAC, [two_answers(1, 2, "own")]), ("the mask reads the summary", FAC, [two_answers(1, 2, "own")]), ("whole pieces", FAC + ", on 25 of 26 coordinates", [two_answers(1, 2, "part")]), ("form of a summary", FAC + ", on two elements that the toy puts under one mask", [two_answers(1, 2, "form")]),
    ("the tag on a summary", FAC, [two_answers(2, 3, "forged")]), ("the digest of a summary is formed", FAC, [two_answers(2, 3, "old")]), ("no answer on itself", FAC + ", where no tag of a holder toward itself is tested", [two_answers(2, 2, "own")]), ("the last digest is held", FAC + ", on two views", [other_view(0)]), ("labels on the chain", "answers under an audit showed a sum on the tables of slots of the next attempt", [other_view(1)]),
    ("the summary names positions", "a sum on the points of an honest prover showed", [other_names]), ("elements that it has sent, values from its memory, labels on the chain", "nine requests gave a coefficient of s1, if a name gives a row on the key and the prover refuses a false row", [nine]), ("kid of items", "a nonce opened whose kept part had served the first key", [other_key]),
    ("z once, Release closes the run", "a second Release gave c s1, and so s1", [second_release])]
IDLE = [("the round after the last reply", "the test of the round in a request", [old_round]), ("K on sending round 5", "the mark on K at sending, alone", [only_sent, twice_on_K("mark")]),
    ("K is bound", "the binding of K, alone", [twice_on_K(x) for x in ("batch", "wires", "close")]), ("the chain is open", "the open chain, alone", [twice_on_K("batch")]), ("a batch closes the bound attempt", "the close of the bound attempt, alone", [twice_on_K("batch")]),
    ("wires from the record", "wires from the record, alone", [twice_on_K("wires")]), ("a close acts once", "one close, alone", [one_gate("again"), twice_on_K("close")]), ("a close frees its own items", "own items, alone", [one_gate("again"), twice_on_K("close")]), ("a close acts once, a close frees its own items", "both rules on a close, for K", [twice_on_K("close")]),
    ("a close erases", "the erasure at a close", [twice_on_w("closed")]), ("a gate for each slot", "a gate for each slot, alone", [second_low(())]), ("attempts in order", "the order of attempts", [second_low((0, 1), False)]),
    ("no pass in an audit", "no pass in an audit, alone", [closed_pass, early_audit]), ("no pass after a close", "no pass after a close", [low_shows("sign", None, late_pass)]), ("closed at a mark", "the mark on attempts of an audit, alone", [early_audit]),
    ("Band after an accepted reply", "acceptance before Band", [band(True)]), ("form of an opening", "the form of an opening, alone", [negative]), ("range at Band", "the range at Band, alone", [negative]), ("Release closes the run", "the close at Release, alone", [second_release]), ("z once", "z once, alone", [second_release]), ("a drop closes the run", "the close at a drop", [one_gate("dropped")]),
    ("labels on the chain", "labels on the chain, for rows on the key", [nine, key_row]), ("gates once", "gates once", [second_low((0, 0))]), ("the echo leaves with the last level", "the echo at the last level", [needs(lambda net: two_views.play(net, early=True))])]
IDLE += [(a, a.replace(", ", " and ") + ", on nine requests", [nine]) for a in ("elements that it has sent", "values from its memory", "elements that it has sent, values from its memory", "elements that it has sent, labels on the chain", "values from its memory, labels on the chain")]
IDLE += [("slot of a gate", "the slot of a gate at the request", [other_slot]), ("K on taking round 5", "the mark on K at taking alone, if all send", [twice_on_K("mark")]), ("no gate closes the run", "the close with no gate alone, on a request with none", [second_low(())]),
    ("a close acts once, K is bound", "one close and the binding of K", [twice_on_K("close")]), ("a close frees its own items, K is bound", "own items and the binding of K", [twice_on_K("close")])]
TABLE = [(a, "%s (%s)" % (b, a), c) for a, b, c in TABLE]
if __name__ == "__main__": main(TABLE, IDLE)
