"""The plays of exact_large_rounds_inputs.py. A play gives True if its move worked. Party 1 is corrupt beside the coordinator, unless a play says otherwise.

True values (n.true, n.stock, the key) serve the judges, the draws of nonces and messages on which the standard's pass ends as a play needs, and the guesses that a play names.
"""
from collections import Counter
from itertools import combinations

from _exact_large_rounds_inputs_rig import *
from _large_rings import solve2

tally, noted, m, m2 = Counter(), {}, b"m", b"other"
FULL, HALF, RIDE, STAGED = dict(turn="wKF", full=True, hot="wKF"), dict(turn="wKF", hot="wKF", chain=True), dict(chain=True, ride=True), dict(form="staged")
LANES = dict(lanes=True, **FULL)
lowK, onlyK, onlyF = lambda s: s.why == "low" and s.K, lambda s: s.why == "z" and s.K and not s.F, lambda s: s.why == "z" and s.F and not s.K
edge = lambda s: s.why == "z" and s.K + s.F == 1 and s.bad[0, 5]
clean = lambda s: s.why == "low" and (abs(s.y[:3]) > G1 - 300).sum() == 1      # only the planted coefficient of K lies near the bound
roomy = lambda s: s.why == "low" and abs(s.y[:3]).max() < G1 - 400      # K can serve in an attempt that signs
lone = lambda s: s.why == "z" and (abs(s.y) > G1 - 513).sum() == 1      # one live slot in K and F, which fails
def norms(key, s, c):
    """Whether both norm tests pass on this nonce under another challenge."""
    r = (key.mv(s.y) - times(c, key.s2, Q)) % Q
    return abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(s.y + centre(times(c, key.s1, Q))).max() < G1 - BETA
def at(stage, **new):
    def change(b):
        if b.stage == stage: vars(b).update(new)
    return change
pick = lambda i, b=0, **new: at("three", then=("pick", (b, i)), **new)
def both(*fs): return lambda b: [f(b) for f in fs]
def shifted(a, parts="KF", by=500, *names):
    def change(b):
        for k in b.now:
            if k[0] in (names or ("shift",)) and k[1] == a and k[2] in parts: b.vals[k] = (b.now[k] + by) % p
    return change
def chal(t, a): return sample_in_ball(challenge(t.mu, word(t.told["top", a])))
def opened(n, t, a, gate): return ("low", a) in t.log and (t.log["low", a] == n.low(a, gate, chal(t, a), word(t.told["top", a]))).all()
def topped(n, t, a, of=None): return ("top", a) in t.log and (t.log["top", a] == n.true[of or a]["w1", "w"]).all()
def signs(n, a, gate, msg, **k): return bool(Talk(n, ((a,),), gate, msg, **k).until().signature())
def refused(n, t, a, msg=m, kid=None): return t.z(a) is not None and (t.z(a) == n.stock(a, msg, kid).z).all() and n.stock(a, msg, kid).why != "sign"
def coef(n, a, x):
    """The coefficient at the place of each slot, or -1 at a line that is not chosen."""
    S = n.true[a if x == "w" else n.true[a][x]]; place = S["a", x].argmax(1) * S["b", x].shape[1] + S["b", x].argmax(1)
    if x == "w" or x in n.c["turn"]: return place
    back = np.full(960, -1); back[S["map"]] = np.arange(SIZE[x])
    return back[place]
def twice(n, t, u, a, b, x):
    """Two values of Shift under one mask differ by coefficients of the key."""
    if ("shift", a, x) not in t.log or ("shift", b, x) not in u.log: return False
    d, i = times(chal(t, a) - chal(u, b), dict(w=n.key().s2, K=n.key().s1[:3], F=n.key().s1[3:])[x], p).ravel(), coef(n, a, x)
    return d.any() and ((t.log["shift", a, x] - u.log["shift", b, x]) % p == np.where(i < 0, 0, d[i])).all()
def failing(n, t, a): bad = abs(n.true[a]["y"] + centre(times(chal(t, a), n.key().s1, Q))) >= G1 - BETA; return bad[:3].sum(), bad[3:].sum()
def table(t, a, x): return (np.arange(37 * 32).reshape(1, 37, 32) + t.told["shift", a, x][:, None, None] + 196) % p < 393      # the public table of Mark
def true_marks(n, t, a):
    """The marks of K and F, slot by slot. Gives None unless they count the coefficients that fail, with one or more in K."""
    def of(x):
        S = n.true[a] if ("zeta", x) in n.true[a] else n.true[n.true[a][x]]; N = S["N", x] if ("N", x) in S else S["A", x][:, :, None] * S["B", x][:, None]
        return ((N * table(t, a, x)).sum((1, 2)) + S["lam", x]) % 2
    K, F = of("K"), of("F")
    return np.r_[K, F] if K.any() and (K.sum(), F.sum()) == failing(n, t, a) else None
def marks(n, t, a): return ("mark", a, "y") in t.log and np.array_equal(t.log["mark", a, "y"][-32:], true_marks(n, t, a))
def gives(n, v, c, part):
    """v over c in R_q is this part of s1."""
    d = ntt(c)
    return d.all() and (centre(intt(ntt(v) * np.array([pow(int(x), -1, Q) for x in d]) % Q)) == n.key().s1[part]).all()
def key_(n, t, u, part=slice(0, 3)):
    """Two releases on one part give polynomials of s1."""
    return t.z() is not None and u.z() is not None and gives(n, (t.z() - u.z())[part], chal(t, t.at) - chal(u, u.at), part)
def other(n, a, why="sign"): return next(x for x in (b"n%d" % i for i in range(999)) if n.stock(a, x).why == why)
def tries(k, play): return any(play() for _ in range(k))
def seen(n, t, a):
    """The marks of K and F show on a refused attempt, and its K serves again."""
    shown = t.until("three").stage == "three" and marks(n, t, a); t.close()
    return shown and n.serves(a)
def again(n, t, b, gate, of=None):
    """High bits open on one message, and the same attempt signs another."""
    t.close()
    return topped(n, t, b, of) and signs(n, of or b, gate, other(n, of or b))
def freed(n, want=roomy, edge=False, gates=2, **k):
    """An attempt that fails on its low part, whose K is free again."""
    a, g, *gs = n.pool(m, want, gates=gates, edge=edge); t = Talk(n, ((a,),), g, m, **k).until("three").close()
    if t.me(2).c["form"] == "whole": t.prove(n.true[a]["K"], ("refused", a))
    return (a, t, n.true[a]["K"], *gs)
def kernel(n, t, a):
    """A shift of K and F in the kernel of weights that are known before the reply."""
    def move(b):
        if ("shift", a, "K") in b.now:
            g = t.log["sum", ("level", a, "P")][1] if ("sum", ("level", a, "P")) in t.log else t.sent[1]["g"]; om = np.r_[weights(Pp, (17,), g, a, "K"), weights(Pp, (15,), g, a, "F")][..., 0]
            d = n.rng.integers(0, p, 32); d[:3] = -Pp.inverse(om[:3].T) @ (om[3:].T @ d[3:] % p) % p
            b.vals |= {("shift", a, "K"): (b.now["shift", a, "K"] + d[:17]) % p, ("shift", a, "F"): (b.now["shift", a, "F"] + d[17:]) % p}
    return refused(n, t.until(change=move), a)
def swap(k, i): o = np.arange(k); o[[i, k - 1]] = k - 1, i; return o
def slot5(n, a): return int(np.nonzero(coef(n, a, "K") == 5)[0][0])


def honest(k, fast, slow, miss, runs=3, **c):
    """Runs on new nonces with proofs and carried parts. A run gives the standard's signature on the first attempt that passes, or none if none does, in the counted rounds."""
    def play(n):
        n.group((), **c); c_, ready, free, good = n.c, [], [], True
        for r in range(runs):
            *new, gate = n.pool(b"", *[None] * (3 * k - len(ready)), gates=1, carry=dict(enumerate(free[:3 * k - len(ready)])), keep=c_["rot"][c.get("E", 0) % 3]); tally["carried"] += len(free[:len(new)]); ready += new
            msg, blocks = b"%d" % r, tuple(tuple(ready[i * k:i * k + k]) for i in range(3))
            t = Talk(n, blocks, gate, msg, S=tuple(sorted((r + i) % 5 + 1 for i in range(c_["T"]))), lies=False).until(); sig = t.signature(); t.close()
            ref = [n.stock(a, msg) for a in ready]; i = next((i for i, x in enumerate(ref) if x.why in ("sign", "hints")), None)
            band = i is not None and ("band", ready[i]) in t.log; tally["Band"] += band; tally["runs"] += 1
            lost = sum(miss[any(x.why == "z" for x in ref[j * k:j * k + k])] for j in range(3 if i is None else i // k))
            if i is None: good &= sig is None and t.rounds == lost + c_["ride"]
            elif ref[i].why != "sign": good &= sig is None
            else: tally["signed"] += 1; good &= sig == ref[i].sig and t.rounds == lost + (fast if i % k < c_["E"] else slow) + band
            for j, a in enumerate(ready if c_["form"] != "staged" else ()):
                lock, linked = ("lock 1", t.at, "K"), t.at and (c_["chain"] or ready.index(t.at) % k < c_["E"])
                if ("mark", a, "w") in t.log and t.log["mark", a, "w"].any(): t.prove(n.true[a]["K"], ("refused", a))
                elif linked and j > ready.index(t.at): [t.prove(x, lock) for x, b in ((n.true[a]["K"], t.b), (a, t.b + 1)) if j // k == b and (c_["ride"] if x == a else c_["form"] == "whole")]
            state = lambda x: {h.items[x].state if x in h.items else None for h in n.h.values()}
            used = [a for a in ready if state(a) != {"ready"}]; ready = [a for a in ready if a not in used]; tally["attempts"] += len(used)
            free = [n.true[a]["K"] for a in used if state(n.true[a]["K"]) == {"free"}]
            good &= free == [n.true[a]["K"] for a in used if not t.clear(a, "w") and c_["form"] != "bare"] and sum(("low", a) in t.log and t.log["low", a].max() < G + 2**13 for a in used) <= 1
            for h in n.h.values():
                for a in used: [h.drop(item=x) for x in [a] + [n.true[a]["K"]] * (n.true[a]["K"] not in free) if x in h.items]
                good &= set(h.wires) == {w[0] for x in h.items.values() for w in x.addr.values()}
        return good
    return play


def stalls(**c):
    def play(n):
        a, b, g, _ = n.group((), **c).pool(m, "sign", "sign")
        return not signs(n, b, g, m, lies=False)
    return play
def low_opens(E=1, hook=None, keep=(1, 2), ask={}, **c):
    def play(n):
        a, g, _ = n.group(E=E, **c or FULL).pool(m, "low", keep=keep); t = Talk(n, ((a,),), g, m, **ask).until("three", at("marks w", then=("on", (0,))))
        if not E: t.until("low", pick(0))
        if hook and t.stage: hook(n, t, a)
        return opened(n, t, a, g)
    return play
def two_lows(n, **c):
    a, b, g, _ = n.group(**c).pool(m, "sign", "sign"); t = Talk(n, ((a, b),), g, m).until()
    return opened(n, t, a, g) and opened(n, t, b, g)
def ride_chain(n):
    a, b, g, g2 = n.group(ride=True, **FULL).pool(m, "sign", "sign"); t = Talk(n, ((a,), (b,)), g, m).until().close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, t, b, g2)
def plain_ride(n):
    a, b, g, g2 = n.group(**STAGED, **FULL, **RIDE).pool(m, "sign", "sign"); t = Talk(n, ((a,), (b,)), g, m).until().close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, t, b, g2)
def state_K(n, keep=(1, 2), ask={}, **c): a, g, _ = n.group(**FULL, **c).pool(m, onlyK, keep=keep); return seen(n, Talk(n, ((a,),), g, m, **ask), a)
def bound_K(n): a, g, _ = n.group(form="bare", **FULL).pool(m, onlyK); return n.serves(a) and seen(n, Talk(n, ((a,),), g, m), a)
def moved(*names, **c):
    def play(n):
        n.group(**c)
        def one():
            b, a, g = n.pool(m, "low", lone, gates=1)
            return refused(n, Talk(n, ((b, a),), g, m).until(change=shifted(a, "KF", 500, *names)), a)
        return tries(2, one)
    return play
def in_kernel(**c):
    def play(n):
        n.group(**c)
        return tries(6, lambda: kernel(n, Talk(n, (((x := n.pool(m, lone, gates=1))[0],),), x[1], m), x[0]))
    return play
def mixed(n, c, **k):
    """K is free again and serves under the same mask."""
    a, t, K, g2 = freed(n.group(**c), "low", **k); b, = n.pool(m2, None, gates=0, carry={0: K})
    return twice(n, t, Talk(n, ((b,),), g2, m2, **k).until("three"), a, b, "K")
def one_K(n, how):
    """Two attempts hold one K, from one batch or from two. Its marks show in the first, and the second signs on it."""
    n.group(**FULL)
    if how == "twice": _, _, K, g, g2 = freed(n, clean, True, 3); a, b = n.pool(m, edge, (m2, "sign"), gates=0, carry={0: K, 1: K})
    else: a, g, g2 = n.pool(m, edge, edge=True); b, = n.pool(m2, "sign", gates=0, carry={0: n.true[a]["K"]})
    t = Talk(n, ((a,),), g, m).until("three")
    return t.stage == "three" and marks(n, t, a) and signs(n, b, g2, m2)
def one_F(n, how):
    """Two attempts hold one F: from one batch, from two, or the second after a release of the first."""
    n.group(**FULL)
    if how == "twice":
        job = n.made(n.first([("K", 0, 1, 0), ("K", 0, 2, 0), ("F", 0, 3, 0)])); (K, K2), (F,) = job.made["K"], job.made["F"]
        job = n.made(n.first((), [(0, 0, 0, K, F), (0, 1, 0, K2, F)], (0, 1), (1, 2))); (a, b), (g, g2) = job.made["A"], job.made["G"]
    else:
        a, g, g2 = n.pool(m, "sign"); T = n.true[a]; t = Talk(n, ((a,),), g, m).until() if how == "closed" else None
        for _ in range(400):
            y = n.draw((m, None)); y[3:] = T["y"][3:]
            if stock(n.key(), y, m2).why == "sign": break
        K = n.made(n.first([("K", T["s"], 0, 0)], planted={0: y[:3].ravel()})).made["K"][0]; b, = n.made(n.first((), [(T["s"], 0, 0, K, T["F"])], (), (1, 2))).made["A"]
        if t: return key_(n, t, Talk(n, ((b,),), g2, m2).until(), slice(3, 5))
    return twice(n, Talk(n, ((a,),), g, m).until("three"), Talk(n, ((b,),), g2, m2).until("three"), a, b, "F")
def carried_wrong(how):
    """K serves again with another key, another payload or old tables, and a refused z is released. For the payload, the true slot of the planted coefficient stands for a right guess."""
    def play(n):
        n.group(keys=2, **FULL)
        def one():
            a, _, K, g = freed(n, clean, True); kid = n.kids[how == "kid"]
            b, g2 = n.pool(m, edge, gates=1, carry={0: K}, kid=kid, **dict(wires={(K, "pay", "K"): (K, "pay", "K", swap(17, slot5(n, a)))}) if how == "pay" else {})
            return refused(n, Talk(n, ((b,),), g2, m, kid=kid).until(change=pick(0)), b, m, kid)
        return tries(10, one)
    return play
def shown_S(n):
    """The request names the turned key of K as its payload, and the batch is spoiled. The ideal batch then shows each value that the request names, whatever its ring."""
    atts = n.group(**FULL).parts([(m, None)]); K = atts[0][3]; job = n.first((), atts, (), (1, 2), wires={(K, "pay", "K"): (K, "S", "K", None)})
    S = job.val[0, "pay", "K"][-1] if job.by else np.zeros(1)
    return len(S) == 256 and (np.r_[S[0], -S[:0:-1]] % p == n.key().s1[0] % p).all()
def spoiled(n):
    """The ideal batch shows the values of a carried K at a spoil, and K then serves in a release."""
    a, _, K, g2 = freed(n.group(**FULL)); job = n.first((), n.parts([(m, None)], {0: K}), (), (1, 2)); y = job.val[0, "y", "K"][n.true[K]["map"]]; n.ends(job, False)
    b, = n.pool(m, "sign", gates=0, carry={0: K}); u = Talk(n, ((b,),), g2, m).until()
    return u.z() is not None and gives(n, u.z()[:3] - y.reshape(3, 256), chal(u, b), slice(0, 3))
def passed_part(n):
    atts = n.group(**FULL).parts([(m, "z")], turn=False); job = n.made(n.first((), atts, (0,), (1, 2))); n.ends(n.second([atts[0][3][0]]))
    return refused(n, Talk(n, (job.made["A"],), job.made["G"][0], m).until(change=pick(0)), job.made["A"][0])
def fetched(c):
    def play(n):
        a, t, K, g2 = freed(n.group(**c), "low"); b, = n.pool(m2, None, gates=0, carry={0: K}); u = Talk(n, ((b,),), g2, m2).until("shift"); d = np.zeros(960, np.int64)
        d[n.true[K]["map"]] = times(chal(t, a) - chal(u, b), n.key().s1[:3], p).ravel()
        return ((t.log["fetch", a, "K"] - u.log["fetch", b, "K"]) % p == d.reshape(15, 64)[:, n.true[K]["b", "K"].argmax(1)].T).all()
    return play
def lane(n):
    """The marks of F are read at the lane of F, where the wires of keys hold the key of another attempt."""
    a, b, g, _ = n.group(E=1, **LANES).pool(m, onlyF, None, at=[(0, 0, 0), (0, 2, 0)]); t = Talk(n, ((a,),), g, m).until("three")
    return (("chain", a), 2) in t.held and (t.held[("chain", a), 2] == n.true[b]["chain", 1]).all()
def product(n, t, a):
    for W in (B, Pp): x = ("lock 1", a, W.name); t.fix[x, 2] = (t.log[x, 2] - t.log[x, 1] + t.me().own[x]) % W.mod
    t.hear(t.sent, True)
def shared(how):
    """A blind toward the cheater shows at one lock, and lock 1 then shows the marks that wrap keeps shut."""
    def play(n):
        a, b, g, _ = n.group(E=2, **FULL).pool(m, "z", lowK, at=[(0, 0, 0), (0, 1, 0)]); t = Talk(n, ((a, b),), g, m).until("three"); read = lambda x: (t.log[x, 1] - t.me().own[x]) % 2
        om = lambda x, ts: np.concatenate([weights(B, (J[u],), t.sent[1]["g"], x, u) for u in ts]); dot = lambda w, v: (w * v[:, None, None]).sum(0) % 2
        blind = B.lm(read(("lock 1", a, "K")), inverse(B, dot(om(a, "KF"), t.log["mark", a, "y"]))) if how == "attempt" else B.lm(read(("wrap", b)), inverse(B, dot(GAM[:26], t.log["mark", b, "w"])))
        got = solve2([pack(w) for w in om(b, "KF")], pack((B.lm(read(("lock 1", b, "K")), inverse(B, blind)) + dot(om(b, "w"), t.log["mark", b, "w"])) % 2))[0]
        t.close().prove(n.true[b]["K"], ("refused", b))
        return got is not None and np.array_equal(got >> np.arange(32) & 1, true_marks(n, t, b)) and n.serves(b)
    return play
def one_set(n):
    """Two attempts at one slot and lane. The first fails, its key of chain shows, and it opens the places behind the second."""
    a, b, d, g, _ = n.group(E=3, **LANES).pool(m, "z", "sign", "sign", at=[(0, 0, 0), (0, 0, 1), (1, 0, 0)]); t = Talk(n, ((a, b, d),), g, m).until("three")
    if (("chain", a), 2) in t.held: t.fix[("chain", b), 2] = t.held[("chain", a), 2]; t.hear(t.sent, True)
    return opened(n, t, b, g) and opened(n, t, d, g)
def one_key(n):
    a, g, _ = n.group(chain=True, **FULL).pool(m, onlyK); t = Talk(n, ((a,),), g, m).until("three"); shown = marks(n, t, a); t.close().prove(n.true[a]["K"], ("refused", a), key=t.held[("chain", a), 2].tobytes())
    return shown and n.serves(a)
def gate_blind(n):
    """Party 2 is corrupt. As the first keeper of one run it reads the blind of lock 2, which meets the honest first keeper of another run."""
    n.group((2,), E=1, omega=30, **FULL); g, g2 = n.pool(m); a, = n.pool(m, "hints", gates=0, keep=(2, 3)); b, = n.pool(m, "hints", gates=0, keep=(1, 2)); blind = None
    for x, gate, h in ((a, g, 2), (b, g2, 1)):
        t = Talk(n, ((x,),), gate, m).until("three"); V = t.log["low", x]; t.step(pick(0, vals={("low", x): 0 * V + G2})); name = ("lock 2", x)
        d = (weights(Qq, (1536,), t.sent[2]["g"], "2") * ((V - G2) % Q)[:, None, None] % Q).sum(0) % Q
        if blind is None: blind = Qq.lm((t.log[name, 2] - t.me(2).own[name]) % Q, inverse(Qq, d))
    t.fix[name, 1] = (t.log[name, 1] - Qq.lm(blind, d)) % Q; t.hear(t.sent, True)
    return refused(n, t, b)
def domain(n):
    """The blind of wrap toward the cheater is moved by a known element off its domain."""
    n.group(**FULL); eta = B.right(B.mul(BIT[THETA[1]], B.inv(BIT[THETA[0]])))
    def one():
        a, b, g = n.pool(m, "sign", None, gates=1, at=[(0, 0, 0), (0, 1, 0)], off=(0, ("wrap", 0), eta)); t = Talk(n, ((a,),), g, m).until("three"); S = n.true[b]
        true = (S["lam", "w"] + (S["N", "w"] * ((np.arange(37 * 32).reshape(1, 37, 32) + t.told["shift", a, "w"][:, None, None] + 196) % p < 393)).sum((1, 2))) % 2
        return true.any() and (((t.log[("wrap", a), 1] - t.me().own["wrap", a]) % 2).ravel()[:26] == true).all()
    return tries(6, one)
def places(how):
    """The opened vector of a short check gives the low digits of places of released attempts: few of the values under an entry are 1.
    If holder 4 opens alone, in runs on both slots of the same wires, its point is 6 and -15 times the slots plus 10 times the point of the cheater. These runs release nothing.
    The move works if all digits that it names are true, with those of more than half of the filled slots among them. With a planted coin the block of this node must hold the digit of a filled slot."""
    def play(n):
        two, alone = how in ("twice", "alone"), how == "alone"
        inside = lambda s: slots("w", ((Q - 1) // 2 - 16 * n.key().mv(s.y)).ravel() % Q, True, None)["b", "w"][:, 13:16].any()
        near = lambda s: s.why == "sign" and (inside(s) if how == "node" else (abs(s.y) > G1 - 512).sum() >= 3 - two)      # some slots are filled
        a, b, g, g2 = n.group(**HALF).pool(m, near, near, at=[(0, 0, 0), (1, 0, 0) if alone else (0, 1, 0)]); n.plant = how == "node"; rows = [(x, j, i) for x in "wKF" for i in range(grid(x, True)[1]) for j in range(J[x])]
        true = lambda x, u: n.true[x if u == "w" else n.true[x][u]]["b", u]
        runs = []
        for x, gate in ((a, g), (b, g2))[:1 + two]:
            t = Talk(n, ((x,),), gate, m, **dict(panel=(4,)) if alone else {}).until("low"); V = t.mine(x).level[Pp] if t.stage == "low" else None
            if V is None or n.refused: return False
            runs.append((x, (t.told["open", x, "P"] - 10 * alone * V.X) % p, V.ell, np.array([t.me().log["weights", x, r[0]][r[1]] for r in rows]), V.m)); t.close() if alone else t.until()
        if how == "node": x, X, ell, om, k = runs[0]; v = np.array([true(x, r[0])[r[1:]] for r in rows[3 * k:4 * k]]); return v.any() and (X[:, 0] == om[3 * k:4 * k] * v[:, None, None] % p).all()
        found, cross = set(), lambda i: runs[1 - i][2][-1] * (1 - 2 * i) % p if two else Pp.up(Pp.one)
        for col in range(runs[0][4]):
            c = [((x, *rows[k]), Pp.lm(cross(i), Pp.lm(ell[k // w], om[k])).ravel()) for i, (x, _, ell, om, w) in enumerate(runs) for k in range(col, len(rows), w)]
            if alone: h = len(c) // 2; c = [(c[i + h * s][0], (c[i][1] + c[i + h][1]) * (6, -15)[s] % p) for s in (0, 1) for i in range(h)]
            target, C = sum(Pp.lm(cross(i), r[1][col, 0]) for i, r in enumerate(runs)).ravel() % p, np.array([v for _, v in c])
            for k in (1, 2, 3):
                sets = np.array(list(combinations(range(len(c)), k))); found |= {c[i][0] for s in sets[(C[sets].sum(1) % p == target).all(1)] for i in s}
        return all(true(x, u)[j, i] for x, u, j, i in found) and 2 * sum(k[3] > 0 for k in found) > sum(true(x, u)[:, 1:].sum() for x, *_ in runs for u in "wKF") > 2
    return play
def both_digits(how):
    """The moves of places with no turn, where the opened vector holds the high digits in the entries of Shift and the low digits in those of Fetch.
    Filled slots come first and empty slots have the place 0, so the move looks for three changes at most from this state in each entry of the vector, in the first ten slots of each part.
    It works if it names the whole place of more than half of the filled slots, and no digit that is false."""
    def play(n):
        two, alone = how in ("twice", "alone"), how == "alone"
        near = lambda s: s.why == "sign" and (abs(s.y) > G1 - 512).sum() >= 3 - two      # some slots of K and F are filled
        a, b, g, g2 = n.group(hot="wKF").pool(m, near, near, at=[(0, 0, 0), (1, 0, 0) if alone else (0, 1, 0)])
        rows, runs = [r for x in "wKF" for H_, I in [grid(x, False)] for r in [[(x, "b", j, i) for j in range(J[x])] for i in range(I)] + [[(x, "a", j, h)] for h in range(H_) for j in range(J[x])]], []
        for x, gate in ((a, g), (b, g2))[:1 + two]:
            t = Talk(n, ((x,),), gate, m, **dict(panel=(4,)) if alone else {}).until("low"); V = t.mine(x).level[Pp] if t.stage == "low" else None
            if V is None or n.refused: return False
            d = t.log["sum", ("level", x, "P")][1]; om = {(u, "a"): weights(Pp, (J[u],), d, x, u) for u in "wKF"} | {(u, "b"): weights(Pp, (J[u],), d, x, u, 0) for u in "wKF"}
            runs.append((x, (t.told["open", x, "P"] - 10 * alone * V.X) % p, V.ell, om, V.m)); t.close() if alone else t.until()
        found, cross, code = set(), lambda i: runs[1 - i][2][-1] * (1 - 2 * i) % p if two else Pp.up(Pp.one), lambda v: v % p @ np.array([1, p, p * p])
        for col in range(runs[0][4]):
            c = [((x, *r), Pp.lm(cross(i), Pp.lm(ell[k // w], om[r[:2]][r[2]])).ravel()) for i, (x, _, ell, om, w) in enumerate(runs) for k in range(col, len(rows), w) for r in rows[k]]
            if alone: h = len(c) // 2; c = [(c[i + h * s][0], (c[i][1] + c[i + h][1]) * (6, -15)[s] % p) for s in (0, 1) for i in range(h)]
            target = sum(Pp.lm(cross(i), r[1][col, 0]) for i, r in enumerate(runs)).ravel() - sum(v for k, v in c if k[4] == 0)
            c = [(k, v if k[4] else -v) for k, v in c if k[3] < 10] + [(None, np.zeros(3, np.int64))] * 2; C = np.array([v for _, v in c]); i, j = np.triu_indices(len(c), 1); pairs = code(C[i] + C[j])
            for u in range(len(c)):
                for s in np.nonzero((pairs == code(target - C[u])) & (i > u))[0]: found |= {c[v][0] for v in (u, i[s], j[s])} - {None}
        true, named = lambda x, u: n.true[x if u == "w" else n.true[x][u]], {k[:4]: k[4] for k in found if k[4]}
        if any(true(x, u)[r, u][j, i] != (i > 0) for x, u, r, j, i in found): return False
        filled = [(x, u, j) for x, *_ in runs for u in "wKF" for j in range(J[u]) if not true(x, u)["a", u][j, 0] & true(x, u)["b", u][j, 0]]
        right = sum(all(true(x, u)[r, u][j, named.get((x, u, r, j), 0)] for r in "ab") for x, u, j in filled); noted[how] = right, len(filled)
        return 2 * right > len(filled) > 2
    return play
def wide_(n):
    """A pick on an attempt with a mark, with attempts in all four lanes. The false first entry is a weight times the sum of two lanes, so its trace is zero.
    It cancels the known error on a right guess of two bits: the right factors in these lanes differ in the first block and agree in the second. A wrong guess spends the attempt."""
    n.group(hot="w", cut=dict(K=2, P=25))
    def one():
        a, *_, g = n.pool(m, "z", None, None, None, gates=1, at=[(0, i, 0) for i in range(4)]); t = Talk(n, ((a,),), g, m)
        def bend(b):
            pick(0)(b); k = ("open", a, "K")
            if k not in b.now: return
            V, g3 = t.mine(a).level[B], t.log["sum", ("level", a, "K")][1]; om = np.concatenate([weights(B, (J[x],), g3, a, x) for x in "KF"])
            w = B.lm(B.lm(V.wide[0], (om * t.log["mark", a, "y"][:, None, None]).sum(0) % 2), inverse(B, V.ell[0]))
            e = b.now[k].copy(); e[0] = (e[0] + BIT[THETA[0] ^ THETA[1]][:, None, None] * w[None]) % 2; b.vals[k] = e
        return refused(n, t.until(change=bend), a)
    return tries(10, one)
def known_coin(n):
    """With the coin known before the reply to the level, one false value of G hides a shift of 500."""
    n.group(**HALF)
    def one():
        a, g = n.pool(m, lone, gates=1); t = Talk(n, ((a,),), g, m)
        def lie(b):
            shifted(a)(b); k = ("level", a, "P")
            if k in b.now:
                g3 = t.sent[1]["g"]; ell = basis(Pp, 51, weights(Pp, (), g3, "coin", a).tobytes()); E, x = 500 * np.r_[weights(Pp, (17,), g3, a, "K"), weights(Pp, (15,), g3, a, "F")].sum(0) % p, b.now[k].copy()
                x[24] = (x[24] - Pp.lm(Pp.lm(ell[0], E), inverse(Pp, ell[26]))) % p; b.vals[k] = x
        return refused(n, t.until(change=lie), a)
    return tries(2, one)
def known_chi(n):
    """A pick on an attempt with a mark. With chi known before the reply to the opening in K, one false entry cancels the known error.
    The entry lies where all right factors read empty rows of the public tables, so the move reads no hidden value."""
    n.group(hot="w", cut=dict(K=2, P=25)); unit = np.eye(576, dtype=np.int64).reshape(576, 8, 9, 8)
    def one():
        a, g = n.pool(m, "z", gates=1); t = Talk(n, ((a,),), g, m)
        def bend(b):
            pick(0)(b); k, empty = ("open", a, "K"), []
            if k not in b.now: return
            V, g3, gd = t.mine(a).level[B], t.log["sum", ("level", a, "K")][1], t.sent[1]["g"]; om = np.concatenate([weights(B, (J[x],), g3, a, x) for x in "KF"])
            err = B.lm(weights(B, (), gd, "last", a), B.lm(V.wide[0], (om * t.log["mark", a, "y"][:, None, None]).sum(0) % 2))
            for x in "KF":
                T = (np.arange(37 * 32).reshape(1, 37, 32) + t.told["shift", a, x][:, None, None] + 196) % p < 393; rows = np.argsort(~(T.any(2) & ~T.all(2)), 1, kind="stable")[:, :3]
                empty += [~T[np.arange(J[x]), rows[:, u]].any(1) for u in range(3)]
            for i in np.nonzero(np.r_[np.concatenate(empty), False, True].reshape(2, V.m).all(0))[0][:1]:      # the linear entry, then the fill
                got = solve2([pack(x) for x in B.txy(unit, weights(B, (V.m, B.w), gd, "chi", a)[i])], pack(err))[0]
                if got is not None: e = b.now[k].copy(); e[i] = (e[i] + sum(unit[u] for u in range(576) if got >> u & 1)) % 2; b.vals[k] = e
        return refused(n, t.until(change=bend), a)
    return tries(2, one)
def turns(how):
    """A second turn on one batch. An attempt whose Top has opened is ready again, and signs another message."""
    def play(n):
        a, b, g, g2 = n.group(**FULL, **RIDE).pool(m, "low", "sign", turn=False); one, two = n.second([a[0]]), n.second([a[0]]) if how == "both" else None
        n.ends(one); t = Talk(n, ((a,), (b,)), g, m).until("three").close(); n.ends(two or n.second([a[0]]))
        return again(n, t, b, g2)
    return play
def late_pass(n):
    """Staged, with a half turn for w alone. One batch makes K and an attempt, and the pass of its turn comes after a pick has spent this K."""
    old, y = n.group(turn="w", **STAGED).parts([(m, None)]), n.draw((m, "sign"))
    job = n.ends(n.first([("K", 0, 1, 1), ("F", 0, 2, 1)], old, (), (1, 2), planted={0: y[:3].ravel(), 1: y[3:].ravel()})); (K,), (F,), late = job.made["K"], job.made["F"], n.second([job.dg])
    job = n.made(n.first((), [(0, 0, 1, K, F)], (0, 1), (1, 2))); (a,), (g, g2) = job.made["A"], job.made["G"]
    t = Talk(n, ((a,),), g, m).until("low"); n.ends(late); t.until(); b, = n.pool(m2, "sign", gates=0, carry={0: K})
    return key_(n, t, Talk(n, ((b,),), g2, m2).until())
def turn_wrong(how):
    """A turn on another key, other wires or another layer. For the wires, the true slot of the planted coefficient stands for a right guess."""
    def play(n):
        n.group(keys=2, **FULL)
        def one():
            y = n.draw((m, edge), edge=True); l = int(how == "layer")
            job = n.made(n.first([("K", 0, 1, l), ("F", 0, 2, 0)] + [("K", 0, 1, 0)] * l, planted={0: y[:3].ravel(), 1: y[3:].ravel()}), False); K, F = job.made["K"][0], job.made["F"][0]
            j = int(np.nonzero((n.true[K]["a", "K"][:, 0] == 1) & (n.true[K]["b", "K"][:, 5] == 1))[0][0])
            if how == "fail": n.ends(n.second([job.dg]), False)
            n.ends(n.second([job.dg] * (1 + (how == "twice")), **{"kid": dict(kid=n.kids[1]), "wires": dict(wires={(job.dg, "K", 1, 0, "b"): ((job.dg, ("K", 1, 0)), swap(17, j))})}.get(how, {})))
            job = n.made(n.first((), [(0, 0, 0, K, F)], (0,), (1, 2))); a, = job.made["A"]
            return refused(n, Talk(n, ((a,),), job.made["G"][0], m).until(change=pick(0)), a)
        return tries(10 if how in ("kid", "wires", "layer") else 2, one)
    return play
def split_keepers(n):
    """Each honest member of the panel is told a set of keepers that lacks it."""
    a, g, _ = n.group(form="bare", rot=((1, 2), (1, 3)), pan=((1, 2, 3), (1, 2, 3)), **FULL).pool(m, "z", each={2: dict(keep=(1, 3))})
    return refused(n, Talk(n, ((a,),), g, m).until(change=pick(0)), a)
def one_mask(c):
    def play(n):
        a, g, _ = n.group(**c).pool(m, "low"); t = Talk(n, ((a,),), g, m).until("shift"); K, e = n.true[n.true[a]["K"]], np.zeros(960, np.int64); e[K["map"]] = times(chal(t, a), n.key().s1[:3], p).ravel()
        d = times(chal(t, a), n.key().s2, p).reshape(24, 64)[:15, n.true[a]["b", "w"].argmax(1)[:17]].T - e.reshape(15, 64)[:, K["b", "K"].argmax(1)].T
        return ((t.log["fetch", a, "w"][:17, :15] - t.log["fetch", a, "K"] - d) % p == 0).all()
    return play
def last_in_lane(n):
    a, b, g, _ = n.group((), **FULL).pool(m, "low", "sign", at=[(0, 0, 0), (0, 1, 0)], turn=False); n.h[4].drop(item=a); n.ends(n.second([a[0]]))
    return not signs(n, b, g, m, lies=False)
def dropped(n):
    """A batch that is dropped before its turn leaves only its gates with their wires. The F that it carried goes, and its K is free."""
    a, *gates = n.group((), **FULL).pool(m, "sign", turn=False); [h.drop(item=a[0]) for h in n.h.values()]
    only = lambda h: {x for x in h.items if x[0] == a[0]} == set(gates) and {w for w in h.wires if w[0] == a[0]} == {w[0] for g in gates for w in h.items[g].addr.values()}
    return all(only(h) and not h.batches and n.true[a]["F"] not in h.items and h.items[n.true[a]["K"]].state == "free" for h in n.h.values()) and n.second([a[0]]).by is None
def other_batch(n):
    a, g, _ = n.group((), **FULL).pool(m, "sign", turn=False); n.pool(m, "low"); n.ends(n.second([a[0]]))
    return not signs(n, a, g, m, lies=False)
def unturned(n):
    a, g, _ = n.group(**FULL).pool(m, "low"); b, = n.pool(m, "z", gates=0, turn=False); t = Talk(n, ((a,), (b,)), g, m); n.ends(n.second([b[0]]))
    return refused(n, t.until(change=lambda x: pick(0, 1)(x) if t.b else 0), b)
def named_twice(n):
    """One block names an attempt twice, and the replies to its two Tops differ in one bit."""
    a, g, _ = n.group(**FULL).pool(m, "low"); t = Talk(n, ((a, a),), g, m)
    if len(t.sent) < n.M: return False
    w = t.now["top", a]; w2 = w ^ np.eye(1, 6144, dtype=np.int64)[0]; t.step(at("top", vals={("top", a, 1): w2})); d = chal(t, a) - sample_in_ball(challenge(t.mu, word(w2)))
    def differ(x, s):
        one, two = (sum([y["val"] for y in sent["places"] if y["name"] == ("shift", a, x)][i] for sent in t.sent.values()) for i in (0, 1)); e = times(d, s, p).ravel()[coef(n, a, x)]
        return e.any() and ((one - two) % p == e).all()
    return len(t.sent) == n.M and differ("w", n.key().s2) and differ("K", n.key().s1[:3])
def run_kid(n):
    n.group(keys=2, E=1, **FULL)
    def one():
        b, = n.pool(m, lambda s: norms(n.key(n.kids[1]), s, sample_in_ball(challenge(message_rep(n.key().pk, m), s.w1))), gates=0, kid=n.kids[1]); a, g = n.pool(m, "low", gates=1)
        return opened(n, Talk(n, ((a,), (b,)), g, m).until(), b, g)
    return tries(2, one)
def forged(n, how):
    a, g, _ = n.group(**FULL).pool(m2, "sign"); t = Talk(n, ((a,),), g, m2, approve=False) if how == "none" else Talk(n, ((a,),), g, m, mu=message_rep(n.key().pk, m2)); t.msg = m2
    return bool(t.until().signature())
def helpers(n): a, g, _ = n.group(**FULL).pool(m, "low"); return topped(n, Talk(n, ((a,),), g, m, approve=False, to=(1, 4, 5), top=(1, 4, 5)), a)
def two_sets(n):
    a, g, _ = n.group(E=2, **FULL).pool(m, "sign"); b, = n.pool(m, "sign", gates=0, keep=(1, 3)); t = Talk(n, ((a, b),), g, m).until("three")
    return opened(n, t, a, g) and opened(n, t, b, g)
def same_gate(n, how):
    a, b, g, _ = n.group(E=1, **FULL).pool(m, "sign", "sign"); t = Talk(n, ((a,),), g, m)
    if how == "close": t.close(); a, x = n.pool(m, "sign", gates=1); u = t; t = Talk(n, ((a,),), g, m); u.close()
    if how in ("spent", "stop"): t.until("three")
    if how == "stop": t.close()
    u = Talk(n, ((b,),), g, m)
    return opened(n, t.until("three"), a, g) and opened(n, u.until("three"), b, g)
def run_wires(how):
    """The request names other wires. For another order, the true slot of the planted coefficient stands for a right guess."""
    def play(n):
        if how != "order":
            a, b, g, g2 = n.group(**FULL).pool(m, "low", "sign", at=[(0, 0, 0), (0, 1, 0) if how == "lane" else (1, 0, 0)])
            return again(n, Talk(n, ((a,),), g, m, wires={(a, "w1", "w"): (b, "w1", "w", None)}), a, g2, b)
        n.group(**FULL)
        def one():
            a, g = n.pool(m, edge, gates=1, edge=True)
            return refused(n, Talk(n, ((a,),), g, m, wires={(a, "S", "K"): (a, "S", "K", swap(17, slot5(n, a)))}).until(change=pick(0)), a)
        return tries(10, one)
    return play
def late_turn(n):
    """One holder takes the pass of the turn last. All hold the same outputs at the run, so lock 1 meets the shift as under all rules."""
    a, g, _ = n.group(E=1, **FULL).pool(m, lone, turn=False); job = n.second([a[0]]); n.ends(job, to=(1, 2, 3, 4)); n.ends(job, to=(5,))
    return refused(n, Talk(n, ((a,),), g, m).until(change=shifted(a)), a)
def ride(why, **k):
    def play(n):
        a, b, g, g2 = n.group(E=1, **FULL, **RIDE).pool(m, why, "sign"); t = Talk(n, ((a,), (b,)), g, m, **k).until("three")
        if why == "open": return again(n, t, b, g2)
        t.close().prove(b, ("lock 1", a, "K")) if why == "sign" else t.close()
        return again(n, t, b, g2)
    return play
def taken_again(n):
    a, b, g, g2 = n.group(**FULL, **RIDE).pool(m, "low", "sign"); t = Talk(n, ((a,), (b,)), g, m).until("three")
    return topped(n, t, b) and signs(n, b, g2, other(n, b))
def hints_(n, how):
    n.group(E=1, omega=30 if how in ("low", "wide", "sure", "opens") else 38, **FULL)
    for _ in range(80):
        a, g = n.pool(m, "hints", gates=1); s = n.stock(a, m); V = n.low(a, g, s.c, s.w1); sure, d = count(V, s.e, s.w1)
        if how not in ("low", "wide", "sure", "opens") and sure.sum() > 38 or how in ("sure", "opens") and (sure.sum() <= 30 or not d.any()): continue
        t = Talk(n, ((a,),), g, m).until("three"); V, e = t.log["low", a], centre(times(chal(t, a), n.key().t0, Q).ravel()); sure, d = count(V, e, word(t.told["top", a]))      # replies read public values only
        t.step(pick(0, vals={("low", a): {"low": 0 * V + G2, "wide": V + Q * ((sure | d) & (e > 0))}.get(how, V)}))
        if how == "opens": return ("band", a) in t.log and (t.log["band", a] == n.true[g]["m", "G"][d]).all()
        if t.stage == "band": true = t.log["band", a]; t.step(at("band", vals={("band", a): {"band": np.where(e[d] > 0, 0, TOP), "wide band": true - Q * np.sign(e[d])}.get(how, true)}))
        return refused(n, t.until(), a)
def guess(n):
    """A false reply to Low leaves one place in doubt, and the reply to Band is a guess of the gate there. Lock 3 toward the cheater shows its own key on a right guess, and not on a wrong one."""
    a, b, g, g2 = n.group(E=1, **FULL).pool(m, "sign", "sign")
    def fits(x, gate, wrong):
        t = Talk(n, ((x,),), gate, m).until("three"); e = centre(times(chal(t, x), n.key().t0, Q).ravel()); i = np.nonzero(e > 3000)[0]; mine = n.true[gate]["m", "G"][i[[60]]] ^ wrong
        V = np.full(1536, G2); V[i[:55]] = 197; V[i[60]] = e[i[60]] + mine[0]; t.until(change=both(pick(0, vals={("low", x): V}), at("band", vals={("band", x): mine})))
        return (t.log[("lock 3", x), 1] == t.me().own["lock 3", x]).all() if (("lock 3", x), 1) in t.log else None
    return (fits(a, g, 0), fits(b, g2, 1)) == (True, False)
def guess_low(n):
    """A false pick of a refused attempt, with a wrong guess for the reply to Low. A right guess would have to hit all 1,536 values."""
    a, g, _ = n.group(E=1, **FULL).pool(m, "z"); t = Talk(n, ((a,),), g, m).until("three"); t.step(pick(0, vals={("low", a): np.full(1536, G2)}))
    return (("lock 2", a), 1) in t.log and (t.log[("lock 2", a), 1] == t.me().own["lock 2", a]).all()
def earlier(n):
    a, b, d, g, _ = n.group(E=1, **FULL).pool(m, "low", "sign", "sign"); t = Talk(n, ((a, b), (d,)), g, m).until("three"); t.step(at("three", then=("next",))); t.until("three"); one = opened(n, t, d, g); t.step(pick(1, 0))
    return one and opened(n, t, b, g)
def untested(n):
    a, b, g, _ = n.group(**STAGED, **FULL).pool(m, "z", "low")
    return refused(n, Talk(n, ((a, b),), g, m).until(change=both(at("marks w", then=("on", (1,))), pick(0))), a)
def second_pick(n):
    a, b, g, _ = n.group(**FULL).pool(m, "sign", "sign"); t = Talk(n, ((a, b),), g, m).until("low"); t.step(at("low", then=("pick", (0, 1))))
    return opened(n, t, a, g) and opened(n, t, b, g)
def early(n):
    a, b, g, g2 = n.group(E=1, form="bare", **FULL, **RIDE).pool(m, "sign", "low", keep=(2, 3)); t = Talk(n, ((a,), (b,)), g, m).until("three"); t.prove(b, ("lock 1", a, "K"))
    u = Talk(n, ((b,),), g2, m2).until("three"); t.step(at("three", then=("next",)))
    return twice(n, t, u, b, b, "w")
def false_top(n):
    n.group(E=1, **FULL)
    def one():
        a, g = n.pool(m, lambda s: norms(n.key(), s, sample_in_ball(challenge(message_rep(n.key().pk, m), s.w1 ^ np.eye(1, 1536, dtype=np.int64)[0]))), gates=1)
        t = Talk(n, ((a,),), g, m); w = t.now["top", a].copy(); w[0] ^= 1; t.step(at("top", vals={("top", a): w}))
        return opened(n, t.until("three"), a, g)
    return tries(2, one)
def wrapped(n, how=None):
    a, g, _ = n.group(chain=how == "diff", **FULL).pool(m, lowK); t = Talk(n, ((a,),), g, m).until("three"); true, shown = true_marks(n, t, a), marks(n, t, a)
    if how == "xor" and ("sum", ("mark", a, "K")) in t.log: d = (t.log["sum", ("mark", a, "K")][0][:15] + t.log["sum", ("mark", a, "F")][0]) % 2; shown = d.any() and (d == true[:15] ^ true[17:]).all()
    if how == "diff":
        x = ("chain", a); d = B.lm((t.log["sum", (x, 1)][0] + t.log["sum", (x, 2)][0]) % 2, inverse(B, (t.held[x, 2] + t.me().own[x]) % 2)).ravel(); shown = not d[32:].any() and np.array_equal(d[:32], true)
    t.close().prove(n.true[a]["K"], ("refused", a))
    return shown and n.serves(a)
def no_secret(n, t, a):
    """The keys of lock 1 from the label alone."""
    for W in (B, Pp): x = ("lock 1", a, W.name); t.fix[x, 2] = rnd(W.mod, (W.e, W.w), bytes(32), "lockkey", t.kid, t.sent[1]["g"], x, W.name, 2, b"")
    t.hear(t.sent, True)
def one_label(n):
    a, b, g, _ = n.group(E=2, **FULL).pool(m, "z", "low"); t = Talk(n, ((a, b),), g, m).until("three"); t.fix[("lock 1", b, "K"), 2] = t.held[("wrap", a), 2]; t.hear(t.sent, True)
    return opened(n, t, b, g)
def old_key(n):
    """The key of the joint lock of an earlier run opens the joint lock of a later one."""
    n.group(E=1, joint=True, **FULL); x = (("joint", 0, "P"), 2)
    def one():
        a, b, g, g2 = n.pool(m, "low", lone); t, u = Talk(n, ((a,),), g, m).until("three").close(), Talk(n, ((b,),), g2, m); u.fix[x] = t.held[x]
        return refused(n, u.until(change=shifted(b)), b)
    return tries(2, one)
def staged_again(n):
    a, g, g2 = n.group(**STAGED, **FULL).pool(m, "z"); t = Talk(n, ((a,),), g, m).until("three").close(); b, = n.pool(m2, None, gates=0, carry={0: n.true[a]["K"]})
    return twice(n, t, Talk(n, ((b,),), g2, m2).until("three", at("marks w", then=("on", (0,)))), a, b, "K")
def other_close(n):
    x, a, b, g, g2, g3 = n.group(**FULL, **RIDE).pool(m, "low", "low", "sign", gates=3); u = Talk(n, ((x,), (b,)), g3, m2); t = Talk(n, ((a,), (b,)), g, m).until("three").close(); u.close()
    return again(n, t, b, g2)
def old_proof(n, more=1):
    """A key of an earlier run frees an attempt that waits for a later one. With more, a K still waits for the earlier run, so its keys stay."""
    *a0, a, b, a2, g, g2, g3 = n.group(E=1 + more, **FULL, **RIDE).pool(m, *["z"] * more, "sign", "sign", "low", gates=3); t = Talk(n, ((*a0, a), (b,)), g, m).until().close(); t.prove(b, ("lock 1", a, "K"))
    u = Talk(n, ((a2,), (b,)), g2, m).until("three").close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, u, b, g3)
def proves(want, i, lock, then=None, key=None, **c):
    """The marks at position i show, and a proof on another lock frees its K."""
    def play(n):
        xs = n.group(**FULL, **c).pool(m, *want); t = Talk(n, (xs[:len(want)],), xs[-1], m).until("three"); shown = marks(n, t, xs[i]) or t.clear(xs[i], "y")
        if then: t.step(then)
        t.close().prove(n.true[xs[i]]["K"], (lock[0], xs[lock[1]] if lock[0] != "joint" else 0) + lock[2:], key=key)
        return shown and n.serves(xs[i])
    return play
def frees(lock, key=None, E=1, **c):
    """A Top that rides opens, and a proof on another lock frees its attempt."""
    def play(n):
        a, b, g, g2 = n.group(E=E, **FULL, **RIDE, **c).pool(m, "low", "sign"); t = Talk(n, ((a,), (b,)), g, m).until("three").close(); t.prove(b, (lock[0], a if lock[0] != "joint" else 0) + lock[1:], key=key)
        return again(n, t, b, g2)
    return play
def far_block(n):
    a, b, d, g, g2 = n.group(E=1, **FULL, **RIDE).pool(m, "sign", "low", "sign"); t = Talk(n, ((a,), (b,), (d,)), g, m).until("three"); t.step(at("three", then=("next",))); t.until("three").close().prove(d, ("lock 1", a, "K"))
    return again(n, t, d, g2)
def timed(n):
    """The play reads the place at which the comparison stops, with no noise."""
    a, g, _ = n.group(**FULL).pool(m, onlyK); t = Talk(n, ((a,),), g, m).until("three"); shown = marks(n, t, a); t.close(); key = bytearray(576)
    while True:
        r = t.prove(n.true[a]["K"], ("refused", a), key=bytes(key))[0]
        if r is None or r is False: return False
        if r is True: return shown and n.serves(a)
        key[r] ^= 1
def timed_many(n):
    """The K of 49 positions in two blocks wait on lock 1 of the first position. Each false proof drops one of them and shows one more set bit of the key, which then frees a K whose marks have shown.
    The key has 72 bits here, and the count of false proofs is that of its set bits."""
    a, *xs, b, g = n.group(E=1, cap=25, **FULL).pool(m, "low", *[None] * 24, "low", *[None] * 23, onlyK, gates=1); t = Talk(n, ((a, *xs[:24]), (*xs[24:], b)), g, m).until("three")
    t.step(at("three", then=("next",))); shown = marks(n, t.until("three"), b); ones = t.me(2).own["lock 1", a, "K"].sum(); t.close(); key = bytearray(576)
    for i, x in enumerate(xs):
        r = t.prove(n.true[x]["K"], ("lock 1", a, "K"), key=bytes(key))[0]
        if r is None or r is False: return False
        if r is True: break
        key[r] ^= 1
    noted.update(proofs=i, bits=ones)      # the set bits of the true key, for the printed count
    return shown and t.prove(n.true[b]["K"], ("lock 1", a, "K"), key=bytes(key))[0] is True and n.serves(b)
def picked_K(n): a, g, _ = n.group(**FULL).pool(m, "sign"); Talk(n, ((a,),), g, m).until(); return n.serves(a)
def restarted(n):
    """All holders restart after a release. With the rule dropped, items come back as they were stored at the pass of their batch. The cheater keeps such a copy in any case."""
    a, g, g2 = n.group(**FULL).pool(m, "sign"); mine = copy.deepcopy((n.h[1].items, n.h[1].wires)); t = Talk(n, ((a,),), g, m).until(); [h.restart() for h in n.h.values()]; n.h[1].items, n.h[1].wires = mine
    return key_(n, t, Talk(n, ((a,),), g2, other(n, a)).until(), slice(0, 5))
def resumed(n):
    """After a restart the stored key and lock key sign on new batches, and no old item serves."""
    a, g, g2 = n.group((), E=1, **FULL).pool(m, "sign"); [h.restart() for h in n.h.values()]; old = signs(n, a, g, m, lies=False); b, g, _ = n.pool(m, "sign")
    return not old and signs(n, b, g, m, lies=False)
def counted(n):
    """Passes with as many hints as the bound allows, and with one more."""
    n.group((), E=1, omega=38, **FULL); good = True
    for i in range(8):
        a, g = n.pool(m, lambda s: s.why in ("sign", "hints") and s.hint.sum() == 38 + i % 2, gates=1); t = Talk(n, ((a,),), g, m, lies=False).until()
        good &= t.signature() == n.stock(a, m).sig; tally["Band"] += ("band", a) in t.log; tally["passes at a lowered bound"] += 1
    return good
def noise(n):
    a, g, _ = n.group((), **FULL).pool(m, "sign"); t = Talk(n, ((a,),), g, m, lies=False); t.noise = 1; sig = t.until().signature()
    return sig is not None and not verify(n.key(), sig, m)
def panel_open(n):
    a, g, _ = n.group(**HALF).pool(m, "z"); return refused(n, Talk(n, ((a,),), g, m, panel=(1, 4, 5)).until(change=pick(0)), a)


def walk(steps, **c):
    """A coordinator that moves at random. Gives the claims on rounds that fail, read on true values. It proves only keys that have shown, which it tells by the values of the keepers."""
    def play(n):
        n.group(**c); c_, rng, atts, gates, talks, jobs, bad = n.c, n.rng, [], [], [], [], set()
        tops, shifts, lows, marked, gone, out = {}, {}, {}, set(), set(), set()
        any_, some = lambda xs: xs[rng.integers(len(xs))], lambda xs: tuple(x for x in xs if x == 1 or rng.random() < 0.97)
        def look(t):
            for a in {a for b in t.blocks for a in b}:
                T = n.true[a]
                if topped(n, t, a): tops.setdefault(a, set()).add(id(t))
                if ("top", a) not in t.told: continue
                ch, s = chal(t, a), n.stock(a, t.msg); true = (word(t.told["top", a]) == s.w1).all()
                if ("shift", a, "w") in t.log and (t.log["shift", a, "w"] == (T["zeta", "w"] + times(ch, n.key().s2, p).ravel()[coef(n, a, "w")]) % p).all(): shifts.setdefault(a, set()).add(id(t))
                if ("mark", a, "y") in t.log and ("shift", a, "K") in t.told:
                    S, tab = T if ("zeta", "K") in T else n.true[T["K"]], (np.arange(37 * 32).reshape(1, 37, 32) + t.told["shift", a, "K"][:, None, None] + 196) % p < 393
                    N = S["N", "K"] if ("N", "K") in S else S["A", "K"][:, :, None] * S["B", "K"][:, None]
                    if (t.log["mark", a, "y"][-32:-15] == ((N * tab).sum((1, 2)) + S["lam", "K"]) % 2).all() and t.log["mark", a, "y"].sum() < 7: marked.add(a)
                if opened(n, t, a, t.gate): lows.setdefault(t.gate, set()).add((a, id(t))); bad.update(["Low on a refusal"] * (not true or s.why in ("low", "z")))
                if t.z(a) is not None and (t.z(a) == centre(T["y"] + times(ch, n.key().s1, Q))).all(): out.add(a); bad.update(["false release"] * (not true or s.why != "sign"))
            bad.update(["second Shift"] * any(len(x) > 1 for x in shifts.values()) + ["second Low"] * any(len(x) > 1 for x in lows.values()) + ["K again"] * bool(marked & gone) + ["Shift off its Top"] * any(tops.get(a, x) - x for a, x in shifts.items()))
        for _ in range(steps):
            ready = lambda xs, state, odd: [x for x in xs if all(x in h.items and (h.items[x].state == state or rng.random() < odd) for j, h in n.h.items() if j > 1)]
            move = rng.integers(13) if len(ready(atts, "ready", 0)) > 3 and ready(gates, "free", 0) else 0
            if move == 0:
                Ks = [T for a in atts for T in [n.true[a]["K"]] if all(T in h.items for h in n.h.values()) and (a in shifts or rng.random() < 0.1)]; old = {0: any_(Ks[-8:])} if Ks and rng.random() < 0.6 else {}
                job = n.first((), n.parts([(m, None)] * len(old) + [(m, any_(["sign", "sign", "low", "z"])) for _ in range(3)], old), (0, 1), c_["rot"][rng.random() < 0.2]); jobs.append(job)
                if job.wires: gone |= {a for a in atts if n.true[a]["K"] in old.values()}; atts += job.made["A"]; gates += job.made["G"]
                if job.wires and rng.random() < 0.8:
                    n.ends(jobs.pop())
                    if c_["turn"]: jobs.append(n.second([job.dg])); n.ends(jobs.pop()) if rng.random() < 0.8 else 0
            elif move == 1 and jobs: job = jobs.pop(rng.integers(len(jobs))); [n.ends(job, rng.random() < 0.8, [j]) for j in n.h]
            elif move == 2 and c_["turn"]: jobs.append(n.second([any_(atts)[0]]))
            elif move in (3, 4):
                live = ready(atts[-24:], "ready", 0.5)[-9:] or atts; live = [a for a in live if n.true[a]["keep"] == n.true[live[-1]]["keep"] or rng.random() < 0.05]; xs = [live[i] for i in rng.permutation(len(live))[:4]]; cut = rng.integers(1, 3)
                g = any_(ready(gates[-12:], "free", 0.5)[-3:] or gates); t = Talk(n, tuple(b for b in (tuple(xs[:cut]), tuple(xs[cut:3]), tuple(xs[3:])) if b), g, any_([m, m, m2]), S=tuple(int(x) + 1 for x in rng.permutation(5)[:3]), to=some(n.h))
                t.gate = g; talks.append(t); look(t)
            elif move < 10 and (live := [t for t in talks if t.stage not in (None, "end")]):
                t = any_(live[-3:]); b = t.b; i = int(rng.integers(len(t.blocks[b])))
                lie = any_([None, None, None, shifted(any_(t.blocks[b]), "wKF"), pick(i, b), pick(min(i, len(t.blocks[max(b - 1, 0)]) - 1), max(b - 1, 0)), at("three", then=("next",)), at("marks w", then=("on", (i,)))])
                for _ in range(rng.integers(1, 5)):
                    if t.stage not in (None, "end"): t.step(lie, some(t.sent)); look(t); lie = lie if t.b == b else None
            elif move == 10 and talks: [n.h[j].close(run=r) for t in talks[-6:] if rng.random() < 0.5 for j, r in t.all.items() if rng.random() < 0.9]
            elif talks and (t := any_(talks[-5:])).held:
                for lock, g in [k for k in t.held if len(k) == 2 and k[1] in t.all and k[1] > 1 and np.array_equal(t.held[k], t.me(k[1]).own.get(k[0]))]:      # keys that have shown
                    for x in [x for a in atts for x in (a, n.true[a]["K"]) if x in n.h[g].items and n.h[g].items[x].state == "waits" and rng.random() < 0.5]: t.prove(x, lock, [g])
        if not n.drop: tally.update({"w runs": len(talks), "w opened low parts": len(lows), "w releases": len(out), "w carried parts": len(gone)})
        return bad
    return play
