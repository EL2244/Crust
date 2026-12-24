"""Moves that reach the key of Yedoma for large groups in fewer rounds (proofs/exact-large-rounds.md, section 5): masks for Fetch that stay with K, and limit 2.

Run:  python3 exact_large_rounds_keys.py        (about seven minutes)
Plays on points take the toy of _exact_large_rounds.py: seven parties, ideal key generation, batches and turns, and real steps after the message.
Parties 0 and 1 are corrupt keepers beside the coordinator, and party 2 is the third keeper. A copy is a new process on its old memory.
Plays on values draw only what such runs show, on the same key, with challenges drawn uniformly in place of hashed.
A move draws attempts and messages until the standard's passes end as it needs, and on a full turn most parts K have a first coefficient planted four under the bound.
Only this draw, the stated secrets and the test of the gain read true values.
"""
import sys

from _exact_large_rounds import *
from _large_rings import echelon

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
def tell(**new):
    def move(told, log):
        for k in told:
            if k[0].replace(" ", "_") in new: told[k] = new[k[0].replace(" ", "_")](told[k], log, k)
    return move


FULL, STAGED, BAD = ("full", "wKF", True), ("none", "", False), (0, 1)
row = lambda c, i: np.concatenate([-c, c], -1)[..., 256 + i - np.arange(256)]      # (c s)[i] = <row, s>
chal = lambda g, top, m: sample_in_ball(challenge(message_rep(g.pk, m), word(top)))
tee = lambda g: (g.t1 << 13) + g.t0
def divide(x, c):      # x / c in the ring modulo q
    return intt(ntt(x) * np.array([pow(int(v), -1, Q) for v in ntt(c)]) % Q)
def unmix(g, v):      # the y with A y = v, from the first five rows
    out, V = np.zeros((5, 256), np.int64), ntt(v[:5])
    for i in range(256): out[:, i] = echelon(np.c_[g.A[:5, :, i], V[:, i]], Q, range(5))[0][:, 5]
    return centre(intt(out))
def forges(g, s1):
    """From a guess of s1 and public values: a signature on a message that nobody approved, for the stock verifier."""
    s1 = centre(s1); s2 = centre(tee(g) - g.mv(s1))
    if max(abs(s1).max(), abs(s2).max()) > 4: return False
    thief, rng = Box(**(vars(g) | dict(s1=s1, s2=s2))), np.random.default_rng(1)
    while True:
        o = Maker.stock(thief, rng.integers(-G1 + 1, G1 + 1, (5, 256)), b"not approved")
        if o.sig: return g.verify(o.sig, b"not approved")


print("Masks for Fetch on K, in the staged form with no turn: honest runs, one attempt at a time, and a reader of public replies")
def reader(seed, drop):
    g, ready, free, gates, last, eq, sigs, used_all = Group(seed, *STAGED), [], [], [], {}, [[], [], []], 0, 0
    while True:
        while len(ready) < 8: ready += g.attempts(carry=tuple(free)); free = [x for x in free if g.state(x) == {"free"}]
        gates = gates or g.gate(); m = b"message %d" % used_all
        out, log, _, o = g.sign(tuple((a,) for a in ready[:8]), gates.pop(), m, drop=drop); sigs += o is not None and g.verify(g.signature(o), m)
        used = [a for a in ready if g.state(a) != {"ready"}]; ready = [a for a in ready if a not in used]; used_all += len(used)
        for a in used:
            K = g.mem[0][a].K; c, reply, lines = chal(g, log["top", a], m), log["fetch", "K", a][-1], g.mem[0][K].slots.map      # the last slot is empty, so Fetch reads the lines (h, 0)
            if K in last:
                for i in np.nonzero(lines % 64 == 0)[0]: eq[i // 256].append(np.r_[row(c - last[K][0], i % 256), reply[lines[i] // 64] - last[K][1][lines[i] // 64]])
            last[K] = c, reply
            if g.state(K) == {"free"}: free.append(K)
        if min(map(len, eq)) > 256:
            got = [echelon(np.array(x), p, range(256)) for x in eq]
            if all(len(piv) == 256 for _, piv in got): return sigs, used_all, all(((x[:256, 256] - s) % p == 0).all() for (x, _), s in zip(got, g.s1))
lost, kept = [reader(seed, ("masks of Fetch",)) for seed in (21, 22, 23)], reader(21, ())
say("masks that stay with K", all(x[2] for x in lost), f"{', '.join(str(x[0]) for x in lost)} signatures, on {', '.join(str(x[1]) for x in lost)} attempts, give the three polynomials of s1 under K")
say("  control", not kept[2], f"with masks of the attempt {kept[0]} signatures on {kept[1]} attempts give as many equations, and they are false")

g = Group(31, *FULL); EDGE = G1 - BETA - 4; g.parts("K", plant=EDGE); count = iter(range(10**9))
failing = lambda a, m: np.abs(g.ref(a, m).z) >= G1 - BETA
def draw(*why, fit=lambda *a: True):
    """New attempts on parts K with a first coefficient four under the bound, two gates and a message."""
    while True:
        if min(sum(x[2] // 4 == s for x in g.free["K"]) for s in (0, 1)) < 4: g.parts("K", plant=EDGE)
        atts = g.attempts()
        for m in (b"m%d" % next(count) for _ in range(20)):
            got = []
            for w in why: got += [a for a in atts if a not in got and g.ref(a, m).why == w and fit(a, m)][:1]
            if len(got) == len(why): return (*got, *g.gate(), m)
def carry(K, why):
    """A later batch that carries K, until its attempt ends as asked on some message. None if a holder refuses."""
    while True:
        for j in BAD: g.mem[j][K].state = "free"
        new = g.attempts(carry=(K,))
        if new is None: return None, None
        b = next(x for x in new if g.mem[0][x].K == K); m = next((x for x in (b"m%d" % next(count) for _ in range(20)) if g.ref(b, x).why in why), None)
        if m: return b, m
        for j in ALL: g.close(j, b)
def marked(log, a, m):      # the marks of K are true, and one is 1
    K = g.true[g.true[a].K]; true = K.root * failing(a, m)[:3].ravel()[K.place]
    return ("mark y", a) in log and true.any() and (log["mark y", a][:17] == true).all()

print("One copied keeper beside two corrupt ones, under all rules")
def thrice(copied):
    a, gate, gate2, m = draw("z", fit=lambda a, m: failing(a, m).sum() == failing(a, m)[0, 0] == 1); K, shown, first, resume = g.mem[0][a].K, 0, a, g.copy(2)
    for use in range(3):
        log = g.sign(((a,),), g.gate()[0] if use else gate, m, move=tell(), bad=BAD)[1]; shown += marked(log, a, m)
        if copied: resume()
        g.close(2, first); a, m = carry(K, ("z",) if use < 2 else ("sign",))
        while a and use < 2 and not failing(a, m)[0, 0]:
            for j in ALL: g.close(j, a)
            a, m = carry(K, ("z",))
        if a is None: return shown, False
    o = g.sign(((a,),), g.gate()[0], m, eager=1)[3]
    return shown, o is not None and g.verify(g.signature(o), m)
x, y = thrice(True), thrice(False)
say("a kept part", x == (3, True) and y == (1, False), "with one copy, resumed after each run, the marks of one K show in three runs, and a fourth signs on it; with no copy the keeper refuses the second batch")
def rides(copied):
    a, b, gate, gate2, m = draw("low", "sign"); resume = g.copy(2)
    log = g.sign(((a,), (b,)), gate, m, move=tell(), rounds=3, chain=True, ride=True, bad=BAD)[1]; top = word(log["top", b])
    if copied: resume()
    for j in BAD: g.mem[j][b].state = "ready"
    n = next(x for x in (b"m%d" % next(count) for _ in range(99)) if g.ref(b, x).why == "sign"); o = g.sign(((b,),), gate2, n, eager=1)[3]
    return (top == g.true[b].w1).all(), o is not None and (o.w1.ravel() == top).all() and g.verify(g.signature(o), n)
x, y = rides(True), rides(False)
say("an attempt that rides", x == (True, True) and y == (True, False), "w1 opens on one message, and with one copy the attempt signs another; with no copy the keeper refuses the second run")

def second(drop):
    """A run signs. A copy from the start of the run, with the same fresh bytes, is told other high bits and sends Low and Release again."""
    a, gate, _, m = draw("sign"); resume = g.copy(2); out, log, _, o = g.sign(((a,),), gate, m, drop=drop, eager=1, bad=BAD)
    if ("band", a) in log: return second(drop)
    resume(); me = Party(g, 2, log["request"], drop, log["party"][2].fresh); run = me.go(55); run.send(None)
    top = log["top", a].copy(); top[0] ^= 1; run.send({("told top", a): top}); three = run.send(log["told"][1])
    four = run.send({("call", 0): np.array([0]), ("told low", 0, 0): np.full(1536, G2)}); run.close()
    def bare(sent, name):      # less the pads with corrupt parties and the values under the keys that the first run has shown
        x = next(x for x in sent if x.name == (name, a)); pads = sum(pad(Qq, x.shape, 2, l, x.name, x.view, g.mem[l]["pair"][2]) for l in BAD)
        return (x.msg - pads - stream(Qq, x.shape, x.g, x.name, 2, [log["held"][n, 2] for n in x.used])) % Q
    L, w = lambda slot: int(wt(Qq, (0, 1, 2, 6), slot)[2][0]), wt(Qq, (0, 1, 2), 0)
    def value(d, name):      # the copy's point from the difference of two terms, and the value from three points
        point = divide(d.reshape(-1, 256) * pow(L(0), -1, Q) % Q, chal(g, top, m) - o.c)
        return sum(int(w[j][0]) * (getattr(g.mem[j]["key"], name) if j in BAD else point) % Q for j in (0, 1, 2)) % Q
    s2 = value(bare(three, "low") - bare(log["sent"][2][2], "low") + L(g.mem[0][a].s) * ((word(top) - word(log["top", a])) * pow(16, -1, Q) % Q) % Q, "q2")
    return forges(g, unmix(g, tee(g) - s2)), forges(g, value(bare(four, "z") - bare(log["sent"][3][2], "z"), "q1"))
BOTH = ("digest of a key", "digest of a hidden pad")
x, y = [any(second(d)) for d in ((), BOTH[:1], BOTH[1:])], second(BOTH)
say("a hidden place on a second view", not any(x) and all(y), "the copy's two messages of Low, or of Release, give its point of the key and a forgery if neither the keys of locks nor its pad with the other honest member of the panel read the digest; the move fails under all rules and with one of the two dropped")

def challenges(rng, n):
    c = np.zeros((n, 256), np.int8); np.put_along_axis(c, np.argpartition(rng.random((n, 256)), 49, 1)[:, :49], rng.choice(np.array([-1, 1], np.int8), (n, 49)), 1)
    return c
def inside(A, b, scale=False):
    """A point s with A s >= b, near the middle of this set, rounded: Newton steps on a barrier that hardens. With scale, its length is first set to that of a key."""
    A, s = A.astype(float), np.zeros(256)
    cost = lambda v, tau: np.exp(np.clip((b - 0.5 - A @ v) / tau, -60, 60)).sum() + v @ v / 13.3
    for tau in (30, 10, 3, 1, 0.3, 0.1):
        for _ in range(10):
            w = np.exp(np.clip((b - 0.5 - A @ s) / tau, -60, 30)); k = w > 1e-9
            d = np.linalg.solve((A[k].T * w[k]) @ A[k] / tau**2 + np.eye(256) / 6.67, A[k].T @ w[k] / tau - s / 6.67); t = 1.0
            while cost(s + t * d, tau) > cost(s, tau) and t > 1e-4: t /= 2
            s = s + t * d
            if abs(t * d).max() < 1e-3: break
    if scale: s = min((s * t * 41.3 / np.linalg.norm(s) for t in np.linspace(0.85, 1.15, 61)), key=lambda v: ((v - np.rint(v))**2).sum() / (v @ v))
    return np.rint(s).astype(np.int64)
def from_marks(poly, n, one=True):
    """A K with one live slot, at a coefficient of this polynomial ten under the bound, shows n marks, and a last run releases it."""
    rng = np.random.default_rng(poly); at = rng.integers(256); y = rng.integers(-G1 + 1, G1 + 1, (3, 256)); y[abs(y) > G1 - 513] = 0; y[poly, at] = G1 - BETA - 10
    c = challenges(rng, n); places = np.full(n, at) if one else rng.integers(0, 256, n)
    mark = np.array([row(c[k], places[k]) @ g.s1[poly] >= 10 for k in range(n)])
    while True:
        last = challenges(rng, 1)[0]; z = y + centre(times(last, g.s1[:3], Q))
        if abs(z).max() < G1 - BETA: break
    k, i = np.unravel_index(abs(z).argmax(), z.shape); A, gap = row(c - last, i), G1 - BETA - z[k, i]      # the place and the bound, from the release
    return k == poly and (inside(np.where(mark[:, None], A, -A), np.where(mark, gap, 1 - gap), True) == g.s1[k]).all()
rate, rare = (1 - 2 * BETA / G)**1536, 768 * 2 * 21 / 2**20 * (1 - 1024 / 2**20)**767
x, y = [from_marks(k, 16000) for k in range(3)], from_marks(0, 16000, False)
say("what a freed K gives (on values)", all(x) and not y, f"16,000 marks of one slot, each with one resumption, and a release give a polynomial of s1, on three parts K for {sum(x)} of the 3 polynomials under K; marks show in {rate:.2f} of the uses, and one K in {1 / rare:.0f} has one live slot, within ten of the bound; marks at places that change, as on parts that serve once, give none")

print("The lock key and the fresh bytes of the third keeper are known")
def known(key, fresh):
    def other(n, j, held, log):
        if j == 2 and n[0] in ("lock 1", "wrap", "lock 2", "lock 3"):
            R = Qq if n[0] in ("lock 2", "lock 3") else Pp if n[-1] == "p" else B
            return lock_key(R, g.mem[2]["own"] if key else bytes(32), g.kid, *log["party"][0].log["label", n], 2, log["party"][2].fresh if fresh else bytes(32))
    return dict(other=other, move=tell(call=lambda e, log, k: 0 * e, told_low=lambda e, log, k: 0 * e + G2), bad=BAD)
def opens(*k):
    a, gate, _, m = draw("low"); out, log, _, o = g.sign(((a,),), gate, m, eager=1, **known(*k)); t = g.true[a]
    V = ((G2 - centre(g.mv(t.y) - G * t.w1.reshape(6, 256)) + times(g.ref(a, m).c, g.s2, Q)).ravel() + g.true[gate]) % Q
    return (log["low", a] == V).all() or (o.z == g.ref(a, m).z).all(), (log["low", a] == V).all() and (o.z == g.ref(a, m).z).all()
x, y = opens(True, True), [opens(*k)[0] for k in ((True, False), (False, True))]
say("each lock opens", x[1] and not any(y), "V and z open on an attempt that fails on its low part; with one of the two secrets neither opens")
def reused(*k):
    """A release shows the gate, so V at a second position gives its z. This position fails on its low part, so a true proof frees its K, and a second run releases it."""
    a, b, gate, gate2, m = draw("low", "low"); fix = known(*k); out, log, _, o = g.sign(((a, b),), gate, m, eager=2, **fix)
    ca, cb = chal(g, log["top", a], m), chal(g, log["top", b], m); high = lambda x: G * word(log["top", x]).reshape(6, 256)
    mask = log["low", a].reshape(6, 256) - G2 - high(a) + g.mv(o.z) - times(ca, tee(g), Q)
    zb = unmix(g, (G2 + high(b) + mask - log["low", b].reshape(6, 256) + times(cb, tee(g), Q)) % Q)
    b2, n = carry(g.mem[0][b].K, ("low", "z", "sign")); o2 = g.sign(((b2,),), gate2, n, eager=1, **fix)[3]
    return (zb == g.ref(b, m).z).all(), (centre(divide((o2.z - zb)[:3], o2.c - cb)) == g.s1[:3]).all()
x, y = reused(True, True), [any(reused(*k)) for k in ((True, False), (False, True))]
say("two runs", all(x) and not any(y), "one release gives the low part and the response of a second eager position, and a second release on its K gives three polynomials of s1; with one of the two secrets nothing follows")
def from_lows(n, tested=False):
    """n attempts show w1 and w - c s2. A row says that w lies in the cell of w1, and only values near an end of a cell tell anything. Cell 0 is left out."""
    rng, W, rows = np.random.default_rng(9), 300, [[] for _ in range(6)]
    for _ in range(n // 10000):
        c = challenges(rng, 10000)
        for k in range(6):
            e = rng.binomial(10000 * 256, 15 / 16 * 2 * W / G); who, i, up, slack = rng.integers(0, 10000, e), rng.integers(0, 256, e), rng.integers(0, 2, e), rng.integers(0, W, e)
            A = np.take_along_axis(np.concatenate([-c[who], c[who]], 1), 256 + i[:, None] - np.arange(256), 1)
            r = np.where(up, G2 - slack, 1 - G2 + slack) - A.astype(np.int64) @ g.s2[k]      # what shows
            b = np.where(r > 0, r - G2, 1 - G2 - r); use = abs(r) < G2 - BETA if tested else b > -90
            rows[k].append((np.where(r[use, None] > 0, -A[use], A[use]), b[use]))
    s2 = np.array([inside(*(np.concatenate(x) for x in zip(*t))) for t in rows[:5]])
    return forges(g, unmix(g, tee(g)[:5] - s2))
x, y, z = from_lows(500000), from_lows(100000), from_lows(500000, True)
say("refused low parts (on values)", x and not y and not z, "500,000 attempts that open with no test, in runs whose fresh bytes are all known, give s2, then s1 and a forgery, and 100,000 do not; the rows that pass the standard's test on the low part give nothing")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
