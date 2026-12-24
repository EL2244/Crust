"""Yedoma on seeds: what a copied process or a repeated salt shows beside good parties (security/randomness-seeds.md, proofs/resets-seeds.md Table 4).

Run: python3 randomness-yedoma-copy.py   (about two minutes)
Holders run on messages, by _yedoma_copy.py, whose head says what is real and what is ideal. A copy is a new process on the old store and the old
bytes, or in fetched() a snapshot after the pass. The moves read messages, public values and the stores of cheaters. Honest points are read only by
the ideal places, by World.release and World.slots, which stand for an honest run after the message and for the sorting of a batch, and for the
judges World.falls and World.true. A key counts as recovered if it equals s1 and signs a new message for OpenSSL's verifier. A line runs on the
plain form unless it names the sealed form, under all rules or with a rule left out. Brackets at its end name the test at which a party stopped.
"""
import copy

from cryptography.hazmat.primitives.asymmetric import mldsa

from _yedoma_copy import *

PLAIN, SEALED, FRESH, WIDE = Form(), Form(True), Form(True, fresh=True), Form(True, wide=True)
@lru_cache(None)
def without(rule, fresh=False): return Form(True, (rule,), fresh)
def accepted(pk, message, sig):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message); return True
    except Exception: return False


class World:
    """n holders with a set-up and a key that they have generated. C is the set of cheaters."""

    def __init__(w, n, f, form):
        w.n, w.f, w.form, w.C, w.rng, w.kem = n, f, form, set(), np.random.default_rng(n), Kem()
        w.lasting, w.fresh = [Box(d=w.rng.bytes(64), kappa=w.rng.bytes(32)) for _ in range(n)], [w.rng.bytes(64) for _ in range(n)]
        w.disk, w.set_up = relay_set_up({j: set_up(j, n, f, w.lasting[j], w.fresh[j], form, w.kem) for j in range(n)})
        w.made = w.first(keygen, None, H("profile", n, f)); share = {j: p.held["share"] for j, p in w.made.live.items()}
        w.disk = {j: Box(**vars(d) | dict(share=share[j])) for j, d in w.disk.items()}
        s1, s2 = (centre(value({j: getattr(x, k) for j, x in share.items()}, Q)) for k in ("s1", "s2"))
        w.A, w.t = expand_a(share[0].rho), share[0].t; t1 = power2round(w.t)[0]; w.pk = share[0].rho + pack(t1, 10); w.mu = message_hash(w.pk, b"approved")
        w.key = Box(A=w.A, s1=s1, s2=s2, t1=t1)
        assert abs(s1).max() == abs(s2).max() == 4 and ((apply(w.A, s1) + s2) % Q == w.t).all() and (value({j: x.p2 for j, x in share.items()}, P) == s2 % P).all()

    def first(w, program, body, kid=None, until=None):
        """A batch of all holders on new bytes, with its record."""
        kid = kid or w.disk[0].share.kid; live, fresh = {j: Process(d, w.form, j in w.C) for j, d in w.disk.items()}, [w.rng.bytes(64) for _ in range(w.n)]
        t = Talk(live, dict(kid=kid, setup=w.disk[0].name, body=body, salts=[live[j].salt(kid, fresh[j]) for j in live]), program).until(until)
        t.fresh, t.disk = fresh, w.disk
        return t

    def again(w, rec, hit, disk={}, swap={}, own_salt=False, every=False):
        """The cheaters and a copy of hit, or of every holder, on the recorded request. disk: other stores at the start. swap: other stores after the salt."""
        live = {j: Process(disk.get(j, rec.disk[j]), w.form, j in w.C) for j in (range(w.n) if every else w.C | {hit})}
        salts = {j: p.salt(rec.request["kid"], rec.fresh[j]) for j, p in live.items()}
        for j, d in swap.items(): live[j].disk = d
        new = dict(salts=[salts[j] if j == hit else x for j, x in enumerate(rec.request["salts"])]) if own_salt else {}
        return Talk(live, rec.request | new, rec.program, rec)

    def second(w, hit):
        """The set-up again at hit, on its old bytes and on a disk from before its first store. The cheaters move the seed of the set of all good holders."""
        U = frozenset(range(w.n)) - w.C - {hit}; both = set(ends(U, w.n)) <= w.C
        cheat = lambda c: Box(coins={} if both or c not in ends(U, w.n) else {hit: b"other"}, seeds={U: H("other")} if both else {}, tests=False)
        return relay_set_up({j: set_up(j, w.n, w.f, w.lasting[j], w.fresh[j], w.form, w.kem, cheat(j) if j in w.C else None) for j in w.C | {hit}}, w.set_up)[0]

    def pieces(w, disk, label, shape, m): return {U: stream(k, label, shape, m) for c in w.C for U, k in disk[c].seed.items()}      # all that the cheaters hold

    def release(w, rec, attempts):
        y = centre(value({j: p.held["y"] for j, p in rec.live.items()}, Q))
        for a in attempts:
            sig = stock_attempt(w.key, w.mu, y[a])
            if sig:
                assert accepted(w.pk, b"approved", sig)
                return a, sample_in_ball(sig[:48]), sig_decode(sig)[1]

    def slots(w, rec):
        """The vectors b of the low part, by Lemma A5 of proofs/yedoma.md: near places in order, and the place 0 in empty slots."""
        x = ((Q - 1) // 2 - 16 * apply(w.A, value({j: p.held["y"] for j, p in rec.live.items()}, Q))).reshape(-1, 1536) % Q; b = np.zeros((len(x), 26, 64), np.int64)
        for a, row in enumerate(x):
            near = np.flatnonzero((row < 8192) | (row >= Q - 8193)); b[a, np.arange(26), np.r_[near % 64, np.zeros(26 - len(near), np.int64)]] = 1
        more = w.rng.integers(0, P, (w.f,) + b.shape)
        for j, p in rec.live.items(): p.held["b"] = (b + sum(x * (j + 1) ** (i + 1) for i, x in enumerate(more))) % P

    def true(w, rec, j, name): return rec.live[j].held[name]

    def falls(w, s1):
        if s1 is None or (s1 % Q != w.key.s1 % Q).any(): return False
        s1, mu, t1 = centre(s1), message_hash(w.pk, b"never approved"), unpack(w.pk[32:], 10).reshape(K, N)
        while True:
            y = w.rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)); w1 = high(apply(w.A, y)); ct, c = challenge(mu, w1); sig = finish(w.A, t1, w1, ct, c, y + zmul(c, s1))
            if sig: return accepted(w.pk, b"never approved", sig)


def times(a, b, m): return (((a.astype(float) @ (b >> 12).astype(float)).astype(np.int64) % m << 12) + (a.astype(float) @ (b & 4095).astype(float)).astype(np.int64)) % m
def solved(M, y, m):
    """x with M x = y modulo m, by blocks of 64 columns. None if M lacks full column rank."""
    n = M.shape[1]; A = np.concatenate([M, y.reshape(len(M), -1)], 1) % m
    for lo in range(0, n, 64):
        hi = min(lo + 64, n); B, order = A[lo:, lo:hi].copy(), np.arange(lo, len(A))
        for k in range(hi - lo):
            at = np.flatnonzero(B[k:, k])
            if not len(at): return None
            B[[k, k + at[0]]], order[[k, k + at[0]]] = B[[k + at[0], k]], order[[k + at[0], k]]
            B[k + 1:, k:] = (B[k + 1:, k:] - B[k + 1:, k:k + 1] * pow(int(B[k, k]), -1, m) % m * B[k, k:]) % m
        A[lo:] = A[order]; T = np.concatenate([A[lo:hi, lo:hi], np.eye(hi - lo, dtype=np.int64)], 1)
        for k in range(hi - lo):
            T[k] = T[k] * pow(int(T[k, k]), -1, m) % m; u = T[:, k].copy(); u[k] = 0; T = (T - u[:, None] * T[k]) % m
        A[lo:hi, lo:] = times(T[:, hi - lo:], A[lo:hi, lo:], m); u = A[:, lo:hi].copy(); u[lo:hi] = 0; A[:, lo:] = (A[:, lo:] - times(u, A[lo:hi, lo:], m)) % m
    return A[:n, n:]
def preimage(A, v):
    """y with A y = v, from the first five rows."""
    M = np.concatenate([A[:L], ntt(v)[:L, None]], 1)
    for k in range(L):
        M[k] = M[k] * inverse(M[k, k]) % Q; u = M[:, k].copy(); u[k] = 0; M = (M - u[:, None] * M[k]) % Q
    return intt(M[:, L])
WORLDS = {}
def world(n, f, form, C=()):
    w = WORLDS[n, form] = WORLDS.get((n, form)) or World(n, f, form); w.C = set(C)
    return w
def told(name, change): return lambda e: {name: change(e[name])} if name in e else {}
no_tops, UNDO = told("tops", lambda h: 0 * h), pow(-16, -1, Q)
def until_release(w, program, body, attempts): return next((rec, out) for _ in itertools.count() for rec in [w.first(program, body)] for out in [w.release(rec, attempts)] if out)


def leader(w, hit, done=None, every=False):
    """The coordinator picks the turn of hit, whose summand then holds the one hidden piece. The copy is told that no line was kept."""
    rec, (a, c, z) = done or until_release(w, leaders, (8, hit), range(8)); name, h = ("late", hit), rec.log[1].e["tops"]
    u = rec.log[2].e[name] ^ w.again(rec, hit, every=every).until(name, no_tops).bodies()[hit][name]
    seen = w.pieces(rec.disk, ("src", rec.log[0].g, "nonce"), len(h), Q); rest = sum(seen[U] for g in groups(hit, w.n, w.f)[1:] for U in g)
    y = preimage(w.A, u.reshape(-1, K, N)[a] % Q * UNDO % Q) + filled(rest + 8192 + w.f - (h << 20) - GAMMA1 + 1, h, 8)[a]
    return w.falls(divide(z - y, c))
def all_sets(n, f):
    w, good = world(n, f, PLAIN), []
    for hit in range(n):
        done = until_release(w, leaders, (8, hit), range(8))
        for C in sets(n, f):
            if hit not in C: w.C = set(C); good.append(leader(w, hit, done))
    return sum(good), len(good)


def difference(form, fill=True, every=False):
    """Nine attempts among nine, so panel k opens D' of attempt k. Cheaters 2 to 5 fill panel 1 with a copy of 1 and panel 2 with a copy of 6."""
    w = world(9, 4, form, (2, 3, 4, 5) if fill else (2, 3, 4, 8)); rec, (a, c, z) = until_release(w, circulant, 9, [1, 2]); name = ("D", a)
    gap = rec.log[2].e[name] - w.again(rec, 5 * a - 4, every=every).until(name, no_tops).sums()[name]
    return w.falls(divide(z - preimage(w.A, gap.reshape(K, N) * UNDO % Q), c))


def false_rho(n, f, form, C=None, hit=None, every=False):
    """Piece 0 of t opens on other values of rho, until the rows reach the 1,280 unknowns. Gives the count of resumptions."""
    w = world(n, f, form, range(f) if C is None else C); hit, rows, sides, i = f if hit is None else hit, [], [], np.arange(N)
    while sum(map(len, sides)) < 1280:
        rho = H("false", len(sides)); seen = w.again(w.made, hit, every=every).until(("t", 0), told("rho", lambda _: rho)).sums()["t", 0]; d = intt(w.A - expand_a(rho))
        M = np.where(i[:, None] >= i, 1, -1) * d[:, :, (i[:, None] - i) % N]      # [row, column, coefficient of the product, coefficient of s1]
        rows.append(M.transpose(0, 2, 1, 3).reshape(1536, 1280)[:len(seen)]); sides.append(w.t.ravel()[:len(seen)] - seen)
    s1 = solved(np.concatenate(rows), np.concatenate(sides), Q)
    return w.falls(None if s1 is None else s1.reshape(L, N)) and len(sides)


def two_stores(w, hit, how):
    """Round 1 of the recorded key generation on a second store. Two kept squares under one pad give the points of hit, and so all trits."""
    rec = w.made; other = rec.disk if how == "same" else w.second(hit); mine = {c: other[c] for c in w.C}
    t = w.again(rec, hit, **dict(disk=mine, swap={hit: other[hit]}) if how == "swap" else dict(disk=other, own_salt=how == "new name"))
    g, n, x = rec.log[0].g, 2 * CANDIDATES, t.sent[hit].plan[0]
    at = lambda disk, label, j: sum(v * phi(U, j, Q) % Q for U, v in w.pieces(disk, label, n, Q).items() if j not in U) % Q
    move = lambda label: (at(mine, label, hit) - at(rec.disk, label, hit)) % Q; d = move(("src", g, "a"))
    pads = sum(Process(rec.disk[c], w.form, True).pad(hit, 1, g, x) - t.live[c].pad(hit, 1, g, x) for c in w.C)
    gap = (t.sent[hit].body["square"] - rec.log[0].bodies[hit]["square"] - pads) % Q * pow(lagrange(range(1, w.n + 1), 0)[hit], -1, Q) % Q
    point = (gap + move(("mask", g, 1, "square", 0)) - d * d) % Q * inverse(2 * d) % Q
    a = value({hit: point} | {c: at(rec.disk, ("src", g, "a"), c) for c in w.C}, Q); s = trits(a, a * a % Q, rec.log[1].e["cube"])
    return w.falls(((s[:n // 2] + 3 * s[n // 2:]) % Q)[kept(rec.log[2].e["fold"])][:1280].reshape(L, N))
def all_places(n, f):
    """If hit derives the seed, this moves only with a pair key, and the echo holds only if no other seed comes from this pair."""
    w, out, pairs = world(n, f, PLAIN), [0, 0, 0, 0], [set(ends(U, n)) for U in sets(n, f)]
    for C in sets(n, f):
        for hit in set(range(n)) - C:
            w.C, pair = set(C), set(ends(frozenset(range(n)) - C - {hit}, n)); out[2] += 1; out[3] += pair <= C or pairs.count(pair) == 1
            try: out[1] += two_stores(w, hit, "start"); out[0] += 1
            except Stop: pass
    return out


def patterns(old, delta, x):
    """Known bits and values of u under 2^23 with u xor (u + delta mod q) = x."""
    out = set()
    for mask, val in old:
        for wrap in (0, 1):
            a = delta + 8191 * wrap
            c, m, v = (x ^ a) & 0x7FFFFF | wrap << 23, mask, val
            good = c & 1 == 0 and a < 1 << 23
            for i in range(23):
                nxt = c >> i + 1 & 1
                if (a ^ c) >> i & 1 == 0: good &= nxt == a >> i & 1
                elif m >> i & 1: good &= v >> i & 1 == nxt
                else: m, v = m | 1 << i, v | nxt << i
            if good: out.add((m, v))
    return sorted(out)
def pick(x, rng):
    """The next shift for one number: it splits the values that are left, or makes carries that show unknown bits."""
    if len(x.left) > 1: return max(map(int, rng.integers(0, Q, 32)), key=lambda d: len({u ^ (u + d) % Q for u in x.left}))
    (m, v), delta, carry = x.state[rng.integers(len(x.state))] if x.state else (0, 0), 0, 0
    for i in range(23):
        bit = v >> i & 1 if m >> i & 1 else int(rng.integers(2)) if carry is None else 1 - carry
        carry, delta = (bit if m >> i & 1 else None), delta | bit << i
    return delta % Q
def learn(x, delta, seen):
    x.state, x.left = patterns(x.state, delta, seen), set(); x.seen.append((delta, seen))
    if all(bin(m).count("1") >= 17 for m, _ in x.state):
        for m, v in x.state:
            free = [i for i in range(23) if not m >> i & 1]
            x.left |= {y for b in range(1 << len(free)) for y in [v | sum((b >> e & 1) << i for e, i in enumerate(free))] if y < Q and all(y ^ (y + d) % Q == s for d, s in x.seen)}
def absorb(form, most=8):
    """Nine attempts among nine, with no cheater. Dealer 1 enters xi + D' under one mask, and the coordinator picks each D'. Gives the count of resumptions."""
    w = world(9, 4, form); rec = w.first(circulant, 9); name, lanes = ("late", 1), [Box(state=[(0, 0)], seen=[], left=set()) for _ in range(1536)]
    for k in range(1, most + 1):
        delta = np.array([pick(x, w.rng) for x in lanes]); seen = rec.log[3].e[name] ^ w.again(rec, 1).until(name, told(("D", 1), lambda d: (d + delta) % Q)).bodies()[1][name]
        for x, d, s in zip(lanes, delta, seen):
            if len(x.left) != 1: learn(x, int(d), int(s))
        if all(len(x.left) == 1 for x in lanes): return [min(x.left) for x in lanes] == list(w.true(rec, 1, "late")) and k


def notes(form, n, f, program, body):
    """Dealer 1 notes its sums again under other replies to the first coin, with no cheater. Gives numbers and resumptions for each modulus."""
    w = world(n, f, form); rec = w.first(program, body); rid, out, at = rec.log[0].g, [], lambda name: next(x.e[name] for x in rec.log if name in x.e)
    for m, V in w.true(rec, 1, "numbers").items():      # the move reads only the public length of V
        name, count = ("note", 1, m), -(-len(V) // (9 if m == Q else 20)); lam = lambda coin: weights(rid, coin, 1, len(V), m); coins = w.rng.integers(0, Q, (count, 11))
        e = [w.again(rec, 1).until(name, told("coin", lambda _: x)).bodies()[1][name] - at(name) for x in coins]
        got = solved(np.concatenate([lam(x) - lam(at("coin")) for x in coins]), np.concatenate(e), m)
        if got is None or (got.ravel() != V).any(): return None
        out += [len(V), count]
    return out


def coin_ahead(form, hit=1):
    """Among three, cheater 0 holds back round 1. It runs ahead with a copy, opens the first coin, and enters 1,536 numbers whose errors the weights cancel."""
    w = world(3, 1, form, [0]); t = w.first(ties, (0, 1536), until="early"); lam = weights(t.g, w.again(t, hit).until("coin").sums()["coin"], 0, 1536, Q)
    late = t.live[0] = Process(t.disk[0], form, True); late.shift = np.r_[solve(lam[:, :9], -lam[:, 9:].sum(1))[0], np.ones(1527, np.int64)]
    late.join(t.request, ties); t.sent[0] = late.joined(None); t.until()
    return w.true(t, 0, "false") == 1536 and all(w.true(t, j, "passed") for j in (1, 2))


def left_factors(form, hit=1, count=220):
    """Among three, cheater 0 and a copy send Open on other views, under the one x0. Gives the count of resumptions."""
    w = world(3, 1, form, [0]); rec = w.first(products, count); views = [([x.g for x in rec.log[1:]], rec.log[4].e["open"])]
    for k in range(count // 11):
        t = w.again(rec, hit).until("open", told("product", lambda e: (e + k + 1) % Q)); views.append(([x.g for x in t.log[1:]] + [t.g], t.sums()["open"]))
    rows = [np.r_[k[:-1], fmul(k[-1], np.eye(11, dtype=np.int64))].T for k in (factors(g, count) for g, _ in views)]
    got = solved(np.concatenate(rows), np.concatenate([x for _, x in views]), Q)
    return got is not None and (got[:count, 0] == value({j: w.true(rec, j, "left") for j in range(3)}, Q)).all() and len(views) - 1


def carry(form, trials=20):
    """A sealed list enters the digest of its sender, and its next tag toward cheater 0 reads this digest. One number of dealer 1 moves by one."""
    w = world(9, 4, form, [0]); rec = w.first(circulant, 9); name, good = ("late", 1), 0
    for lane in range(trials):
        one = np.eye(1, 1536, lane, dtype=np.int64)[0]; t = w.again(rec, 1).until(("note", 0, Q), told(("D", 1), lambda d: (d + one) % Q)); late, coin = t.log[3:]
        fits = lambda i: t.live[0].tag(1, 0, 6, chain(5, chain(4, late.g, late.e | {name: late.e[name] ^ one * ((2 << i) - 1)}), coin.e)) == t.sent[1].tags[0]
        u = int(w.true(rec, 1, "late")[lane]); good += [i for i in range(23) if fits(i)] == [(u ^ u + 1).bit_length() - 1]
    return good == trials


def fetched(good, count=64):
    """No cheater. A snapshot after the pass is resumed on false high bits. The last slot is empty, so it fetches the coefficients 0, 64, 128 and 192 of each c s2."""
    w = world(3, 1, PLAIN); rec = w.first(leaders, (1, 0)); w.slots(rec); request, seen = dict(kid=rec.request["kid"], mu=w.mu, attempt=0), []
    for p in rec.live.values(): p.approved.add(w.mu)
    snap = copy.deepcopy({j: p for j, p in rec.live.items() if j not in good}); first = Talk(rec.live, request).until()
    seen.append((challenge(w.mu, first.log[0].e["top"])[1], first.log[1].e["fetch"][25]))
    for k in range(count):
        w1 = w.rng.integers(0, 16, (K, N)); t = Talk(copy.deepcopy(snap), request, rec=first).until("fetch", told("top", lambda _: w1)); seen.append((challenge(w.mu, w1)[1], t.sums()["fetch"][25]))
    rows = np.concatenate([zmul(c - seen[0][0], np.eye(N, dtype=np.int64))[:, ::64].T for c, _ in seen[1:]])
    s2 = solved(rows, np.concatenate([(y - seen[0][1]).reshape(K, 4).T for _, y in seen[1:]]), P)
    return s2 is not None and w.falls(preimage(w.A, w.t - centre(s2.T, P)))
def second_start():
    w = world(3, 1, PLAIN); rec = w.first(leaders, (1, 0)); request = dict(kid=rec.request["kid"], mu=w.mu, attempt=0); rec.live[2].approved.add(w.mu)
    return [rec.live[2].start(request) for _ in range(2)]


def say(kind, text, play):
    try: report(kind, text, play())
    except Stop as e: report(kind, text, False, ("", "not recovered (%s)" % e))


three = lambda form: world(3, 1, form, [2])
say("event", "batch, leaders, among three: a copy of the leader is told empty tops; one resumption, one release; key", lambda: leader(three(PLAIN), 1))
for n, f in ((3, 1), (5, 2), (7, 3)):
    k, all_ = all_sets(n, f); report("event", f"the same for each set of cheaters and each copy among {n}: key in {k} of {all_}", k == all_)
say("event", "sealed form with no gate on inputs; key", lambda: leader(three(without("gate on inputs")), 1))
say("event", "sealed form with tags that do not read the view; key", lambda: leader(three(without("tags read the view")), 1))
say("mend", "sealed form", lambda: leader(three(SEALED), 1))
say("mend", "sealed form with fresh inputs", lambda: leader(three(FRESH), 1))
say("event", "sealed form with no good guard; key", lambda: leader(three(SEALED), 1, every=True))
say("event", "batch, circulant code, among nine: four cheaters and a copy open D' on empty tops; one resumption, one release; key", lambda: difference(PLAIN))
say("control", "a good party sits in the panel", lambda: difference(PLAIN, False))
say("event", "sealed form with no gate on panels; key", lambda: difference(without("gate on panels")))
say("mend", "sealed form", lambda: difference(SEALED))
say("mend", "sealed form, where all send D'", lambda: difference(WIDE))
say("event", "sealed form with no good guard; key", lambda: difference(SEALED, every=True))
for n, f in ((3, 1), (4, 1), (5, 2), (9, 4)):
    k = false_rho(n, f, PLAIN); report("event", f"key generation among {n}, with no slots: a piece of t on a false rho; no message; key after {k} resumptions", k == -(-5 * n // 6))
say("control", "among five, a good party sits in the panel", lambda: false_rho(5, 2, PLAIN, (0, 3), 2))
say("event", "among three, sealed form with no gate on panels; key", lambda: false_rho(3, 1, without("gate on panels")))
say("mend", "among three, sealed form", lambda: false_rho(3, 1, SEALED))
say("event", "among three, sealed form with no good guard; key", lambda: false_rho(3, 1, SEALED, every=True))
for n, f in ((3, 1), (5, 2), (7, 3)):
    a, b, c, d = all_places(n, f); report("event", f"set-up again among {n}: a second store passes the echo in {a} of {c} placings of cheaters and copy; with the old salt of key generation, key in {b}", a == b == d)
say("control", "among three, the copy starts on the first store", lambda: two_stores(three(PLAIN), 1, "same"))
say("event", "sealed form with no print in the salt; no message; key", lambda: two_stores(three(without("print")), 1, "start"))
say("mend", "sealed form, the recorded request", lambda: two_stores(three(SEALED), 1, "start"))
say("mend", "sealed form, a request with the new salt", lambda: two_stores(three(SEALED), 1, "new name"))
say("event", "sealed form with no kept print: the store is swapped after the salt; no message; key", lambda: two_stores(three(without("kept print")), 1, "swap"))
say("mend", "sealed form, the same swap", lambda: two_stores(three(SEALED), 1, "swap"))
say("control", "plain form, the same swap", lambda: two_stores(three(PLAIN), 1, "swap"))
k = [absorb(PLAIN) for _ in range(8)]; report("event", f"a dealer alone among nine absorbs chosen D': 1,536 numbers in each of eight batches, after {k} resumptions", all(k))
k = absorb(without("gate on inputs")); report("event", f"sealed form with no gate on inputs: 1,536 numbers after {k} resumptions", k)
say("mend", "sealed form, eight resumptions", lambda: absorb(SEALED))
say("mend", "sealed form with fresh inputs, eight resumptions", lambda: absorb(FRESH))
for form, text in ((PLAIN, "a dealer alone notes its sums under other weights, one attempt among nine"), (without("gate on notes", True), "sealed form with fresh inputs and no gate on notes")):
    k = notes(form, 9, 4, circulant, 1); report("event", "%s: %d numbers modulo q after %d resumptions, %d modulo p after %d" % (text, *k), k)
say("control", "sealed form with sealed inputs and no gate on notes, where the seal for the quotients covers the whole message", lambda: notes(without("gate on notes"), 9, 4, circulant, 1))
say("mend", "sealed form", lambda: notes(SEALED, 9, 4, circulant, 1))
say("mend", "sealed form with fresh inputs", lambda: notes(FRESH, 9, 4, circulant, 1))
k = notes(PLAIN, 3, 1, ties, (1, 2816)); report("event", "the same on the engine among three: %d numbers after %d resumptions" % tuple(k), k)
say("event", "the engine among three: cheater and copy open the first coin ahead of the inputs; 1,536 false ties pass at both honest parties", lambda: coin_ahead(PLAIN))
say("control", "a good party sits in the panel", lambda: coin_ahead(PLAIN, 2))
say("event", "sealed form with no gate on panels; the same", lambda: coin_ahead(without("gate on panels")))
say("mend", "sealed form", lambda: coin_ahead(SEALED))
for form, text in ((PLAIN, "the engine among three: cheater and copy send Open on other views"), (without("gate on panels"), "sealed form with no gate on panels")):
    k = left_factors(form); report("event", f"{text}: 220 left factors modulo q after {k} resumptions", k)
say("control", "a good party sits in the panel", lambda: left_factors(PLAIN, 2))
say("mend", "sealed form", lambda: left_factors(SEALED))
say("event", "sealed form with no test of the sum of tags: the carry of one number, 20 of 20", lambda: carry(without("test of the sum of tags")))
say("mend", "sealed form", lambda: carry(SEALED))
say("event", "runs among three, all copied after the pass: 64 resumptions on one approved message; no signature; key", lambda: fetched(()))
say("control", "one party is good, and its recorded message stands in the sums", lambda: fetched((2,)))
say("control", "the good party is asked to start again", second_start)
