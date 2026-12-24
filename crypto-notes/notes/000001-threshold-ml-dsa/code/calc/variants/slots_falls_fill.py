"""Masked fill (proofs/exact-on-slots-adaptive.md, section 4, Tables 2 and 3) in the signer on slots at full size, for OpenSSL's ML-DSA-65 verifier.

Run: python3 slots_falls_fill.py        (about four minutes)
Real: all steps after the message, on seeds, points in slots, covers, pads and Verdict, in bits, modulo q and modulo p. Masks of Fetch and of fill read strings
of 1, 23 or 10 bits at their positions in one stream for each seed and attempt. Ideal: SHAKE256 stands for the PRF, and key generation and batches run their
circuits on values and deal the outputs as points. Top, Low and Release are packed in the first slots, and all send Band.
The adversary is the coordinator, with the holders 1 to f where a line says so. It reads messages, public values and the seeds of these holders.
In the game of the proof all holders run on a dummy key. The last holders carry shifts to the values of a run on the true key, and set the sums of Verdict.
Part 3 tests one relation for each rule, and slots_falls_inputs.py compares whole views on a small model. All groups have 3f + 1 holders, so no check folds.
"""
import inspect
import sys
import textwrap
from functools import lru_cache

import _exact_slots_group as SG
from _exact_slots_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)

WIDTH, RING = {"B": 1, "Q": 23, "p": 10}, dict(top=B, low=P, z=P)
FETCH, APART = dict(w=0, K=6240, F=10320), 16384      # first bits of the masks of Fetch, and the first bit of fill


@lru_cache(4096)
def page(seed, V, label, k): return np.unpackbits(np.frombuffer(H(seed, V, "runmask", label, k, size=1024), np.uint8), bitorder="little")
def number_at(raw, at, w): return (raw[at[:, None] + np.arange(w)].astype(np.int64) << np.arange(w)).sum(1)
def strings(seed, V, label, ring, at):
    """The values whose strings begin at the bits 'at' of one stream. A refused string gives way to spare strings of its own."""
    w = WIDTH[ring.name]; lo, hi = at.min() >> 13, at.max() + w >> 13
    x = number_at(np.concatenate([page(seed, V, label, k) for k in range(lo, hi + 1)]), at - (lo << 13), w)
    for i in np.nonzero(x >= ring.mod)[0]:
        spare = np.frombuffer(H(seed, V, "runmask", label, "spare", int(at[i]), size=128), np.uint32).astype(np.int64) & (1 << w) - 1
        x[i] = spare[spare < ring.mod][0]
    return x.astype(ring.dtype)
def bundles(few, step, count=1): return -(-count * -(-6144 // few) // 5) if step == "top" else -(-dict(low=1536, z=1280)[step] // few)
def where(keys, step, n, slot, drop):
    """The first bit of each mask of fill in one slot of n bundles, lane after lane. The steps follow each other, each with room for its bundles."""
    prof, w = keys.prof, 5 if step == "top" else 1; more = keys.kappa - prof.few
    keep = lambda field, x: 0 * x if field + " in the position" in drop else x
    first = dict(top=0, low=prof.room * more * 5, z=prof.room * more * 5 + bundles(prof.few, "low") * more * 23)[step]
    lane, b = np.divmod(np.arange(w * n), n)
    return APART * ("fill apart" not in drop) + keep("step", first) + ((keep("bundle", b) * more + keep("slot", slot - prof.few)) * w + keep("lane", lane)) * WIDTH[RING[step].name]
def label(req, i, drop): a = req["attempts"][i]; return (a[0], "rank", i) if "attempt in the label" in drop else a


class Fill(Runner):
    def piece(s, V, ring, use, name, n, mod=None):
        if use == "fill": return strings(s.keys.seeds[s.j][V], V, name[0], ring, name[1])
        if use == "mask" and name[1] == "fetch": return strings(s.keys.seeds[s.j][V], V, name[0], ring, FETCH[name[2]] + 10 * np.arange(n))
        return super().piece(V, ring, use, name, n, mod)
    def bundle(s, ring, places):
        step, few = places[0].name[0], s.keys.prof.few
        if step in RING and "a mask at fill" not in s.drop:      # lanes run across attempts, so up to five attempts each bundle holds a place of the first
            n = bundles(few, step, len(places))
            for t in range(few, s.keys.kappa):
                at = where(s.keys, step, n, t, s.drop); mu = s.draw(ring, "fill", (label(s.req, places[0].name[-1], s.drop), at), len(at), slot=t)
                places = places + [Box(name=places[0].name, msg=ring.sub(ring.zero(len(at)), mu), home=np.full(len(at), t))]
        return super().bundle(ring, places)
    def tested(s, rows, flat): s.log["rows"] = rows; return (yield from super().tested(rows, flat))
    def verdict(s, tested, cut=False): s.log["rider"] = super().verdict(tested, cut); return s.log["rider"]
    def go(s, prog):
        prof = s.keys.prof
        if prof.room < bundles(prof.few, "top", prof.cap) and "room for bundles" not in s.drop: raise Stop("profile")
        if len(s.req["attempts"]) > prof.cap: raise Stop("request")
        return (yield from super().go(prog))


def changed(f, *pairs):
    """A function of _exact_slots_group.py with other patterns and senders."""
    text = textwrap.dedent(inspect.getsource(f))
    for a, b in pairs: assert text.count(a) == 1; text = text.replace(a, b)
    space = dict(vars(SG)); exec(text, space)
    return space[f.__name__]
signer = changed(SG.signer, ("(np.arange(n) % kappa, x.reshape(kappa, n)[np.arange(n) % kappa, np.arange(n)])", "(np.arange(n) % prof.few, x.reshape(kappa, n)[np.arange(n) % prof.few, np.arange(n)])"),
                 ('s.req.get("panel") or tuple(sorted(ring[i:i + f + 1]))', "tuple(sorted(O))"))


def carry(keys, procs, V, by, log):
    """What the holders in 'by' add to their messages in the game. Top, Mark, Low, Band and Release then show the values V,
    and the terms of Verdict add to zero, or to the blind in a ring with a false reply under this check."""
    sent = {j: x.msg for j, x in procs.items() if x.msg is not None}; m = sent.get(by[0])
    if m is None or isinstance(m, dict): return
    true, to = answer(keys, sent); few = keys.prof.few
    for ring in m.bundles:
        here = [t for t in m.places if t.senders is None and t.ring is ring]
        if here[0].name[0] not in RING: continue
        a = keys.slots(ring.fam)[:few]; nodes = a + tuple(l for l in keys.all if l not in by); n = len(m.bundles[ring])
        for i in range(few):
            d = np.concatenate([ring.sub(V[t.name], true[t.name])[t.home == i] for t in here]); d = np.concatenate([d, ring.zero(n * (5 if ring is B else 1) - len(d))])
            if ring is B: d = np.bitwise_xor.reduce(d.reshape(5, n) << np.arange(5, dtype=np.uint8)[:, None])
            for h in by: sent[h].bundles[ring] = ring.add(sent[h].bundles[ring], ring.mul(weight(ring.fam, h, a[i], nodes), d))
    for t in m.places:
        if t.name[0] in ("mark", "band"): t.msg = t.ring.add(t.msg, t.ring.sub(V[t.name], true[t.name]))
    for v in keys.all if m.verdict else ():
        x = procs[v].party; own = x.log["rider"].own; at = own if v == by[0] else m.verdict[v]
        for W in list(own):
            false = any((e[r.name] != log[r.name]).any() for r in x.log["rows"] if r.ring.fam == W.fam for e in log["told"] if r.name in e)
            blind = W.total(np.concatenate([values(W, 1, None, k, U_, "blind", x.rid, (x.lab, v, 0, 0)) for U_, k in keys.seeds[0].items()])) if false else W.zero(1)
            at[W] = W.add(W.sub(at[W], W.add(to[v][W], own[W])), blind)


class Few(Slots):
    def __init__(g, N, f, kappa, few, seed, cap=1, room=None):
        assert cap <= 5
        super().__init__(N, f, kappa, seed, lowpack=True, multi=cap > 1, few=few, cap=cap, room=bundles(few, "top", room or cap)); g.atts, g.gates = [], []
    batch = changed(SG.Slots.batch, ("(np.arange(n) + o) % k", "(np.arange(n) + o) % g.prof.few"))
    def take(g, why=None, msg=None):
        """An attempt and a gate. With 'why', one on which the standard's pass on this message ends so."""
        while True:
            if not g.atts: g.atts, more = g.batch(22, 22); g.gates += more
            a = g.atts.pop()
            if not why or g.stock(a, msg).why == why: return a, g.gates.pop()
    def run(g, atts, gates, msg, drop=(), move=None, rounds=99, omega=55, true=None):
        """One run, with the last f + 1 holders as approvers. With true = (group, log of its run) it is the game."""
        req = g.request(atts, gates, msg, S=g.all[-g.f - 1:]); procs = {}
        for j in g.all: x = Fill(g.keys, j, req, drop); procs[j] = Process(x, x.go(signer(true[0].pub if true else g.pub, omega)))
        log = dict(req=req, drop=drop)
        while rounds:
            if true: carry(g.keys, procs, true[1], g.all[-g.prof.few:], log)
            if not step(g.keys, procs, log, move): break
            rounds -= 1
        for x in procs.values(): x.close()
        return {j: x.out for j, x in procs.items()}, log


def shown(g, log, step, slot):
    """What the bundles of a step show in one slot."""
    ring = RING[step]; sent = next(m for m in log["sent"] if not isinstance(m[1], dict) and any(t.name[0] == step for t in m[1].places[:1]))
    return decode(g.keys, ring, {j: m.bundles[ring] for j, m in sent.items()})[slot], sent[1].places[0].name[-1]
def held(g, C): return {V: k for j in C for V, k in g.keys.seeds[j].items()}
def last_piece(g, log, step, slot, C):
    """The masks of fill less the pieces that the holders in C know, with their positions."""
    ring, (x, i) = RING[step], shown(g, log, step, slot); at = where(g.keys, step, len(x) // (5 if ring is B else 1), slot, log["drop"]); x = ring.sub(0 * x, x)
    for V, k in held(g, C).items(): x = ring.sub(x, strings(k, V, label(log["req"], i, log["drop"]), ring, at))
    return x, at
def top_bits(g, log, C):
    """The bits that the fill of Top shows, in the order of their positions."""
    got = [last_piece(g, log, "top", t, C) for t in range(g.prof.few, g.kappa)]; at = np.concatenate([x[1] for x in got])
    return np.concatenate([x[0] for x in got])[np.argsort(at)]


END = {"mark w": "low", "mark KF": "z", "count": "hints"}
def signs(name, g, runs, omega=55):
    tally, agree, good, band = Counter(), 0, 0, 0
    for i in range(runs):
        got = [g.take() for _ in range(g.prof.cap)]; atts, gates, msg = [x[0] for x in got], [x[1] for x in got], b"message %d" % i
        out, log = g.run(atts, gates, msg, omega=omega); ref = [g.stock(a, msg, omega) for a in atts]
        want = min(ref, key=lambda r: ("sign", "hints", "z", "low").index(r.why)); ends = {END.get(o, o) if isinstance(o, str) else "sign" for o in out.values()}; end = ends.pop() if len(ends) == 1 else "split"
        agree += end == want.why and (end != "sign" or (out[1].z == want.z).all()); good += end == "sign" and g.verify(g.signature(out[1]), msg); tally[end] += 1
        band += any(k[0] == "band" for k in log if isinstance(k, tuple))
    say(name, agree == runs and good == tally["sign"] > 0 and (omega == 55 or band), f"{runs} runs, {dict(sorted(tally.items()))}; each ends as the standard's passes; OpenSSL accepts {good}; Band ran {band} times")

print("1. Honest runs with masked fill")
signs("4 holders, 1 corrupt, one slot of two in use", Few(4, 1, 2, 1, 1), 22)
signs("7 holders, 2 corrupt, one slot of three", Few(7, 2, 3, 1, 2), 14)
signs("7 holders, two slots of three, two attempts at once", Few(7, 2, 3, 2, 3, cap=2), 11)
signs("4 holders, four attempts at once, at a bound of 38 hints", Few(4, 1, 2, 1, 4, cap=4), 11, 38)


print("2. The position of fill apart from other masks")
def eliminate(M, n, m):
    """Solves a system in n unknowns whose further columns are right sides, modulo a prime. None if it has no single solution."""
    M = M % m
    for i in range(n):
        r = np.nonzero(M[i:, i])[0]
        if not len(r): return None
        M[[i, i + r[0]]] = M[[i + r[0], i]]; M[i] = M[i] * pow(int(M[i, i]), -1, m) % m
        x = M[:, i].copy(); x[i] = 0; M = (M - x[:, None] * M[i]) % m
    return None if M[n:].any() else M[:n, n:]
def zeros(told, log): told.update({k: 0 * e for k, e in told.items() if k[0] == "mark"})
def fetched(g, drop, C):
    """One run up to Fetch on part w, on marks of 0 from the coordinator. The fill of Top is read as the first bits of the stream.
    Gives the challenge, these strings, and the replies plus the known pieces, for each test slot that the bits cover."""
    a, gate = g.take(); out, log = g.run([a], [gate], b"approved", drop, zeros, 5); raw = top_bits(g, log, C); J = len(raw) // 240; at = 10 * np.arange(24 * J)
    known = sum(strings(k, V, a, N_, at) for V, k in held(g, C).items())
    c = sample_in_ball(challenge(message_rep(g.pub.pk, b"approved"), word(log["top", 0].reshape(4, -1))))
    return a, c, number_at(raw, at, 10).reshape(J, 24), ((log["fetch", "w", 0][:24 * J] + known) % p).reshape(J, 24)
def forge(pub, s1, s2, msg, rng):
    while True:
        y = rng.integers(1 - G1, G1 + 1, (5, 256)); w = intt(mat(pub.A, ntt(y % Q))); ct = challenge(message_rep(pub.pk, msg), high_bits(w)); c = sample_in_ball(ct)
        z, r = y + centre(times(c, s1, Q)), (w - times(c, s2, Q)) % Q; h = high_bits(r + times(c, pub.t0, Q)) != high_bits(r)
        if abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(z).max() < G1 - BETA and h.sum() <= 55: return sig_encode(ct, z, h)
def judge(g, s2):
    """s1 follows from s2 and the public t. True if this is the key, and OpenSSL accepts a signature under it on a message that nobody approved."""
    if s2 is None: return False
    rest = ntt(((g.t1 << 13) + g.pub.t0 - s2) % Q); s1 = [eliminate(np.c_[g.pub.A[:, :, i], rest[:, i]], 5, Q) for i in range(256)]
    if any(x is None for x in s1): return False
    s1 = centre(intt(np.concatenate(s1, 1))); sig = forge(g.pub, s1, s2, b"not approved", np.random.default_rng(0))
    return bool((s1 == g.s1).all() and (s2 == g.s2).all() and g.verify(sig, b"not approved") and not any(b"not approved" in g.keys.mem[j]["approved"] for j in g.all))
def four(c): return centre(times(c, np.eye(256, dtype=np.int64), p), p).T[::64]      # the coefficients 0, 64, 128 and 192 of c times a polynomial
def apart(g, drop, runs=66):
    """With f holders in hand one piece of each mask is left, and the fill shows its bits. Empty test slots fetch the places 0, 64, 128 and 192 of each polynomial of c s2,
    so the most frequent value in each column is such a coefficient."""
    rows, hit, seen = [], 0, 0
    for _ in range(runs):
        a, c, last, e = fetched(g, drop, g.all[:g.f]); Y = (e + last) % p
        hit += int((Y == g.true[a].w.b[:len(Y)] @ times(c, g.s2, p).reshape(24, 64).T % p).sum()); seen += Y.size      # a count for the judge
        rows.append(np.c_[four(c), np.array([np.bincount(Y[:, h]).argmax() for h in range(24)]).reshape(6, 4).T])
    s2 = eliminate(np.concatenate(rows), 256, p)
    return hit, seen, s2 is None, judge(g, s2 if s2 is None else centre(s2.T, p))
for N, f, kappa, few in ((4, 1, 2, 1), (7, 2, 3, 2)):
    g = Few(N, f, kappa, few, 10 + N); kept, lost = apart(g, ()), apart(g, ("fill apart",))
    say(f"{N} holders, {f} corrupt, fill from the first bit of the stream", lost[0] > 0.99 * lost[1] and lost[3],
        f"in 66 runs on one approved message, each on marks of 0 and stopped after Fetch, the fill of Top strips the mask from {lost[0]} of {lost[1]} replies, which show coefficients of c s2; they give the whole key, and OpenSSL accepts a signature on a message that nobody approved")
    say("  control", kept[0] < 0.01 * kept[1] and kept[2] and not kept[3], f"under the rule the same move meets {kept[0]} of {kept[1]}, and its system has no solution")

def joint(k):
    """The chance of each pair of the sum in bits and the sum modulo p of k uniform strings under p."""
    W = np.array([[1.0]])
    for _ in range(10): W = np.block([[W, W], [W, -W]])
    return np.maximum(W @ np.fft.ifft(np.fft.fft(W[:, :p] / p, axis=1)**k, axis=1).real / 1024, 0)
def tells(k): T = joint(k); x = T / T.sum(1, keepdims=True) * p; return float((T * np.log2(np.maximum(x, 1e-30))).sum())
print("     bits that the sum in bits of k unknown pieces tells of their sum modulo p:", ", ".join(f"{tells(k):.2f} at k = {k}" for k in (1, 2, 4, 6, 10)))
def alone(g, drop, runs=240):
    """The coordinator holds no seed. It weighs each value of a coefficient by what the fill shows in all test slots, and fits s2 by least squares."""
    T = joint(len(g.keys.sets)); T = T / T.sum(1, keepdims=True) * p; ys = np.arange(-BETA, BETA + 1); A, mean, var, hit = [], [], [], 0
    full = np.maximum(1 - np.cumsum(np.exp(-3) * np.cumprod(np.r_[1, 3 / np.arange(1, 25)])), 0.002)[:, None, None]      # a part w has three near places in the mean
    for _ in range(runs):
        a, c, x, e = fetched(g, drop, ()); w = np.log((1 - full) * T[x[:, :, None], (ys - e[:, :, None]) % p] + full + 1e-4).sum(0) - ys**2 / (2 * 49 * 60 / 9)
        w = np.exp(w - w.max(1, keepdims=True)); w /= w.sum(1, keepdims=True); m = w @ ys; A.append(four(c)); mean.append(m.reshape(6, 4).T); var.append((w @ ys**2 - m**2).reshape(6, 4).T)
        hit += int((ys[w.argmax(1)] == centre(times(c, g.s2, p), p).reshape(24, 64)[:, 0]).sum())      # a count for the judge
    A, mean, var, s2 = np.concatenate(A).astype(float), np.concatenate(mean), np.concatenate(var), []
    for i in range(6):
        u = t = 1 / np.sqrt(var[:, i] + 0.02)
        for _ in range(6): x = np.linalg.lstsq(A * t[:, None], mean[:, i] * t, rcond=None)[0]; t = u / np.sqrt(1 + ((A @ x - mean[:, i]) * u / 2)**2)
        s2.append(np.clip(np.rint(x), -4, 4).astype(np.int64))
    return round(100 * hit / (24 * runs)), judge(g, np.array(s2))
g = Few(4, 1, 2, 1, 19); kept, lost = alone(g, ()), alone(g, ("fill apart",))
say("4 holders, the coordinator alone", lost[1], f"in 240 such runs its best guess is the true coefficient in {lost[0]}% of cases, and a fit gives the whole key and a signature that OpenSSL accepts")
say("  control", not kept[1] and kept[0] < 5, f"under the rule the guess is right in {kept[0]}%, and the fit gives no key")


print("3. The real run and the game")
def twice(true, dummy, drop, runs=1):
    """Real runs that sign, and the game on their values. Gives both lists of logs, or the refusal."""
    real, game, ok = [], [], True
    for i in range(runs):
        msg = b"game %d" % len(true.atts); got = [true.take("sign", msg)] + [true.take() for _ in range(true.prof.cap - 1)]; out, log = true.run([x[0] for x in got], [got[0][1]], msg, drop)
        if isinstance(out[1], str): return out[1]
        got = [dummy.take() for _ in range(true.prof.cap)]; out2, log2 = dummy.run([x[0] for x in got], [got[0][1]], msg, drop, true=(true, log))
        ok &= all(not isinstance(o, str) and true.signature(o) == true.signature(out[1]) for o in out2.values()) and true.verify(true.signature(out[1]), msg)
        real.append(log); game.append(log2)
    return ok, (true, real), (dummy, game)
def lie(told, log):
    if ("fetch", "w", 0) in told: told["fetch", "w", 0][-1] = (told["fetch", "w", 0][-1] + 1) % p
def stops(true, dummy):
    (a, x), (b, y) = true.take("sign", b"lie"), dummy.take(); out, log = true.run([a], [x], b"lie", move=lie)
    return set(out.values()) == set(dummy.run([b], [y], b"lie", move=lie, true=(true, log))[0].values()) == {"check 1"}
def one_batch(*groups):
    for g in groups: g.atts = []
def room(g, logs):
    raw, (x, at) = top_bits(g, logs[0], g.all[:g.f]), last_piece(g, logs[0], "low", g.prof.few, g.all[:g.f]); at = at - APART - 5 * (g.prof.room - bundles(g.prof.few, "top")) * (g.kappa - g.prof.few)
    inside = at + 23 <= len(raw)
    return number_at(raw, at[inside], 23) == x[inside]
top = lambda g, log, t=0: shown(g, log, "top", g.prof.few + t)[0].reshape(5, -1)
TESTS = (("a mask at fill", 1, "the fill of Low is zero", lambda g, L: shown(g, L[0], "low", g.prof.few)[0] == 0),
         ("attempt in the label", 2, "two runs on one batch show one fill at Low", lambda g, L: shown(g, L[0], "low", g.prof.few)[0] == shown(g, L[1], "low", g.prof.few)[0]),
         ("step in the position", 1, "Low and Release show one fill", lambda g, L: (lambda x, y: x[:len(y)] == y)(shown(g, L[0], "low", g.prof.few)[0], shown(g, L[0], "z", g.prof.few)[0])),
         ("bundle in the position", 1, "all bundles of Low show one fill", lambda g, L: (lambda x: x[1:] == x[0])(shown(g, L[0], "low", g.prof.few)[0])),
         ("slot in the position", 1, "two slots show one fill at Low", lambda g, L: shown(g, L[0], "low", 1)[0] == shown(g, L[0], "low", 2)[0]),
         ("lane in the position", 1, "the five lanes of a bundle of Top show one bit", lambda g, L: (top(g, L[0]) == top(g, L[0])[0]).all(0)))
def compare(name, text, test, kept, lost):
    k, l = ([test(*side) for side in x[1:]] for x in (kept, lost)); n = len(l[0]); few = lambda x: x.sum() < 0.15 * n
    say(name, kept[0] and lost[0] and l[0].mean() > 0.99 and few(l[1]) and few(k[0]) and few(k[1]),
        f"{text} in {l[0].sum()} of {n} cases in the real run and in {l[1].sum()} in the game; under the rule in {k[0].sum()} and {k[1].sum()}")
for N, f, kappa, few in ((4, 1, 2, 1), (7, 2, 3, 1), (7, 2, 3, 2)):
    true, dummy = Few(N, f, kappa, few, 20 + N + few), Few(N, f, kappa, few, 30 + N + few); kept = twice(true, dummy, (), 2)
    say(f"{N} holders, {few} of {kappa} slots in use, all rules", kept[0] and (true.s1 != dummy.s1).any() and stops(true, dummy),
        "the game on a dummy key releases the signature of the true key, twice, and after one false reply to Fetch all holders stop at check 1, as in the real run")
    for rule, runs, text, test in TESTS:
        if rule[:4] != "slot" or kappa - few == 2: one_batch(true, dummy); compare("  without " + rule, text, test, kept, twice(true, dummy, (rule,), runs))
for N, f, kappa, few in ((4, 1, 2, 1), (7, 2, 3, 2)):
    wide, tight = ([Few(N, f, kappa, few, s + N, 2, r) for s in (40, 50)] for r in (2, 1))
    compare(f"{N} holders, two attempts at once, without room for bundles", "the fill of Top runs into the strings of Low, and the corrupt holders find these", room, twice(*wide, ()), twice(*tight, ("room for bundles",)))
    say("  control", twice(*tight, ()) == "profile", "under the rule each holder refuses the profile with room for one attempt, and the counts under the rule above are for room for two")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
