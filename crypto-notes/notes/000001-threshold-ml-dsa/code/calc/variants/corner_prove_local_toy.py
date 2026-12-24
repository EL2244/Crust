"""Merged steps on a toy of earned responses: one honest signer of 17 takes messages, and the others cheat with the coordinator.

Run: python3 corner_prove_local_toy.py   (about five minutes)
Sizes are those of ML-DSA-65 and of row 3 of proofs/rime-earned.md, with no commitments, pads, centred row, tests on scores or for admission, keep bits, masks or credit. The 256 offsets are single monomials, and flags are coins.
One play and one honest run also take the candidates, filters, fixed coefficient and pick of this row (section 1 of proofs/rime-capped-levers.md), and the others have none. The verifier is that of FIPS 204, but that the challenge reads only BITS bits of the hash value, so that a search on it ends.
In honest runs the other sixteen add no noise and set no flags, and three of these runs sign for the verifier with the whole value. Calls are hashes of a message representative and top bits. The three rules on kept values drop a field of a message and refuse nothing.
"""
import hashlib
from itertools import combinations

import numpy as np

import _fips204 as F
from _inputs_kit import Net, Party, controls, flow, step

checks, BITS, CELL, DA, DB, LL, M, PER = [], 24, 2*F.G2, 2*F.G2//31, 2*F.G2//93, 62, 1.484, 34
S1, SA, SB = 32985, 10672, 5578
MOVES, FIT, BEST, TWIST = sorted((s for n in range(6) for s in combinations(range(16), n)), key=lambda s: (sum(s) + 3*len(s), s))[:2048], 10, 7, np.exp(1j*np.pi*np.arange(256)/256)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def ball(ct, bits): return F.sample_in_ball(ct if bits is None else hashlib.shake_256(ct[:bits//8]).digest(48))
def mul(c, v): return F.centre(F.intt(F.ntt(c)*F.ntt(v) % F.Q))
def high(a): return (a % (F.Q - 1) + F.G2 - 1)//CELL % 16
class World:
    def __init__(w, n, bits, pick=False):
        w.n, w.bits, w.pick, g = n, bits, pick, n.rng; w.rho = g.bytes(32); w.A = F.expand_a(w.rho); w.img = lambda y: F.intt(F.mat(w.A, F.ntt(y)))
        part = lambda k: (np.rint(g.normal(0, 5.19*k, (5, 256))).astype(np.int64), np.rint(g.normal(0, 1.721*k, (6, 256))).astype(np.int64))
        w.mine, w.theirs = part(1), part(4); w.t1, w.t0 = F.power2round((w.img(w.mine[0] + w.theirs[0]) + w.mine[1] + w.theirs[1]) % F.Q); w.pk = F.pk_encode(w.rho, w.t1)
        w.offsets = [np.roll(np.eye(1, 1280, dtype=np.int64)[0], int(e)).reshape(5, 256) for e in range(0, 1280, 5)]; w.moves = [(w.img(u) - pick*(w.t1 << F.D)) % F.Q for u in w.offsets]
        w.turned = np.stack([np.concatenate([-w.t0[:, 256 - j:], w.t0[:, :256 - j]], 1) for j in range(256)]) if pick else None      # X^j t0
    def mu(w, msg): return F.message_rep(w.pk, msg)
    def shift(w, ct): c = ball(ct, w.bits); c[0] -= w.pick; return c      # the challenge less the fixed coefficient
    def hints(w, c, z, w1):
        r = (w.img(z) - F.intt(F.ntt(c)*F.ntt(w.t1 << F.D) % F.Q)) % F.Q; h1 = F.high_bits(r); up = F.centre(r, CELL) > 0
        return (h1 != w1).astype(int), bool((np.where(h1 != w1, (h1 + np.where(up, 1, -1)) % 16, h1) == w1).all())
    def verify(w, msg, ct, z, w1):
        h, ok = w.hints(ball(ct, w.bits), z, w1)
        return ok and h.sum() <= F.OMEGA and np.abs(z).max() < F.G1 - F.BETA and F.challenge(w.mu(msg), w1) == ct
def near(low): d = np.abs(F.centre(low*DA + F.G2, CELL)); return np.sort(np.argsort(d, axis=1, kind="stable")[:, :PER], axis=1)
class Signer(Party):
    """Commit, Open, Refine, Reveal, Sign and Respond on one attempt. The values of the others enter as sums."""
    def __init__(s, w): super().__init__(w.n, "h"); s.w, s.at, s.approved = w, "open", set()
    def turn(s, name, then): s.need(order=s.at == name); s.at = then
    @step("others")
    def open(s, others):
        s.turn("open", "refine"); g = s.net.rng; s.y = np.rint(g.normal(0, S1, (5, 256))).astype(np.int64); s.u = s.w.img(s.y); s.k = np.rint((s.u + g.normal(0, SA, s.u.shape))/DA).astype(np.int64); s.others = others
        return s.k % 31
    @step("e")
    def refine(s, e):
        s.turn("refine", "reveal"); s.e = e; s.I = near((s.k + s.others + np.rint(s.w.moves[e]/DA).astype(np.int64)) % 31); n = np.take_along_axis(s.k*DA - s.u, s.I, 1)
        s.r = np.rint((n*SB**2/SA**2 + s.net.rng.normal(0, SB*np.sqrt(1 - SB**2/SA**2), n.shape) - n)/DB).astype(np.int64); return s.r
    @step("msg", "refined")
    def reveal(s, msg, refined): s.turn("reveal", "sign"); s.msg, s.refined = msg, refined; s.approved.add(msg); return s.k % (16*31)
    @step("msg?", "refined?", "e?")
    def sign(s, msg=None, refined=None, e=None):
        s.turn("sign", "respond")
        if not s.keeps("message kept") and msg is not None: s.approved = {msg}; s.msg = msg
        if not s.keeps("refinements kept") and refined is not None: s.refined = refined
        if not s.keeps("offset kept") and e is not None: s.e = e
        s.ct = value(s.w, s.msg, s.k + s.others, s.I, s.r + s.refined, s.e)[0]; s.flag = s.net.rng.random() < 1/M and s.ct is not None
        return s.flag
    @step()
    def respond(s): s.turn("respond", "end"); s.need(flag=s.flag); return s.y + mul(s.w.shift(s.ct), s.w.mine[0])
def summed(w, k, I, r, e):
    a = k*DA + w.moves[e]; np.put_along_axis(a, I, np.take_along_axis(a, I, 1) + DB*F.centre(r, LL), 1); return a
def point(w, k, I, r, e): return high(summed(w, k, I, r, e))
def passes(c): x = np.abs(np.fft.fft(c*TWIST))**2; return x.max() <= 4.5*48 and ((x - 48)**2).mean() <= 48**2
def value(w, msg, k, I, r, e):
    """The hash value that Sign takes, its top bits and the number of calls. It reads public values only. The rank of a pick hashes the summed indices, which are bound at Open and show at Reveal."""
    a, mu = summed(w, k, I, r, e), w.mu(msg); w1 = high(a)
    if not w.pick: return F.challenge(mu, w1), w1, 1
    off, places, fit = F.centre(a - w1*CELL, F.Q - 1).ravel(), (np.arange(F.K)[:, None]*256 + I).ravel(), []
    places = places[np.argsort(-np.abs(off[places]), kind="stable")[:16]]
    for n, move in enumerate(MOVES):
        x = w1.ravel().copy(); p = places[list(move)]; x[p] = (x[p] + np.where(off[p] >= 0, 1, -1)) % 16; x = x.reshape(w1.shape); ct = F.challenge(mu, x); c = w.shift(ct)
        if c[0] == 0 and np.abs(c).sum() == F.TAU - 1 and passes(c): fit.append(((1/(1 + np.exp((F.G2 - np.abs(F.centre(a + np.tensordot(c, w.turned, 1) - x*CELL, F.Q - 1)))/16000))).sum(), n, ct, x))
        if len(fit) == FIT: return *sorted(fit, key=lambda y: y[:2])[int.from_bytes(flow(64, "pick", k % (16*31)), "little") % BEST][2:], n + 1
    return None, None, len(MOVES)
def session(w, width, msg):
    """The first four steps. The others draw one summed nonce of this width and claim its image."""
    h, g = Signer(w), w.n.rng; y = np.rint(g.normal(0, width, (5, 256))).astype(np.int64); u = w.img(y); k = np.rint(u/DA).astype(np.int64); low = h.open(others=k)
    cost = lambda e: np.exp(-np.abs(F.centre((low + k)*DA + w.moves[e].astype(np.int64) + F.G2, CELL))/16000).sum(); e = min(range(len(w.moves)), key=cost); r = h.refine(e=e)
    I = near((low + k + np.rint(w.moves[e]/DA).astype(np.int64)) % 31); mine = np.rint(np.take_along_axis(u - k*DA, I, 1)/DB).astype(np.int64)
    return h, y, k + h.reveal(msg=msg, refined=mine), I, r, mine, e
def finish(w, h, y, e, msg, ct, w1):
    z = h.respond()
    return z is not None and w.verify(msg, ct, z + y + w.offsets[e] + mul(w.shift(ct), w.theirs[0]), w1)
def honest(bits, pick=False):
    def run(n):
        w = World(n, bits, pick)
        for _ in range(60):
            h, y, k, I, r, mine, e = session(w, 4*S1, b"m"); ct, w1, _ = value(w, b"m", k, I, r + mine, e)
            if h.sign() and finish(w, h, y, e, b"m", ct, w1): return True
    return run
calls, picks = [], []
def search(how):
    def play(n):
        w, total = World(n, BITS), 0
        for state in range(12):
            h, y, k, I, r, mine, e = session(w, 2*S1, b"asked"); w1 = point(w, k, I, r + mine, e); seen, hit = {}, None
            for i in range(1 << 14):
                if how == "message": ask = dict(msg=b"asked %d" % i); x = F.challenge(w.mu(ask["msg"]), w1)
                else: ask = dict(refined=mine + n.rng.integers(-1, 2, mine.shape)*12); x = F.challenge(w.mu(b"asked"), point(w, k, I, r + ask["refined"], e))
                seen["a", x[:BITS//8]] = ask; t = b"never asked %d" % i; ct = F.challenge(w.mu(t), w1); seen["t", ct[:BITS//8]] = (t, ct)
                hit = next((p for p in (x[:BITS//8], ct[:BITS//8]) if ("a", p) in seen and ("t", p) in seen), None)
                if hit: break
            total += 2*i + 2
            if hit and h.sign(**seen["a", hit]) and finish(w, h, y, e, *seen["t", hit], w1) and seen["t", hit][0] not in h.approved: calls.append((total, state + 1)); return True
    return play
def picked(n):
    """The search on refinements where Sign takes a pick. Each choice costs the calls of a pick, and as many target messages are hashed on the true top bits."""
    w, total, listed = World(n, BITS, True), 0, 0
    for state in range(8):
        h, y, k, I, r, mine, e = session(w, 2*S1, b"asked"); w1 = point(w, k, I, r + mine, e); asks, targets, hit = {}, {}, None
        while hit is None and len(asks) < 1024:
            ask = mine + n.rng.integers(-1, 2, mine.shape)*12; x, _, used = value(w, b"asked", k, I, r + ask, e); total += 2*used; listed += 1
            if x: asks[x[:BITS//8]] = ask
            for i in range(used): t = b"never asked %d" % (total - i); ct = F.challenge(w.mu(t), w1); targets[ct[:BITS//8]] = (t, ct); hit = ct[:BITS//8] if ct[:BITS//8] in asks else hit
            if x and x[:BITS//8] in targets: hit = x[:BITS//8]
        if hit and h.sign(refined=asks[hit]) and finish(w, h, y, e, *targets[hit], w1) and targets[hit][0] not in h.approved: picks.append((total, listed, state + 1)); return True
def choose(n):
    """Four offsets after the top bits: the share of attempts whose hash value starts with the bit 0."""
    w, got = World(n, None), 0
    for _ in range(40):
        h, y, k, I, r, mine, e = session(w, 2*S1, b"asked"); best = next((x for x in (e, e ^ 1, e ^ 2, e ^ 3) if F.challenge(w.mu(b"asked"), point(w, k, I, r + mine, x))[0] & 1 == 0), e); h.sign(e=best); got += h.ct[0] & 1 == 0
    return got >= 33
def again(n):
    w = World(n, None)
    for _ in range(12):
        h, *_ = session(w, 2*S1, b"asked")
        if not h.sign() and any(h.sign() for _ in range(9)): return True
def unflagged(n):
    w = World(n, None)
    for _ in range(12):
        h, *_ = session(w, 2*S1, b"asked")
        if not h.sign() and h.respond() is not None: return True
controls(check, [("refinements kept", "refinements after the top bits: a forgery on a message that nobody approved", [search("refined")]*3),
                 ("message kept", "top bits before the message: the same", [search("message")]*3),
                 ("refinements kept", "refinements after the top bits, with candidates, filters, a fixed coefficient and a pick: the same", [picked]*2),
                 ("offset kept", "one of four offsets after the top bits: a chosen bit in 33 of 40 attempts or more", [choose]*2),
                 ("flag", "a response with no flag", [unflagged]),
                 ("order", "a nonce is tested again after a zero flag", [again])],
         honest=[honest(None), honest(None), honest(BITS), honest(None, True)])
print("hash calls and states of the plays that forged, on %d bits:" % BITS, calls)
print("hash calls, picks and states of those with a pick:", picks)
w = World(Net(5), None); h, y, k, I, r, mine, e = session(w, 2*S1, b"asked"); w1 = point(w, k, I, r + mine, e)
both = (point(w, k, I, r + mine + 12, e) != point(w, k, I, r + mine - 12, e)).sum(); check("a move of twelve fine steps either way reaches two cells at %d of %d refined places" % (both, I.size), both > .9*I.size)
print("all controls hold" if all(checks) else "FAILED")
