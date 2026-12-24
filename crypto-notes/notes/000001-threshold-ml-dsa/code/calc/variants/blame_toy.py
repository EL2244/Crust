"""Robust Pingo as a toy: seven parties, five signers, two corrupt, a dealt ramp key, dealt coins, true sizes.

Run: python3 blame_toy.py   (about five minutes; --controls runs only the plays with a rule dropped)

Part 1 signs for a stock verifier, with turned nonces, Shamir points under pair masks, audits and the owner's polynomial.
Part 2 plays cheats, each beside an honest twin. Part 3 drops the rules that a line names. Claims carry ML-DSA-87 signatures.
The key has no estimates, seeds and coins are dealt, and the nonce tests are two plain ones. Parties are functions on shared values, with no messages, states or links.
The last four plays are statistics on single draws, outside the rounds.
"""
import sys
from copy import copy
from math import expm1, isqrt

from scipy.stats import chi, chi2, norm

from _blame import *
from _pingo import CUT, NORM, PS, ROUNDING, STEP, TAILS, WINDOW, margin
from _shared_fixed import four, three
from _shared_fixed import rest as leftover
from _shared_proof import SCALE, ring

_steer, _m = rime("_steer"), rime("_mldsa")
FIRST, SECOND, B, LEVEL, CHAIN, S, KEY = 115000, 20250, 0.0427, 0.90, 12, (1, 2, 4, 5, 7), (7.2 * 1.0033, 1.475 * 1.0033)
rng, centred, UNIT = np.random.default_rng(7), _m.centred, 2**14 / STEP
_steer.FILTER[65] = 1001
VAR = np.repeat([FIRST**2 / 5, SECOND**2 / 5 - ROUNDING], [5, 6])[:, None]
DEV = np.repeat([FIRST / 5**0.5, SECOND / 5**0.5], [1280, 1536])
RESERVE = max(1200**2 / VAR[-1, 0], 32 * 1183**2 / VAR[0, 0])
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
BI, LOW, TOP = int(B * UNIT), ceil(LEVEL / STEP), ceil((LEVEL + WINDOW) / STEP)
BZ, BE, CAP = PS.gamma1 - PS.beta, 400000, norm.isf(2.0**-64 / 5632)
CHUNKS = [(slice(k, k + 128), int(chi2.isf(2.0**-170, 128) * DEV[0]**2)) for k in range(0, 1280, 128)]
CHUNKS.append((slice(1280, 2816), int(chi2.isf(2.0**-170, 1536) * DEV[-1]**2)))
NONCE = [16] * 1280 + [13] * 1536 + [21, 11, 11, 11] * 11
big = lambda x: np.array(np.asarray(x).tolist(), dtype=object)


def coin():
    e = rng.geometric(1 - 2**(-1 / 256)) - 1
    return e if e < 256 * CHAIN else 256 * round(((LOW + TOP) / 2 + 3968) / 256) + e % 256


def keygen():
    """Ten hidden pieces sum to a hard key. Pieces are integers in units of 2^-10."""
    while True:
        s = {G: np.rint(1024 * rng.standard_normal((11, 256)) * np.repeat(KEY, [5, 6])[:, None] / 10**0.5).astype(np.int64) for G in combinations(range(1, 8), 3)}
        part = {}
        for i in S:
            x = fft(sum(v / len(set(G) & set(S)) for G, v in s.items() if i in G) / 1024)
            gamma = (abs(x)**2 / VAR).sum(axis=0)
            need = UNIT * np.sqrt(gamma / (1 - RESERVE))
            k = np.rint(ifft(need)[:128]).astype(np.int64)
            spectrum = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
            k[0] += int(np.ceil((need - spectrum()).max())) + 1
            part[i] = dict(x=x, gamma=gamma, kappa=big(k), hat=spectrum() / UNIT)
        if all(49 * (p["hat"]**2).mean() + 44.76 * (p["hat"]**2).std() <= (BI / UNIT)**2 for p in part.values()):
            total, unit = sum(s.values()).ravel(), pow(1024, -1, Q)
            return total >> 10, (total % 1024)[:1280] * unit % Q, part, {G: v.ravel()[:1280] % Q * unit % Q for G, v in s.items()}


def latent(*label):
    g = np.random.default_rng(int.from_bytes(H(*label, size=16), "little"))
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    x, shift = rng.standard_normal(257), int(g.integers(M))
    hat = x / np.linalg.norm(x)
    a, u = np.floor(NORM * hat + rng.random(257)).astype(np.int64), int(rng.integers(M))
    shell = max(l for l in range(16) if (u + shift) % M <= HIGH3[l])
    tail = rng.uniform(TAILS[shell + 1] if shell < 15 else 0, TAILS[shell])
    return dict(hat=hat, a=a, u=u, shell=shell, radius=chi.isf(CUT + (1 - 2 * CUT) * tail, 257), O=q * np.sign(np.diag(r)), shift=shift)


def nonce(p, t):
    g, n0 = t["radius"] * t["O"] @ t["hat"], rng.standard_normal((11, 256)) * np.sqrt(VAR)
    phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
    pull = fft(g[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / VAR).sum(axis=0)
    return np.rint(n0 + ifft(p["x"] * pull)).astype(np.int64).ravel(), g


def score(p, g, c):
    kc = ring(p["kappa"], c)
    theta = -(kc.astype(float) @ g[:256] + (BI**2 - kc @ kc)**0.5 * g[256]) / UNIT - (BI / UNIT)**2 / 2
    theta += STEP * (rng.random() + rng.random() - 1) / 2**10  # the dither
    low = np.floor(theta / STEP)
    return int(low) + int(rng.random() < expm1(theta - STEP * low) / expm1(STEP))


def squares(value): return four(4 * int(value) + 1) if value >= 0 else [0] * 4


def witness(i, t, n, pub, radius=None):
    """The entries of a proof. A range that is false gets roots of zero."""
    x = np.zeros(len(SIZES), dtype=object)
    put, sq = (lambda name, v: x.__setitem__(PLACE[name], v)), lambda v, size: three(4 * v + 1, size) if 0 <= v < 2**(size - 2) else [0, 0, 0]
    a, kc, rad, l = big(t["a"]), ring(part[i]["kappa"], pub["c"]), radius or round(4096 * t["radius"]), t["shell"]
    room, r = BI**2 - kc @ kc, (t["u"] + t["shift"]) % M
    pad = isqrt(room)
    f = np.concatenate([kc, [pad]]) @ (pub["O"] @ a)
    gap = SCALE * n + pub["half"] + rad * f
    rank, left = squares((r - LOW3[l]) * (HIGH3[l] - r)), leftover(max(pub["tol"]**2 - gap**2, 0))
    put("direction", a), put("rank", t["u"]), put("wrap", (t["u"] + t["shift"]) // M), put("radius", rad), put("pad", pad)
    put("shell", [int(k == l) for k in range(1, 16)]), put("product", f), put("gap", gap), put("parity", G.parity(0, i, pub["coin"]) // 2)
    put("norm_squares", sq((NORM + 8)**2 - a @ a, 20)), put("rank_root", rank[0]), put("rank_squares", rank[1:])
    put("radius_squares", sq((rad - LOW4[l]) * (HIGH4[l] - rad), 34)), put("pad_squares", sq(room - pad**2, 24) + sq(2 * pad - room + pad**2, 24))
    put("gap_root", left[0]), put("gap_second", left[1]), put("gap_rest", left[2]), put("carry", (pub["o"] + G.rho(i, pub["coin"]) - n) // 2**13)
    return x


secret, phi, part, key_pieces = keygen()
world, seed = World(7, 5, 2, key_pieces, rng), rng.bytes(32)
G, ahat = Signers(world, S), _m.expand_a(PS, seed)
t_full = (mat_vec(ahat, secret[:1280], ZETAS) + secret[1280:]) % Q
t1, t0 = _m.power2round(t_full)
pk, key = _m.pk_encode(seed, t1), _steer.Key(PS, ahat, t0, SECOND, flips=6)
masked = {i: part[i]["kappa"] + G.kappa_mask(0, i, "pool") for i in S}
flip = lambda a: turn(np.ones(1536, np.int64), a) < 0
middle = lambda cell: (2 * cell + 1) * Q >> 11


def cells_of(y, off=0):
    w = (mat_vec(ahat, y[:1280], ZETAS) + y[1280:] + off) % Q
    return (w + (w >> 10)) >> 13


class Attempt:
    def __init__(self, name, msg, cells={}):
        self.name, self.msg = name, msg
        self.t = {i: latent(name, i) for i in S}
        self.y = {i: nonce(part[i], self.t[i]) for i in S}
        cell, pad = {i: cells_of(self.y[i][0], cells.get(i, 0)) for i in S}, {i: rng.integers(0, 1024, 1536) for i in S}
        self.centre = {i: middle(cell[i]) for i in S}
        tn = toss(G, H("turn label", name, [((cell[i] + pad[i]) % 1024).tobytes() for i in S]))[0]
        self.a = {i: H("shift", tn, name, i)[0] + 256 * (H("shift", tn, name, i)[1] & 1) for i in S}
        padded = sum(turn((cell[i] + pad[i]) % 1024, self.a[i]) - flip(self.a[i]) for i in S)
        total = (padded - sum(turn(pad[i], self.a[i]) for i in S)) % 1024
        self.offset, self.w1, self.ct, self.c = _steer.steer(key, _m.message_hash(pk, b"", msg), ((2 * total + 5) * Q >> 11) % Q)
        self.n = {i: score(part[i], self.y[i][1], turn(self.c, -self.a[i])) for i in S}
        self.passes = LOW <= (coin() + sum(self.n.values())) % 2**13 < TOP

    def error(self, i, y): return centred(self.centre[i] - mat_vec(ahat, y % Q, ZETAS))

    def audit(self, cap_y=CAP):
        """The nonce tests of this toy: the largest coefficient and the norm of each part, at 2^-64."""
        for i in S:
            y = self.y[i][0][:1280]
            x = np.concatenate([y, self.error(i, y)]) / DEV
            if abs(x[:1280]).max() > cap_y or abs(x[1280:]).max() > CAP or x[:1280] @ x[:1280] > chi2.isf(2.0**-66, 1280) or x[1280:] @ x[1280:] > chi2.isf(2.0**-66, 1536):
                return i

    def proof(self, i, n=None, tag="", blinded=True, radius=None, miss=False):
        n, t = self.n[i] if n is None else n, self.t[i]
        pub = dict(c=turn(self.c, -self.a[i]), shift=t["shift"], O=big(np.rint(t["O"] * 2**24).astype(np.int64)), B=BI, view=self.ct, coin=self.name,
                   o=(n - G.rho(i, self.name)) % 2**13, half=round(SCALE * (BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * (margin(B) - 0.001 * B) / STEP))
        x = witness(i, t, n, pub, radius)
        if miss:  # a search for squares that finds none
            x[PLACE["radius_squares"]] = 0
        return score_claim(G, i, (self.name, tag), "pool", x, masked[i], pub, blinded)

    def release(self, lie={}):
        """(the signature or None, whether the dispute starts, the dispute)."""
        view = H("answer", self.name, self.ct)
        m = {i: (turn(self.y[i][0][:1280], self.a[i]) + times(self.c, world.point[i]) % Q * G.Lq[i] + lie.get(i, 0)
                 + sum(side(i, l) * pair_mask(world.pair[min(i, l), max(i, l)], view) for l in S if l != i)) % Q for i in S}
        z = centred(sum(m.values()) - times(self.c, phi))
        e = centred(sum(turn(self.centre[i], self.a[i]) for i in S) - mat_vec(ahat, z % Q, ZETAS) + times(self.c, t_full))
        sig = _steer.combine(PS, ahat, t1, self.w1, self.ct, self.c, (z + self.offset) % Q)
        return sig, bool(not sig and (abs(z + self.offset).max() >= BZ or abs(e).max() > BE)), Release(G, ahat, view, self.c, self.a, self.centre, m, CHUNKS, NONCE)

    def entries(self, change={}):
        out = {}
        for i in S:
            y = self.y[i][0][:1280]
            x = big(change.get(i, lambda y, e: np.concatenate([y, e]))(y, self.error(i, y)))
            out[i] = np.concatenate([x, big(sum((squares(top - x[cut] @ x[cut]) for cut, top in CHUNKS), []))])
        return out


def passing(label, **how):
    for k in range(99):
        a = Attempt((label, k), b"play", **how)
        if a.passes and (how or a.release()[0]):
            return a


def ok(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    assert holds


if "--controls" not in sys.argv:
    tilt, count = [], dict(attempts=0, audited=0, named=0, passed=0, checked=0, signed=0, verified=0, forged=0, triggered=0)
    while count["signed"] < 300:
        count["attempts"] += 1
        a = Attempt(("block", count["attempts"]), rng.bytes(16))
        if rng.random() < 0.2:
            count["audited"] += 1
            count["named"] += a.audit() is not None
            continue
        tilt.append(np.exp(STEP * sum(a.n.values())))
        if not a.passes:
            continue
        count["passed"] += 1
        if count["checked"] < 3:
            claims, count["checked"] = [a.proof(i) for i in S], count["checked"] + 1
            gamma = field(H("view", [p.digest() for p in claims]), n=5)
            count["named"] += any(sum(g * (p.point(j) - through(p.poly, j, P)) for g, p in zip(gamma, claims)) % P for j in S)
        sig, trigger, d = a.release()
        count["triggered"] += trigger
        count["named"] += trigger and d.run(a.name, a.entries()) is not None
        if sig:
            count["signed"] += 1
            count["verified"] += _m.stock_verify(PS, pk, b"", a.msg, sig)
            count["forged"] += _m.stock_verify(PS, pk, b"", a.msg + b"x", sig)
    print("1.", count)
    rate = (count["attempts"] - count["audited"]) / 300
    ok(f"300 signatures verify, at {rate:.2f} scored attempts each, and nobody is named", count["verified"] == 300 and not count["forged"] + count["named"] and 2.1 < rate < 2.9)
    coins = np.mean([LOW <= coin() < TOP for _ in range(200000)])
    ok(f"the rate is the model's: exp(total score) has the mean {np.mean(tilt):.3f} +- {np.std(tilt) / len(tilt)**0.5:.3f}, and a bare coin passes with {coins:.3f}",
       abs(np.mean(tilt) - 1) < 0.015 and abs(coins / (np.exp(-STEP * LOW) - np.exp(-STEP * TOP)) - 1) < 0.01)

    print("2. cheats of parties 2 and 5: who is named, or fails a nonce test")
    C, a = (2, 5), passing("cheats")
    play = lambda what, named, who=(2,): ok(f"{what}: {named}", named in who)
    play("honest twins: toss, audit, proofs, dispute on responses", (toss(G, b"x")[1], a.audit(), *(a.proof(i).judge() for i in (1, 2)),
                                                                    a.release()[2].run("twin", a.entries())), [(None,) * 5])
    owner = lambda false: toss(G, b"x", (5,), {2: {}}, false)[1]  # 2 tests other owners truly, so the complaint comes from an honest party
    play("a false polynomial in a toss", owner(None) is None and owner(2))
    play("a false complaint in a toss", toss(G, b"x", C, {5: dict(point=1)})[1], (5,))
    up = a.proof(2, round(3 / STEP), "up")
    play("a score of three nats", up.judge(C, {2: {}}))
    play("a score pushed down by a nat, in a score audit", a.proof(2, a.n[2] - round(1 / STEP), "down").judge(C, {2: {}}))
    low = round(-(BI / UNIT)**2 / 2 / STEP)
    play("a radius of zero with its score, below the lower end of the shell", a.proof(2, low, "low", radius=1).judge(C, {2: {}}))
    play("partial sums that do not add up", up.judge(C, {2: dict(plain=True)}))
    play("a false seed at the opening", up.judge(C, {2: dict(secret=b"s" * 32, at=2)}))
    play("a claim that is not signed", up.judge(C, {2: dict(sig=b"")}))
    p = a.proof(2, tag="fold")
    p.x = (p.x + 1) % P
    p.seal()
    play("a false last value of the folding", p.judge(C, {2: {}}))
    p = a.proof(2, tag="poly")
    p.poly[1] = (p.poly[1] + 1) % P
    play("a false polynomial on a true proof", p.judge(C, {2: dict(keep=True)}))
    p = a.proof(1, tag="true")
    play("a complaint on a true proof, with the true point", p.judge(C, {5: dict(plain=True)}), (5,))
    play("a complaint on a true proof, with a false point", p.judge(C, {5: dict(point=7, at=1)}), (5,))
    spike = np.zeros(1536, np.int64)
    spike[9] = 300000
    bad = passing("cells", cells={2: spike})
    play("cells off by 300,000 in one place, in a nonce audit", bad.audit())
    tall, y = copy(a), a.y[2][0] + (np.arange(2816) == 3) * 620000
    tall.y, tall.centre = a.y | {2: (y, None)}, a.centre | {2: middle(cells_of(y))}  # the cells follow the spike, so all other tests pass
    play("a nonce with a spike of twelve deviations, committed and opened", tall.audit(cap_y=np.inf) is None and tall.audit())
    bad = passing("noise", cells={2: rng.integers(0, Q, 1536)})
    sig, trigger, d = bad.release()
    play("cells of no short nonce, called", trigger and not sig and d.run("noise", bad.entries(), C))
    u = rng.integers(-900, 901, 1280)
    sig, trigger, d = a.release({2: u})
    moved, image = turn(u, -a.a[2]), centred(mat_vec(ahat, turn(u, -a.a[2]) % Q, ZETAS))
    play("a false response, true entries", trigger and not sig and d.run("r1", a.entries(), C))
    play("the same, entered with a kernel vector", d.run("r2", a.entries({2: lambda y, e: np.concatenate([y + moved, centred(e - image)])}), C))
    play("the same, entered with the true error", d.run("r3", a.entries({2: lambda y, e: np.concatenate([y + moved, e])}), C))
    trade = lambda omega, cells: dot(omega, u % Q)
    play("the same, moved to the other cheater by their sketch", d.run("r4", a.entries(), C, sketch={(2, 5): trade, (5, 2): trade}), (5,))
    play("the same, hidden in a sketch toward an honest signer", d.run("r5", a.entries(), C, sketch={(2, 4): trade}))
    true = a.release()[2]
    play("a false row toward an honest signer", true.run("r6", a.entries(), C, row={(5, 1): 1}), (5,))
    play("a false response of 5, while the outsider 3 complains on a true tie and falls silent", a.release({5: u})[2].run("r8", a.entries(), (3, 5), outside={3: 1}), (5,))
    play("a complaint on true norms", true.run("r7", a.entries(), C, lie={5: dict(point=3)}), (5,))
else:
    C, a = (2, 5), passing("cheats")
    u = rng.integers(-900, 901, 1280)

print("3. rules dropped: what breaks, beside the same move under all rules")
d = a.release({2: u})[2]
ok("ties tested inside S only: a false response names nobody", d.run("c1", a.entries(), C, ask=S) is None and d.run("c2", a.entries(), C) == 2)

sig, trigger, d = a.release({2: turn(u, a.a[2]), 5: -turn(u, a.a[5])})
swap = a.entries({2: lambda y, e: np.concatenate([y + u, e]), 5: lambda y, e: np.concatenate([y - u, e])})
trade = lambda omega, cells: -dot(cells(2), mat_vec(ahat, u % Q, ZETAS)) % Q
both = [d.run(n, swap, C, sketch={(2, 5): trade, (5, 2): trade}, common=x) for n, x in (("c3", True), ("c4", False))]
ok(f"one set of weights on all cells: two cheaters spoil a release unnamed ({both})", trigger and not sig and both[0] is None and both[1] in C)


def read_direction(blinded, whole=True):
    """In the mode audit, where nobody reads a proof, checkers 4 and 7 show their points on two summaries that the coordinator forged for the honest prover 1.
    Both list the public part 0 and g0 = 0, and they differ in gamma only."""
    p, got = a.proof(1, tag=("forged", blinded), blinded=blinded), {}
    ratio = [2**112, 2**56, 2**28, 2**14]
    p.coins, p.x, p.g0, p.whole = [0] * 5 + [x * pow(1 + x, -1, P) % P for x in ratio], 0, 0, whole
    hidden = (1, 4, 7)
    for j, p.gamma in ((4, 3), (7, 5)):
        p.moved = 0
        p.moved = -p.delta(G.one(b""), 1) % P
        p.seal(keep=True)
        term = lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label) * blinded
        known = sum(f(world.chi[g]) for g, f in G.items(1, j, term).items() if g != hidden)
        got[j] = (p.point(j) - p.chi * p.public + p.g0 - known) * pow(p.chi * weight(G.zeros(hidden), j, P), -1, P) % P
    scale = np.prod([1 + x for x in ratio], dtype=object)
    rest = p.v[:16] - sum(np.array(pieces(SIZES, 43, s, "mask", p.name, 1)[:16], dtype=object) for U, s in G.seed.items() if 1 not in U and U != C)
    packed = (sum(x << 14 * t for t, x in enumerate(rest)) + (got[7] - got[4]) * pow(2, -1, P) * scale + sum(8192 << 14 * t for t in range(16))) % P
    return [(packed >> 14 * t) % 2**14 - 8192 for t in range(16)] == list(a.t[1]["a"][:16])


ok("points shown on forged summaries, with no blind or with a digest that leaves out gamma: sixteen values of a direction",
   read_direction(False) and read_direction(True, whole=False) and not read_direction(True))

p = a.proof(1, tag="frame")
term = lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label)
items = G.items(1, 4, term)
out = [world.dispute(1, 4, p.digest(), items, (p.chi * p.public - p.g0) % P, {1: through(p.poly, 4, P), 4: None}, lambda *x: sum(x) % P,
                     {4: dict(sig=b"", forged=True)}, rule, (1, 4, 7)) for rule in (False, True)]
seeds = {U: out[0][1][1] if U == C else s for U, s in G.seed.items() if 1 not in U}
read = p.v[:257] - sum(np.array(pieces(SIZES, 43, s, "mask", p.name, 1)[:257], dtype=object) for s in seeds.values())
ok("no gate: a forged complaint opens the hidden seed and the whole direction", list(read) == list(a.t[1]["a"]) and out[1] == ("refused", None))

forged = a.proof(1, tag="frame")  # the coordinator changes the proof on its way to the honest party 4, who complains truly
forged.x += 1
forged.seal(keep=True)
names = ("pool", "block", 1, 4)
out = [world.dispute(1, 4, label, items, (p.chi * p.public - p.g0) % P, {1: through(p.poly, 4, P), 4: None}, lambda *x: sum(x) % P,
                     {4: dict(sig=world.sign(4, other, None), forged=True)}, aim=(1, 4, 7))
       for label, other in ((names, names), (p.digest(), forged.digest()))]
ok("claims that name the block and not the bytes tested: two honest ends open the hidden seed",
   not forged.passes(4) and out[0][1] == ((1, 4, 7), world.chi[1, 4, 7]) and out[1] == ("refused", None))

p = a.proof(1, tag="miss", miss=True)  # an honest owner whose search for squares found none
zero = p.chi * p.delta(G, 0) % P
sent = {j: (p.point(j) - zero) % P for j in S}
term = lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label)
out = [world.dispute(1, 4, H(p.label, p.g0, sent[4]), G.items(1, 4, term), (p.chi * p.public - p.g0) % P, {1: sent[4], 4: None}, lambda *x: sum(x) % P,
                     aim=(1, 4, 7), again=again) for again in (False, True)]
ok("an owner shows a value that is not zero, with no second computation before its claim: two honest ends open the hidden seed, and under either rule the owner is late",
   p.point(4) != sent[4] and out[0][1] == ((1, 4, 7), world.chi[1, 4, 7]) and out[1] == ("late", None) and p.judge(again=False) == "late")

p, keep = a.proof(1, tag="roots"), dict(world.root)
term = lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label)
items, held = G.items(1, 5, term), world.common(1, 5)
name, false = next(iter(items)), b"f" * 32
fake = tree(world.anchor((1, 5), n, false if n == name else s) for n, s in held.items())
world.root[1, 5] = fake[-1][0]  # a lying coordinator of key generation lists the cheater's root at both places
lie = {5: dict(point=(p.point(5) + items[name](false) - items[name](held[name])) % P, at=0, secret=false, tree=fake)}
named, late, stops, at = p.judge(C, lie, again=False), p.judge(C, lie), not world.certifies(1), list(held).index(name)
last = p.digest(), name, items[name](held[name])  # the last claim of the honest end, beside the cheater's leaf and path
framed = lambda: world.signed(1, world.sign(1, *last), *last) and climb(world.anchor((1, 5), name, false), at, path(fake, at)) == world.root[1, 5] and items[name](false) != last[-1]
certificate, world.root = framed(), keep
ok("no test of the own roots, in key generation or in a dispute: an honest party is named, also by a certificate; with the test before a claim it is late",
   named == 1 and certificate and late == "late" and stops and world.certifies(1) and p.judge(C, lie) == 5 and not framed())

keep, other = world.pk[4], MLDSA87PrivateKey.generate()
world.pk[4] = other.public_key()  # the description lists a key of the adversary for the honest party 4
p = a.proof(1, tag="key")
items = G.items(1, 4, lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label))
complaint = lambda: world.dispute(1, 4, p.digest(), items, (p.chi * p.public - p.g0) % P, {1: through(p.poly, 4, P), 4: None}, lambda *x: sum(x) % P,
                                  {4: dict(sig=other.sign(H(4, p.digest(), None), b"blame"), forged=True)}, aim=(1, 4, 7))
out, stops, world.pk[4] = complaint(), not world.certifies(4), keep
ok("no test of the own key for claims: a forged complaint opens the hidden seed",
   out[1] == ((1, 4, 7), world.chi[1, 4, 7]) and stops and world.certifies(4) and complaint() == ("refused", None))

items, held = G.items(1, 5, lambda g: p.chi * (p.delta(g, 1) - p.public) + g.blind(1, 1, p.label)), world.common(1, 5)
one, two = list(items)[:2]
convicts = lambda sig, leaf, text: world.signed(1, sig, *text) and text[-1] != items[leaf](held[leaf])  # a judge, given a true leaf with its path
claim = items[one](held[one])
ok("a signed claim that does not name its leaf: a certificate names an honest party",
   convicts(world.sign(1, p.digest(), claim), two, (p.digest(), claim)) and not convicts(world.sign(1, p.digest(), one, claim), two, (p.digest(), two, claim)))

d = a.release({5: u})[2]
ok("disputes one at a time, ended by a party outside S: an outsider that complains and falls silent shields a false response",
   d.run("c5", a.entries(), (3, 5), outside={3: 1}, first=True) == 3 and d.run("c6", a.entries(), (3, 5), outside={3: 1}) == 5)


def own_summary(way):
    """A score pushed down by a nat, under a summary of the prover's own that makes the check value zero."""
    p = a.proof(2, a.n[2] - round(1 / STEP), way)
    if way == "coin":  # at the coin 0 the last claim is the true value G(0)
        p.coins[-1] = 0
    X, Y, Z, mask = p.claim(G, 0)
    X, Y, Z, h = fold(X, Y, Z, p.h0, mask, p.sent, p.coins)[:4]
    if way == "public":
        p.moved = -p.delta(G, 0) % P
    elif way == "x":
        p.x = (Z - p.gamma * X) * pow(Y - p.gamma, -1, P) % P
    else:
        p.x, p.gamma = X, field(h, X)[0]
    p.seal()
    return p.judge(C, {2: dict(keep=True)}, forms=False) is None and p.judge(C, {2: dict(keep=True)}) == p.judge(C, {2: {}}) == 2


ok("the prover's own summary is forwarded: a false score passes an audit by a moved public part, by an x picked after gamma, or by a picked coin",
   all(map(own_summary, ("public", "x", "coin"))))

up = a.proof(2, round(3 / STEP), "skip")
ok("one honest signer answers with no test: a score of three nats passes the other two", up.judge(C, {2: {}}) == 2 and [up.passes(j) for j in (1, 4, 7)] == [True, True, False])

b, r = Attempt("other", b"m"), a.release()[2]
one, two = (x.entries()[1] for x in (a, b))
same = lambda n1, n2: (centred(r.norms(1, n1, one).v - r.norms(1, n2, two).v)[:1280] == a.y[1][0][:1280] - b.y[1][0][:1280]).all()
ok("one mask label for two disputes: the difference of two nonces, exactly", same("m", "m") and not same("m", "n"))


def shown(y):
    """What an open nonce shows: the first part, and the second part up to the width of a cell."""
    return np.concatenate([y[:1280], centred(middle(cells_of(y)) - mat_vec(ahat, y[:1280] % Q, ZETAS))])


rest, pairs = ifft(part[1]["x"] * fft(a.c)).ravel() / np.repeat(VAR[:, 0], 256), []  # the judge holds the rest, and all draws take one challenge
for _ in range(20000):
    x = rng.standard_normal(257)
    y, g = nonce(part[1], dict(a.t[1], hat=x / np.linalg.norm(x), radius=chi.rvs(257, random_state=rng)))
    others, n = STEP * coin() + 2 * B * rng.standard_normal(), STEP * score(part[1], g, a.c)
    pairs.append((rest @ shown(y), min(others + n, 0.15), min(others + B * rng.standard_normal(), 0.15), n, others + n))
pairs = np.array(pairs)
z = -np.corrcoef(pairs.T)[0, 1:3] * len(pairs)**0.5
ok(f"audited and scored: 20,000 open nonces lean {z[0]:.0f} deviations toward the rest, against {abs(z[1]):.0f}", z[0] > 6 and abs(z[1]) < 3)
kept = pairs[(pairs[:, 4] >= LEVEL) & (pairs[:, 4] < LEVEL + WINDOW)]
summed = kept[:, 0] + 2 * pairs[:, 0].std() * rng.standard_normal(len(kept))  # the other four responses hide this one
z = -np.corrcoef([summed, kept[:, 3], kept[:, 4]])[0, 1:] * len(kept)**0.5
ok(f"a pool opened after its releases: the scores of {len(kept)} releases lean {z[0]:.0f} deviations, against {abs(z[1]):.0f}", z[0] > 10 and abs(z[1]) < 3)

spread = {True: [], False: []}
for _ in range(300):
    g = rng.standard_normal((8, 256))
    for picked in spread:
        total = g[0]
        for x in g[1:]:
            fit = ifft(fft(total) * fft(x).conj())
            total = total + turn(x, int(abs(fit).argmax()) + 256 * (fit[abs(fit).argmax()] < 0) if picked else int(rng.integers(512)))
        spread[picked].append(total @ total / 2048)
s1, s0 = (np.mean(spread[k])**0.5 for k in (True, False))
ok(f"turns picked after the toss, on a flat kappa: eight cheaters' scores spread {s1:.2f} times as wide, against {s0:.2f}", s1 > 1.25 and abs(s0 - 1) < 0.03)

tone = np.cos(np.pi * 11 * np.arange(256) / 256) / (128 * 49)**0.5  # a kappa on one pair of roots, in units of B
kc = [ifft(fft(tone) * fft(c)) for c in (_m.sample_in_ball(PS, rng.bytes(48)) for _ in range(5000)) if _steer.admissible(PS, c)]
fit, totals = [x for x in kc if x @ x <= 1], {True: [], False: []}  # on other challenges these cheaters have no proof
for x in fit * 5:
    g = rng.standard_normal((8, 257))
    for picked in totals:
        turns = [int(np.argmax((fft(y)[5] * np.exp(-1j * np.pi * 11 * np.arange(512) / 256)).real)) if picked else int(rng.integers(512)) for y in g[:, :256]]
        totals[picked].append(x @ sum(turn(y, e) for y, e in zip(g[:, :256], turns)) + (1 - x @ x)**0.5 * g[:, 256].sum())
s1, s0 = (np.mean(np.square(totals[k]) / 8)**0.5 for k in (True, False))
ok(f"the same on a kappa at one pair of roots, over the {len(fit) / len(kc):.0%} of challenges that fit under B: {s1:.2f} times as wide, against {s0:.2f}", s1 > 1.6 and abs(s0 - 1) < 0.05)
