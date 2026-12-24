"""Pingo (Glaze with a check on shares), as a toy: five signers with f = 2, three active, a dealt key for 3 of 5 on stock pieces.

Run: python3 pingo_toy.py   (a few minutes)

Latents, nonces, steering, scores, the check and the keys of the locks are real, at true sizes. The coin is dealt from its two alias tables,
floats stand for exact reals (shared_fixed_toy.py runs the integer programs), and commitments, lock vectors and pair masks of responses are left out.
Part 1 signs for a stock verifier, and runs proofs and locks on the first six attempts that pass.
Part 2 plays a cheating prover beside two honest ones (proofs/pingo.md, section 8), against all rules and with the named rule dropped (two rules in the last line).
There each block has one attempt and one leaf for each prover, the toss is a hash of the leaves, and the challenge is the last one of part 1. The cheater waits for
a block in which its lie leaves the scores that Lemma 2 allows, and for a coin that puts its total, and no lawful total, in the window.
For a score of minus nine nats this is the top value of the coin, at a chance of 2^-14.
"""
from itertools import combinations, count as onward
from math import ceil, expm1, floor, isqrt, log

import numpy as np
from scipy.stats import chi
from sympy import isprime, sqrt_mod

from _pingo import CUT, NORM, PS, ROUNDING, STEP, TAILS, WINDOW, margin, rime
from _shared_fixed import four, rest, three
from _shared_proof import *

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, expand_a, mat_vec, message_hash = _mldsa.Q, _mldsa.ZETAS, _mldsa.expand_a, _mldsa.mat_vec, _mldsa.message_hash
pk_encode, power2round, stock_verify, times = _mldsa.pk_encode, _mldsa.power2round, _mldsa.stock_verify, _mldsa.times

FIRST, SECOND, B, LEVEL, CHAIN, ACTIVE = 107500, 21750, 0.1060, 1.73, 14, (1, 2, 3)
rng, G = np.random.default_rng(5), Group(5, 2, 43, np.random.default_rng(6))
_steer.FILTER[65] = 1001  # the root mean square of |c|^2 - 49 is at most 44.76
VAR = np.repeat([FIRST**2 / 3, SECOND**2 / 3 - ROUNDING], [5, 6])[:, None]
RESERVE = max(1200**2 / VAR[-1, 0], 32 * 1183**2 / VAR[0, 0])
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
UNIT = 2**14 / STEP  # the scale of kappa, of the pad and of B
BI, LOW, HIGH_END = int(B * UNIT), ceil(LEVEL / STEP), ceil((LEVEL + WINDOW) / STEP)


def alias(ratio):
    """Sixteen masses in proportion to 2^(-ratio j / 256), as thresholds of 43 bits and aliases."""
    from mpmath import mp, mpf
    mp.prec = 200
    w = [mpf(2)**(-mpf(j) * ratio / 256) for j in range(16)]
    n = [int(x / sum(w) * 2**47 + 0.5) for x in w]
    n[0] += 2**47 - sum(n)
    error = max(abs(a / mpf(2)**47 * sum(w) / x - 1) for a, x in zip(n, w))
    small, large, thr, to = [j for j in range(16) if n[j] < 2**43], [j for j in range(16) if n[j] >= 2**43], [2**43] * 16, list(range(16))
    while small:
        s, g = small.pop(), large.pop()
        thr[s], to[s], n[g] = n[s], g, n[g] - (2**43 - n[s])
        (small if n[g] < 2**43 else large).append(g)
    return thr, to, float(error)


TABLES = alias(1), alias(16)


def coin():
    pick = lambda t: (lambda j: j if rng.integers(2**43) < t[0][j] else t[1][j])(rng.integers(16))
    ones = next((l for l in range(CHAIN) if rng.integers(2) == 0), None)
    top = 256 * round(((LOW + HIGH_END) / 2 + 4096 - 128) / 256) if ones is None else 256 * ones
    return top + pick(TABLES[0]) + 16 * pick(TABLES[1])


def keygen():
    while True:
        sets = list(combinations(G.S, 2))
        s = rng.integers(-4, 5, (10, 11, 256))
        six = {i: sum(6 // len(set(ACTIVE) - set(U)) * s[n] for n, U in enumerate(sets) if i not in U) for i in ACTIVE}
        part = {}
        for i in ACTIVE:
            x = fft(six[i] / 6)
            gamma = (abs(x)**2 / VAR).sum(axis=0)
            need = UNIT * np.sqrt(gamma / (1 - RESERVE))
            k = np.rint(ifft(need)[:128]).astype(np.int64)
            spectrum = lambda: fft(np.concatenate([k, [0], -k[:0:-1]])).real
            k[0] += int(np.ceil((need - spectrum()).max())) + 1
            part[i] = dict(x=x, gamma=gamma, kappa=np.array(k.tolist(), dtype=object), hat=spectrum() / UNIT, six=six[i])
        if all(49 * (p["hat"]**2).mean() + 44.76 * (p["hat"]**2).std() <= (BI / UNIT)**2 for p in part.values()):
            return s.sum(axis=0).ravel(), part


def rotation(*label):
    g = np.random.default_rng(int.from_bytes(H(*label, size=16), "little"))
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return q * np.sign(np.diag(r)), int(g.integers(M))


def fix(direction=None):
    x = rng.standard_normal(257) if direction is None else direction
    hat = x / np.linalg.norm(x)
    return dict(hat=hat, a=np.floor(NORM * hat + rng.random(257)).astype(np.int64), u=int(rng.integers(M)))


def force(t, O, shift):
    shell = max(l for l in range(16) if (t["u"] + shift) % M <= BOUND[l])
    tail = rng.uniform(TAILS[shell + 1] if shell < 15 else 0, TAILS[shell])
    return dict(t, shell=shell, radius=chi.isf(CUT + (1 - CUT) * tail, 257), O=O, shift=shift)


def latent(O, shift): return force(fix(), O, shift)


def nonce(p, t):
    g, n0 = t["radius"] * t["O"] @ t["hat"], rng.standard_normal((11, 256)) * np.sqrt(VAR)
    phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
    pull = fft(g[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / VAR).sum(axis=0)
    return np.rint(n0 + ifft(p["x"] * pull)).astype(np.int64).ravel(), g


def score(p, g, c):
    kc = ring(p["kappa"], c)
    theta = -(kc.astype(float) @ g[:256] + (BI**2 - kc @ kc)**0.5 * g[256]) / UNIT - (BI / UNIT)**2 / 2
    theta += STEP * (rng.random() + rng.random() - 1) / 2**10  # the dither; its constant, 2^-32 of a unit, is below these floats
    low = np.floor(theta / STEP)
    return int(low) + int(rng.random() < expm1(theta - STEP * low) / expm1(STEP))


def witness(i, p, t, n, pub, **cheat):
    """The entries of a proof. A range that is false gets squares of zero."""
    x, put = np.zeros(len(SIZES), dtype=object), lambda name, v: x.__setitem__(PLACE[name], v)
    sq = lambda value, bits: three(4 * value + 1, bits) if 0 <= value < 2**(bits - 2) else [0, 0, 0]
    a, kc = np.array(t["a"].tolist(), dtype=object), ring(p["kappa"], pub["c"])
    shell, rad = cheat.get("shell", t["shell"]), cheat.get("radius", round(4096 * t["radius"]))
    room = BI**2 - kc @ kc
    pad, r = cheat.get("sign", 1) * isqrt(room), (t["u"] + t["shift"]) % M
    f = np.concatenate([kc, [pad]]) @ (pub["O"] @ a)
    gap, sums = cheat.get("gap", SCALE * n + pub["half"] + rad * f), G.parity(0, i, pub["coin"])
    big, left = four(4 * r * (BOUND[shell] - r) + 1) if r <= BOUND[shell] else [0] * 4, rest(max(pub["tol"]**2 - gap**2, 0))
    put("direction", a), put("rank", t["u"]), put("wrap", (t["u"] + t["shift"]) // M), put("radius", rad), put("pad", pad)
    put("shell", [int(l == shell) for l in range(1, 16)]), put("product", f), put("gap", gap), put("parity", sums // 2)
    put("norm_squares", sq((NORM + 8)**2 - a @ a, 20)), put("rank_root", big[0]), put("rank_squares", big[1:])
    put("radius_squares", sq(rad * (HIGH[shell] - rad), 34)), put("pad_squares", sq(room - pad**2, 24) + sq(2 * pad - room + pad**2, 24))
    put("gap_root", left[0]), put("gap_second", left[1]), put("gap_rest", left[2]), put("carry", (pub["o"] + G.rho(i, pub["coin"]) - n) // 2**13)
    return x


def public(i, t, c, n, name, view):
    return dict(c=c, shift=t["shift"], O=np.array(np.rint(t["O"] * 2**24).astype(np.int64).tolist(), dtype=object), B=BI, view=view,
                o=(n - G.rho(i, name)) % 2**13, coin=name, half=round(SCALE * (BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * (margin(B) - 0.001 * B) / STEP))


def points(proofs, pubs, name, masked, rules=()):
    """The view, its weights and each signer's point of the check value, or None if a signer refuses a length."""
    label = H("view", name, [(pubs[i]["view"], pubs[i]["o"], list(p["v"]), p["sent"], p["x"]) for i, p in proofs.items()])  # name holds the attempt
    weights, delta = dict(zip(proofs, field(label, n=len(proofs)))), {}
    for j in G.S:
        parts = {i: point(G, j, i, name, "pool", proofs[i], masked[i], pubs[i], rules) for i in proofs}
        if None in parts.values():
            return None
        delta[j] = sum(weights[i] * parts[i] for i in proofs) % P
    return label, weights, delta


def check(proofs, pubs, name, masked, rules=(), labels={}):
    """The number of keepers whose keys open."""
    got = points(proofs, pubs, name, masked, rules)
    return sum(sum(lock_share(G, j, i, labels.get(j, got[0]), got[2][j]) for j in G.S) % P == lock_key(G, i, got[0]) for i in ACTIVE) if got else 0


secret, part = keygen()
seed = rng.bytes(32)
ahat = expand_a(PS, seed)
t1, t0 = power2round((mat_vec(ahat, secret[:1280], ZETAS) + secret[1280:]) % Q)
pk, key = pk_encode(seed, t1), _steer.Key(PS, ahat, t0, SECOND, flips=6)
masked = {i: part[i]["kappa"] + G.kappa_mask(0, i, "pool") for i in ACTIVE}
print(f"alias tables: masses within 2^{log(TABLES[0][2], 2):.1f} and 2^{log(TABLES[1][2], 2):.1f} of the geometric ones")

count, CHECKED = dict(attempts=0, passed=0, checked=0, opened=0, signed=0, verified=0, forged=0), 6
SIGN = 200
while count["signed"] < SIGN:
    count["attempts"] += 1
    name, msg = ("block", count["attempts"]), rng.bytes(16)
    t = {i: latent(*rotation(name, i)) for i in ACTIVE}
    y = {i: nonce(part[i], t[i]) for i in ACTIVE}
    cells = sum((lambda w: (w + (w >> 10)) >> 13)((mat_vec(ahat, y[i][0][:1280], ZETAS) + y[i][0][1280:]) % Q) for i in ACTIVE)
    offset, w1, ctilde, c = _steer.steer(key, message_hash(pk, b"", msg), ((2 * (cells % 1024) + 3) * Q >> 11) % Q)
    n = {i: score(part[i], y[i][1], c) for i in ACTIVE}
    d = (coin() + sum(G.rho(i, name) for i in ACTIVE)) % 2**13
    if not LOW <= (d + sum((n[i] - G.rho(i, name)) % 2**13 for i in ACTIVE)) % 2**13 < HIGH_END:
        continue
    count["passed"] += 1
    if count["checked"] < CHECKED:
        pubs = {i: public(i, t[i], c, n[i], name, ctilde) for i in ACTIVE}
        proofs = {i: prove(G, i, name, "pool", witness(i, part[i], t[i], n[i], pubs[i]), part[i]["kappa"], pubs[i]) for i in ACTIVE}
        count["checked"] += 1
        count["opened"] += check(proofs, pubs, name, masked) == 3
    z = offset + sum(y[i][0][:1280] for i in ACTIVE) + times(c, sum(part[i]["six"] for i in ACTIVE).ravel()[:1280]) // 6
    sig = _steer.combine(PS, ahat, t1, w1, ctilde, c, z % Q)
    if sig:
        count["signed"] += 1
        count["verified"] += stock_verify(PS, pk, b"", msg, sig)
        count["forged"] += stock_verify(PS, pk, b"", msg + b"x", sig)
mean = count["attempts"] / SIGN
print("1.", count, f"; {mean:.1f} +- {(mean * (mean - 1) / SIGN)**0.5:.1f} attempts for a signature")
assert count["opened"] == CHECKED and count["verified"] == SIGN and count["forged"] == 0 and 5.1 < mean < 7.1

lean = {True: [], False: []}
shift = {i: ifft(part[i]["x"] * fft(c)).ravel() for i in ACTIVE}
weigh = sum(shift.values()) / np.repeat(VAR[:, 0], 256)
unit, O = (3 * weigh @ sum(shift.values()))**0.5, rotation("lean")[0]
for _ in range(8000):
    y = {i: nonce(part[i], latent(O, 0)) for i in ACTIVE}
    along = weigh @ sum(y[i][0] + shift[i] for i in ACTIVE) / unit
    lean[False].append(along)
    if LOW <= (coin() + sum(score(part[i], y[i][1], c) for i in ACTIVE)) % 2**13 < HIGH_END:
        lean[True].append(along)
for on in lean:
    print(f"   test {'on' if on else 'off'}, {len(lean[on])} of 8000: the sum leans {np.mean(lean[on]):.3f} +- {len(lean[on])**-0.5:.3f} deviations along its shift")
assert abs(np.mean(lean[True])) < 3 * len(lean[True])**-0.5 and np.mean(lean[False]) > 0.07

print("2. signer 1 cheats: its score in nats, the lawful scores, what is false in its proof, and the locks that open under all rules and with the rule dropped")
i, p = 1, part[1]
RULES = {"(R1)": "norm", "(R3)": "rank", "(R4)": "radius", "(R5)": "pad1", "(R6)": "pad2", "(R7)": "product", "(R8)": "gap", "(R9)": "bound",
         "the lengths": "range", "all entries in the first call": "hash", "roots before the toss": "order"}
EQUATIONS, ENTRY = list(RULES)[:8] + ["(R2)"] * 16 + ["(R10)"] * 13, dict(gap_rest="z", norm_squares="squares in (R1)")
inside = lambda v: LOW <= v % 2**13 < HIGH_END
leaf = lambda j, name, early: H("leaf", name, j, list(early))


def forced(t, radius, sign=1):
    kc = ring(t["kappa"], c)
    k = np.append(kc.astype(float), sign * (BI**2 - kc @ kc)**0.5) / UNIT
    return round((-k @ (t["O"] @ t["a"]) / NORM * radius - (BI / UNIT)**2 / 2) / STEP)


def lawful(t):
    """The least and the largest score that Lemma 2 (a) allows for this direction, kappa, rank and challenge. A long direction is read at the lawful length on its line."""
    ends, room = (forced(t, 0), forced(t, HIGH[t["shell"]] / 4096)), margin(B) / STEP + 1
    return floor(min(ends) - room), ceil(max(ends) + room)


def block(name, stretch=1, kappa=None):
    """Masked kappa and leaves, then the toss, then latents and honest scores. The cheater commits to its direction times stretch, and may send another kappa."""
    t = {j: dict(fix(), kappa=kappa if j == i and kappa is not None else part[j]["kappa"]) for j in ACTIVE}
    early = lambda j: np.array((t[j]["a"] * (stretch if j == i else 1)).tolist() + [t[j]["u"]], dtype=object) - CENTRE[:258] + G.mask(0, j, name)[:258]
    leaves = {j: leaf(j, name, early(j)) for j in ACTIVE}
    t = {j: force(t[j], *rotation(name, leaves, j)) for j in ACTIVE}
    return t, leaves, {j: score(part[j], t[j]["radius"] * t[j]["O"] @ t[j]["hat"], c) for j in ACTIVE}


def proved(name, t, n, x, rules=()):
    """The proofs of a call, with honest entries at signers 2 and 3 and the entries x at the cheater, then public values, name and masked kappa."""
    pubs = {j: public(j, t[j], c, n[j], name, ctilde) for j in ACTIVE}
    proofs = {j: prove(G, j, name, "pool", x if j == i else witness(j, t[j], t[j], n[j], pubs[j]), t[j]["kappa"], pubs[j], rules) for j in ACTIVE}
    return proofs, pubs, name, {j: t[j]["kappa"] + G.kappa_mask(0, j, "pool") for j in ACTIVE}


def admits(leaves, d, proofs, pubs, name, _):
    """The tests of leaves and window in Answer. They read public values, so all signers reach one verdict."""
    return all(leaf(j, name, proofs[j]["v"][:258]) == leaves[j] for j in ACTIVE) and inside(d + sum(pubs[j]["o"] for j in ACTIVE))


def false_in(name, leaves, x, kappa, pub):
    """The equations that the entries x miss modulo P, and the tests of lengths and leaf that their masked values miss."""
    v, out = x - CENTRE + G.mask(0, i, name), []
    for e, rule in enumerate(EQUATIONS):
        X, Y, Z = vectors(x, kappa, G.parity(0, i, name), 0, pub, [int(k == e) for k in range(37)])
        out += [rule] * ((X @ Y - Z) % P != 0)
    out += ["the length of " + ENTRY.get(e, e) for e, at in PLACE.items() if any(abs(a) >= b for a, b in zip(v[at], G.range[at]))]
    return out + ["the leaf"] * (leaf(i, name, v[:258]) != leaves[i])


def call(what, lie, stretch=1, gain=8, kappa=None):
    """The first block in which the lie passes the lawful scores by gain steps, or falls 3,000 steps under them, with a coin that puts its total in the window and no lawful total.
    The cheater can tell, since d and the masked scores of the others show the sum of the coin and their scores."""
    for k in onward():
        t, leaves, n = block((what, k), stretch, kappa)
        (low, high), (t[i], n[i], cheat) = lawful(t[i]), lie(dict(t[i], a=t[i]["a"] * stretch))
        if n[i] > high + gain or n[i] < low - 3000:
            break
    fits = lambda e: inside(e + n[i]) and not any(inside(e + m) for m in range(low, high + 1))
    d = next(e for e in iter(coin, None) if fits(e + n[2] + n[3])) + sum(G.rho(j, (what, k)) for j in ACTIVE)
    return (what, k), t, leaves, n, d % 2**13, cheat, (low, high)


def play(what, rule, lie, mend=None, false=None, **more):
    name, t, leaves, n, d, cheat, ends = call(what, lie, **more)
    pub = public(i, t[i], c, n[i], name, ctilde)
    x = witness(i, t[i], t[i], n[i], pub, **cheat)
    x, out = mend(x, pub, name) if mend else x, []
    for rules in ((), (RULES[rule],)):
        sent = proved(name, t, n, x, rules)
        last = leaves | {i: leaf(i, name, sent[0][i]["v"][:258])} if "order" in rules else leaves  # a leaf that is sent after the toss
        out.append(check(*sent, rules) if admits(last, d, *sent) else 0)
    found = false_in(name, leaves, x, t[i]["kappa"], pub)
    print(f"   {what}: {n[i] * STEP:.2f}; {ends[0] * STEP:.2f} to {ends[1] * STEP:.2f}; {' and '.join(found)}; {out[0]} of 3, and {out[1]} of 3 without {rule}")
    assert out == [0, 3] and found == (false or [rule])


nats = lambda x, **cheat: lambda t: (t, round(x / STEP), cheat)
long = lambda t: (t, forced(t, t["radius"]), {})
play("a score of three nats", "(R9)", nats(3))
play("a score of minus nine nats", "(R9)", nats(-9))
play("a gap of zero, claimed", "(R8)", nats(3, gap=0))
play("a direction thirty times too long", "(R1)", long, stretch=30, gain=400)
play("the top shell, claimed", "(R3)", lambda t: (t, forced(t, 24), dict(shell=15, radius=4096 * 24)))
play("a radius of 200", "(R4)", lambda t: (t, forced(t, 200), dict(radius=4096 * 200)), gain=400)
play("the pad with the other sign", "(R6)", lambda t: (t, forced(t, t["radius"], -1), dict(sign=-1)))


def search(n):  # a cheater's three squares for a long n = 1 mod 4, by a search for a prime
    while True:
        y = 2 * (int.from_bytes(rng.bytes(40), "little") % (isqrt(n) // 2 + 1))
        if isprime(n - y * y):
            a, b = n - y * y, sqrt_mod(n - y * y - 1, n - y * y)
            while b * b > n - y * y:
                a, b = b, a % b
            return [y, b, isqrt(n - y * y - b * b)]


def owed(x, pub, name):  # the rest of (R9) takes the whole difference, which is negative
    x[PLACE["gap_rest"]] = pub["tol"]**2 - x[PLACE["gap"]][0]**2
    return x


def wrap(x, pub, name):  # any residue is a sum of three squares modulo P
    x[PLACE["norm_squares"]] = search(4 * ((NORM + 8)**2 - x[:257] @ x[:257] + P) + 1)
    return x


play("a long negative rest", "the lengths", nats(3), owed, false=["the length of z"])
play("squares that wrap modulo P", "the lengths", long, wrap, stretch=30, gain=400, false=["the length of squares in (R1)"])


def aim(x, pub, name):  # the batching weights are known before the late entries: the sums in (R9) and (R3) solve the batch
    b = field(first_coin(name, i, pub, x - CENTRE + G.mask(0, i, name), ("hash",)), n=37)
    for part_ in ("rank_root", "rank_squares", "gap_root", "gap_second", "gap_rest"):
        x[PLACE[part_]] = 0
    X, Y, Z = vectors(x, p["kappa"], G.parity(0, i, pub["coin"]), 0, pub, b)
    goal, ratio = (Z - X @ Y) * pow(b[7], -1, P) % P, -b[1] * pow(b[7], -1, P) % P  # y1 + ratio y2 = goal
    u, v = (P, 0), (-ratio % P, 1)
    while True:
        q = (2 * (u[0] * v[0] + u[1] * v[1]) + v[0]**2 + v[1]**2) // (2 * (v[0]**2 + v[1]**2))
        u = (u[0] - q * v[0], u[1] - q * v[1])
        if u[0]**2 + u[1]**2 >= v[0]**2 + v[1]**2:
            break
        u, v = v, u
    det, want = u[0] * v[1] - u[1] * v[0], (2**140 - goal, 2**140)
    a0, a1 = (want[0] * v[1] - want[1] * v[0]) // det, (u[0] * want[1] - u[1] * want[0]) // det
    y = next(y for m in range(4) for k in range(4) for y in [(goal + (a0 + m) * u[0] + (a1 + k) * v[0], (a0 + m) * u[1] + (a1 + k) * v[1])] if y[1] % 4 == 1)
    root = isqrt(y[1]) & ~1
    x[PLACE["rank_root"]], x[PLACE["rank_squares"]] = root, search(y[1] - root * root)
    x[PLACE["gap_root"]], x[PLACE["gap_second"]], x[PLACE["gap_rest"]] = rest(y[0])
    return x


play("late entries aimed at the batch", "all entries in the first call", nats(3), aim, false=["(R3)", "(R9)"])


def late(t):  # with kappa = 0 the score reads the last place of the latent alone, so the move needs the rotation and no challenge
    t = dict(t, a=fix(-t["O"][256])["a"])
    return t, forced(t, t["radius"]), {}


NONE = np.zeros(128, dtype=object)
play("kappa = 0, and a direction picked after the toss", "roots before the toss", late, false=["the leaf"], kappa=NONE)
deviations = np.mean([late(dict(latent(*rotation("late", k)), kappa=NONE))[1] for k in range(200)]) * STEP / B
print(f"   in 200 tosses such a direction scores {deviations:.1f} deviations in the mean")
assert 15.5 < deviations < 16.5
t, leaves, n = block("true")
sent = proved("true", t, n, witness(i, p, t[i], n[i], public(i, t[i], c, n[i], "true", ctilde)))
opened = check(*sent), check(*sent, labels={5: b"another view"})
print("   true proofs open %d of 3 locks, and %d of 3 if one signer holds another view" % opened)
assert opened == (3, 0)


def twice(view, once):
    """The cheater makes two false proofs for one call, and the coordinator asks for Answer on each. The cheater computes the check values from its own masks.
    Two sums toward keeper 3 are two points of a line, and the guess is its value at zero. From one sum, signers 1 and 4 take off the pieces of the blind that they hold."""
    name, t, leaves, n, d, _, _ = call("twice", nats(3))
    pub, answered, seen, keys = public(i, t[i], c, n[i], name, ctilde), set(), [], []
    for cheat in ({}, dict(gap=0)):
        sent = proved(name, t, n, witness(i, p, t[i], n[i], pub, **cheat))
        (label, weights, delta), answer = points(*sent), [j for j in G.S if j in (1, 4) or not (once and j in answered)]
        assert admits(leaves, d, *sent)
        answered.update(answer)
        if len(answer) == 5:
            stream = label if view else name
            seen.append((weights[i] * point(G, 0, i, name, "pool", sent[0][i], sent[3][i], pub) % P, sum(lock_share(G, j, 3, label, delta[j], stream) for j in answer) % P))
            keys.append(lock_key(G, 3, stream))
    assert all(a and x != y for (a, x), y in zip(seen, keys))
    if len(seen) == 1:
        return (seen[0][1] - seen[0][0] * sum(field(x, "blind", stream, 3)[0] for U, x in G.seed.items() if U != (1, 4))) % P in keys
    (a, one), (b, two) = seen
    return (one - a * (two - one) * pow(b - a, -1, P)) % P in keys


got = twice(False, False), twice(True, False), twice(False, True)
print("   two failed checks give the key of an honest keeper: %s with neither rule, %s with the view in the labels of key and blind, %s with one Answer for a block" % got)
assert got == (True, False, False)
