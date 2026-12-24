"""The late-binding form of Pingo (proofs/pingo-adaptive.md), as a toy: five signers, f = 2, three active, a dealt key on stock pieces.

Run: python3 adaptive_sign_toy.py   (about three minutes)

It is pingo_toy.py with veils before the cut and sixteen radii in the leaf. The coin and the key are dealt, floats stand for exact reals,
and commitments, pair masks and locks on responses are left out. Part 1 signs for a stock verifier, and checks the proofs of the first four
attempts that pass. Gates are not part of this loop: the lines on gates compare the covers that a keeper adds with those that the sent gates
give, and late_pingo_inputs.py plays them in messages. Part 2 plays a signer that knows the challenge and tries to move its score, under all
rules and with one rule dropped. All five signers check its proof alone. The first attempt is picked for a shell from 4 on and a low honest
score, where a smaller radius gains most.
"""
from itertools import combinations
from math import ceil, expm1, isqrt

import numpy as np
from scipy.stats import chi

from _adaptive import slack
from _adaptive_proof import *
from _pingo import CUT, NORM, PS, ROUNDING, STEP, TAILS, WINDOW, margin, rime
from _shared_fixed import four, rest, three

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


def latent(O, shift):
    x = rng.standard_normal(257)
    hat = x / np.linalg.norm(x)
    a, u = np.floor(NORM * hat + rng.random(257)).astype(np.int64), int(rng.integers(M))
    radii = [chi.isf(CUT + (1 - CUT) * rng.uniform(low, high), 257) for high, low in zip(TAILS, TAILS[1:] + (0,))]  # drawn before the toss
    shell = max(l for l in range(16) if (u + shift) % M <= BOUND[l])
    return dict(hat=hat, a=a, u=u, radii=[round(4096 * r) for r in radii], shell=shell, radius=radii[shell], O=O, shift=shift)


def veil(i, name):
    """The sum of the veils of signer i: uniform values modulo q by rejection on 23 bits, added toward a higher place."""
    total = np.zeros(1536, np.int64)
    for l in set(ACTIVE) - {i}:
        raw = np.frombuffer(H(G.pair[min(i, l), max(i, l)], "veil", name, size=3 * 1700), np.uint8).reshape(-1, 3).astype(np.int64)
        x = (raw[:, 0] | raw[:, 1] << 8 | raw[:, 2] << 16) % 2**23
        total += (1 if i < l else -1) * x[x < Q][:1536]
    return total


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
    shell = cheat.get("shell", t["shell"])
    rad = cheat.get("radius", t["radii"][shell])
    room = BI**2 - kc @ kc
    pad, r = cheat.get("sign", 1) * isqrt(room), (t["u"] + t["shift"]) % M
    f = np.concatenate([kc, [pad]]) @ (pub["O"] @ a)
    gap, sums = cheat.get("gap", SCALE * n + pub["half"] + rad * f), G.parity(0, i, pub["coin"])
    low = 0 if cheat.get("one_sided") else LOWER[shell]
    big, left = four(4 * (r - low) * (BOUND[shell] - r) + 1) if low <= r <= BOUND[shell] else [0] * 4, rest(max(pub["tol"]**2 - gap**2, 0))
    x[RADII] = cheat.get("radii", t["radii"])
    put("direction", a), put("rank", t["u"]), put("wrap", (t["u"] + t["shift"]) // M), put("radius", rad), put("pad", pad)
    put("shell", [int(l == shell) for l in range(1, 16)]), put("product", f), put("gap", gap), put("parity", sums // 2)
    put("norm_squares", sq((NORM + 8)**2 - a @ a, 20)), put("rank_root", big[0]), put("rank_squares", big[1:])
    put("radius_squares", sq(rad * (HIGH[shell] - rad), 34)), put("pad_squares", sq(room - pad**2, 24) + sq(2 * pad - room + pad**2, 24))
    put("gap_root", left[0]), put("gap_second", left[1]), put("gap_rest", left[2]), put("carry", (pub["o"] + G.rho(i, pub["coin"]) - n) // 2**13)
    return x


def public(i, t, c, n, name, view):
    v = np.array([*t["a"].tolist(), t["u"], *t["radii"]], dtype=object) - CENTRE[:LEAF] + G.mask(0, i, name)[:LEAF]
    return dict(leaf=(H("leaf", list(v)), H("leaf", list(v[:258]))), c=c, shift=t["shift"], O=np.array(np.rint(t["O"] * 2**24).astype(np.int64).tolist(), dtype=object), B=BI, view=view,
                o=(n - G.rho(i, name)) % 2**13, coin=name, half=round(SCALE * (BI / UNIT)**2 / 2 / STEP), tol=int(SCALE * (margin(B) - 0.001 * B) / STEP))


def check(proofs, pubs, name, masked, rules=(), labels=None):
    """True if the keys of all three keepers open."""
    label = H("view", name, [(pubs[i]["view"], pubs[i]["o"], list(p["v"]), p["sent"], p["x"]) for i, p in proofs.items()])  # name holds the attempt
    delta = {}
    for j in G.S:
        parts = [point(G, j, i, name, "pool", proofs[i], masked[i], pubs[i], rules) for i in proofs]
        if None in parts:
            return False
        delta[j] = sum(a * b for a, b in zip(field(label, n=len(parts)), parts)) % P
    labels = labels or {}
    return all(sum(lock_share(G, j, i, labels.get(j, label), delta[j]) for j in G.S) % P == lock_key(G, i, label) for i in ACTIVE)


secret, part = keygen()
seed = rng.bytes(32)
ahat = expand_a(PS, seed)
t1, t0 = power2round((mat_vec(ahat, secret[:1280], ZETAS) + secret[1280:]) % Q)
pk, key = pk_encode(seed, t1), _steer.Key(PS, ahat, t0, SECOND, flips=6)
masked = {i: part[i]["kappa"] + G.kappa_mask(0, i, "pool") for i in ACTIVE}

count, CHECKED = dict(attempts=0, passed=0, checked=0, opened=0, signed=0, verified=0, forged=0, again=0), 4
SIGN, image = 100, lambda y: (mat_vec(ahat, y[:1280], ZETAS) + y[1280:]) % Q
cut = lambda w: w // 8184
while count["signed"] < SIGN:
    count["attempts"] += 1
    name, msg = ("block", count["attempts"]), rng.bytes(16)
    t = {i: latent(*rotation(name, i)) for i in ACTIVE}
    y, veiled = {}, {}
    for i in ACTIVE:
        while i not in veiled or veiled[i].max() == Q - 1:
            count["again"] += i in veiled
            y[i] = nonce(part[i], t[i])
            veiled[i] = (image(y[i][0]) + veil(i, name)) % Q
    cells = sum(cut(veiled[i]) for i in ACTIVE)
    offset, w1, ctilde, c = _steer.steer(key, message_hash(pk, b"", msg), ((2 * (cells % 1024) + 3) * Q >> 11) % Q)
    n = {i: score(part[i], y[i][1], c) for i in ACTIVE}
    d = (coin() + sum(G.rho(i, name) for i in ACTIVE)) % 2**13
    if not LOW <= (d + sum((n[i] - G.rho(i, name)) % 2**13 for i in ACTIVE)) % 2**13 < HIGH_END:
        continue
    count["passed"] += 1
    if count["checked"] < CHECKED:
        pubs = {i: public(i, t[i], c, n[i], name, ctilde) for i in ACTIVE}
        proofs = {i: prove(G, i, name, witness(i, part[i], t[i], n[i], pubs[i]), part[i]["kappa"], pubs[i]) for i in ACTIVE}
        count["checked"] += 1
        count["opened"] += check(proofs, pubs, name, masked)
    z = offset + sum(y[i][0][:1280] for i in ACTIVE) + times(c, sum(part[i]["six"] for i in ACTIVE).ravel()[:1280]) // 6
    sig = _steer.combine(PS, ahat, t1, w1, ctilde, c, z % Q)
    if sig:
        count["signed"] += 1
        count["verified"] += stock_verify(PS, pk, b"", msg, sig)
        count["forged"] += stock_verify(PS, pk, b"", msg + b"x", sig)
print("1.", count, f"; {count['attempts'] / count['signed']:.1f} attempts for a signature")
assert count["opened"] == CHECKED and count["verified"] == SIGN and count["forged"] == 0 and 4.5 < count["attempts"] / SIGN < 7.5

near = lambda w, cells: np.mean(abs((w - 8184 * cells - 4092 + Q // 2) % Q - Q // 2) < 4093)
print(f"   cells that lie at the image of the signer's own nonce: {near(image(y[1][0]), cut(veiled[1])):.3f} with veils, {near(image(y[1][0]), cut(image(y[1][0]))):.3f} without")
assert near(image(y[1][0]), cut(veiled[1])) < 0.01

gate = lambda ct, j, i: H(G.pair[min(i, j), max(i, j)], "gate", ct, j, i, size=32)
cover = lambda ct, i, senders, got: sum(int.from_bytes(H("cover", ct, j, i, got(j), size=48), "little") for j in senders) % 2**384
for senders, what in ((lambda i: set(G.S) - {i}, "from all signers"), (lambda i: set(G.S) - set(ACTIVE), "from idle signers only (control)")):
    bound = {j: b"one" for j in G.S} | {2: b"two"}  # the active signer 2 is bound to another content
    opens = [cover(bound[i], i, senders(i), lambda j: gate(bound[i], j, i)) == cover(bound[i], i, senders(i), lambda j: gate(bound[j], j, i)) for i in (1, 3)]
    print(f"   gates {what}: with split contents the states of keepers 1 and 3 open: {opens}")
    assert opens == [what.endswith(")")] * 2

print(f"2. A fallen signer moves its score by some units (s = {slack(B)}): passes under all rules, passes with the rule dropped")
i, p = 1, part[1]


def passes(t, n, rules=(), **cheat):
    name = ("late", n, rules, tuple(cheat))
    pub = public(i, t, c, n, name, ctilde)
    return check({i: prove(G, i, name, witness(i, p, t, n, pub, **cheat), p["kappa"], pub, rules)}, {i: pub}, name, masked, rules)


def forced(t, radius):
    kc = ring(p["kappa"], c)
    return round((-np.append(kc.astype(float), (BI**2 - kc @ kc)**0.5) / UNIT @ (t["O"] @ t["a"]) / NORM * radius / 4096 - (BI / UNIT)**2 / 2) / STEP)


O, shift = rotation("cheat")
t = next(x for x in (latent(O, shift) for _ in range(10**5)) if x["shell"] >= 4 and forced(x, x["radii"][x["shell"]]) < -90)
honest = score(p, nonce(p, t)[1], c)
moves = [d for d in range(-5, 6) if passes(t, honest + d)]
print(f"   honest score {honest} in shell {t['shell']}; the moves that pass: {moves}")
assert 0 in moves and max(map(abs, moves)) <= slack(B)
for what, rule, cheat in (("the radius of shell 0", "lower", dict(shell=0)), ("a radius of zero", "pick", dict(radius=0)),
                          ("a radius of zero, also in the list of radii", "leaf", dict(radius=0, radii=[0 if l == t["shell"] else r for l, r in enumerate(t["radii"])]))):
    n = forced(t, cheat.get("radius", t["radii"][0]))
    out = [passes(t, n, (), **cheat), passes(t, n, (rule,), **cheat, one_sided=rule == "lower")]
    print(f"   {what}: a move of {n - honest}, {out[0]}, {out[1]} (without {dict(lower='the lower end in (R3)', pick='(R11)', leaf='the radii in the leaf')[rule]})")
    assert out == [False, True] and abs(n - honest) > slack(B)

reach = set()
for r in range(8):
    t = latent(*rotation("more", r))
    honest = score(p, nonce(p, t)[1], c)
    reach.update(d for d in range(-4, 5) if passes(t, honest + d))
print(f"   on eight more attempts, as they come, the moves that pass under all rules: {sorted(reach)}")
assert max(map(abs, reach)) <= slack(B)
