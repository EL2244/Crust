"""Pingo in two rounds, as a toy: five signers, two corrupt, three active who also speak, a dealt key for 3 of 5 on stock pieces.

Run: python3 two_round_pingo_toy.py   (a few minutes)

Real, at true sizes: latents with no pad, integer masks and their residues, the mask R, labels from local products, tables, rows, the late shift,
the chain, marks and reclaim, and the response by a free residue and packed points. Dealt: the key and its masked opening, the coin E and the shared
bits b_d (here in a prime field). Left out: commitments to cells, and the proofs of a pool, whose bound on u is tested in the clear. Floats stand for exact reals, and all primes exceed five.
"""
from scipy.stats import chisquare

from _shared_proof import H, P, Group, field, pieces
from _two_round_pingo import *

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, mat_vec, times = _mldsa.Q, _mldsa.ZETAS, _mldsa.mat_vec, _mldsa.times
FIRST, SECOND, PR, K, SIGN, ACTIVE, T, F = 102500, 21250, (7, 11, 17, 29, 37, 23), 8, 100, (1, 2, 3), 5, 2
M, G, PP, S, UNIT = int(np.prod(PR)), PR[-1], P1 * P2, scale(0), 2**14  # UNIT: the test value's units in one step of the coin
ROW_ = geometry(3, 2, pad(3, 5, 19 / 9, STOCK, FIRST, SECOND)[0], PR, 0)
B, LEVEL, LOW, RATE = ROW_["b"], ROW_["top"], ROW_["L"], ROW_["p"]
W, LANES = M // G, [ceil(LABEL / log2(p)) for p in PR]
TOP, WIDTHS = ceil(LEVEL / STEP) * UNIT, (ceil(log2(G)), ceil(log2(W)))
rng, GR = np.random.default_rng(11), Group(T, F, 43, np.random.default_rng(12))
_steer.FILTER[65] = 1001
VAR = np.repeat([FIRST**2 / 3, SECOND**2 / 3 - ROUNDING], [5, 6])[:, None]
RESERVE = max(1200**2 / VAR[-1, 0], 32 * 1183**2 / VAR[0, 0])
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
mirror = lambda k: np.concatenate([k, [0], -k[:0:-1]])
SLOTS, SETS = (0, -1, -2), list(GR.seed)


def stream(p, n, *label_): return np.frombuffer(H(*label_, size=8 * n), dtype=np.uint64).astype(object).__mod__(p).astype(np.int64)
def weight(U, at, j, p): return int(np.prod([(j - u) * pow(at - u, -1, p) for u in U], dtype=object)) % p
def lagrange(j, at, p): return weight([u for u in GR.S if u != j], j, at, p)
def pads(j, among, p, n, *label_): return sum((1 if j < l else -1) * stream(p, n, GR.pair[min(j, l), max(j, l)], *label_) for l in among if l != j)


def point(j, p, make, known_to=None, at=0):
    """The point at j, modulo p, of the sum of make(U) over the sets without known_to, for the slot 'at'."""
    return sum(weight(U, at, j, p) * (np.array(make(U), dtype=object) % p).astype(np.int64) % p for U in SETS if j not in U and known_to not in U) % p


def snap(centre, step, residue, sigma):
    """A discrete Gaussian on the coset 'residue' modulo 'step', around real centres."""
    base = np.rint((centre - residue) / step)[:, None] + np.arange(-30, 31)
    w = np.exp(-((base * step + residue[:, None] - centre[:, None])**2 - (base[:, 30:31] * step + residue[:, None] - centre[:, None])**2) / (2 * sigma**2)).cumsum(axis=1)
    return (base[np.arange(len(centre)), (w < rng.random(len(centre))[:, None] * w[:, -1:]).sum(axis=1)] * step + residue).astype(np.int64)


def keygen():
    while True:
        s, part = rng.integers(-4, 5, (10, 11, 256)), {}
        for i in ACTIVE:
            x = fft(sum(s[n] / len(set(ACTIVE) - set(U)) for n, U in enumerate(SETS) if i not in U))
            gamma = (abs(x)**2 / VAR).sum(axis=0)
            need = S * np.maximum(gamma / (1 - RESERVE), gamma + (1.2 * STEP)**2 / 49)
            g = np.rint(ifft(need)[:128]).astype(np.int64)
            g[0] += int(np.ceil((need - fft(mirror(g)).real).max())) + 1
            g[0] += g[0] % 2
            part[i] = dict(x=x, gamma=gamma, g=g, hat=fft(mirror(g)).real / S)
        if all(49 * p["hat"].mean() + 44.76 * p["hat"].std() <= B * B and p["hat"].max() <= B * B / 16 for p in part.values()):
            return s.sum(axis=0).ravel(), part


def nonce(p, u, residue):
    """Centre X G^-1 u / S, covariance Sigma less X G^-1 X^T, and the first part in a given coset."""
    var = VAR - np.repeat([(2.1 * P1)**2, 0], [5, 6])[:, None]
    gamma, n0 = (abs(p["x"])**2 / var).sum(axis=0), rng.standard_normal((11, 256)) * np.sqrt(var)
    pull = fft(u) / S / p["hat"] - (1 - np.sqrt(1 - gamma / p["hat"])) / gamma * (p["x"].conj() * fft(n0) / var).sum(axis=0)
    y = (n0 + ifft(p["x"] * pull)).ravel()
    return np.concatenate([snap(y[:1280], P1, residue, 2.1 * P1), np.rint(y[1280:]).astype(np.int64)])


def latent(p, check=None):
    """u, a discrete Gaussian on the integers of covariance S^2 G, by a Gaussian rounding of deviation 2."""
    x, O = rng.standard_normal(257), np.linalg.qr(rng.standard_normal((257, 257)))[0] if check is not None else None
    kappa = np.sqrt(p["hat"] - (2 / S)**2)
    u = snap(S * ifft(kappa * fft((x if O is None else O @ x)[:256])), 1, np.zeros(256), 2)
    if O is not None:  # the bound that a pool proves, here in the clear: u less the rounded radius, kappa, rotation and direction
        r, kt = np.linalg.norm(x), fft(mirror(np.rint(ifft(kappa)[:128] * 8 * S))).real / (8 * S)
        check.append(7 * np.linalg.norm(u / S - np.rint(4096 * r) / 4096 * ifft(kt * fft((np.rint(O * 2**24) / 2**24 @ np.rint(8192 * x / r) / 8192)[:256]))))
    return u


coin = lambda: UNIT * (rng.geometric(-expm1(-STEP)) - 1)
hidden = lambda R, E, L=LOW: [int((d * W - R + L * W - 1) % M - L * W + 1 + E >= TOP) for d in range(G)]
form = lambda c: times(c, np.concatenate([c[:1], -c[:0:-1]]))[:128] * np.array([1] + [2] * 127)  # <g, form> is the sum of G |c|^2


def garble(g, name, delta, zero):
    rows, at = [], list(zero)
    for i, p in enumerate(PR[:-1]):
        cover = lambda d: [stream(PR[j], LANES[j], "row", name, g, i, d, j, list((at[i] + d * delta[i]) % p)) for j in range(i + 1, len(PR))]
        base = [-x % r for x, r in zip(cover(0), PR[i + 1:])]
        rows.append({d: [(b + d * delta[j] + x) % PR[j] for j, b, x in zip(range(i + 1, len(PR)), base, cover(d))] for d in range(1, p)})
        at[i + 1:] = [(a - b) * pow(p, -1, r) % r for a, b, r in zip(at[i + 1:], base, PR[i + 1:])]
    return rows, [H("top", name, g, d, list((at[-1] + d * delta[-1]) % G)) for d in range(G)]


def walk(g, name, rows, v, lab):
    lab = list(lab)
    for i, p in enumerate(PR[:-1]):
        d, v = v % p, v // p
        for j in range(i + 1, len(PR)):
            got = (rows[i][d][j - i - 1] if d else 0) - stream(PR[j], LANES[j], "row", name, g, i, d, j, list(lab[i]))
            lab[j] = (lab[j] - got) * pow(p, -1, PR[j]) % PR[j]
    return v, H("top", name, g, v, list(lab[-1]))


secret, part = keygen()
seed = rng.bytes(32)
ahat = _mldsa.expand_a(PS, seed)
t1, t0 = _mldsa.power2round((mat_vec(ahat, secret[:1280], ZETAS) + secret[1280:]) % Q)
pk, key = _mldsa.pk_encode(seed, t1), _steer.Key(PS, ahat, t0, SECOND, flips=6)
# Once for the pool: the masked G, the keys of labels and seeds, and the first part of the key less a value from seeds
gm = lambda i: (lambda U: pieces([11] * 128, 43, GR.seed[U], "G", i))
gsum = sum(part[i]["g"] + sum(np.array(gm(i)(U), dtype=object) for U in SETS if i not in U) for i in ACTIVE)
gpt = {(j, p): ((gsum % p).astype(np.int64) - sum(point(j, p, gm(i), i) for i in ACTIVE)) % p for j in GR.S for p in PR}
dm = lambda g, n: (lambda U: stream(PR[n], LANES[n], GR.seed[U], "delta", g, n))
DELTA = {(j, g): [point(j, p, dm(g, n), g) if j else sum(dm(g, n)(U) for U in SETS if g not in U) % p for n, p in enumerate(PR)] for g in ACTIVE for j in (0, *GR.S)}
SECOND_KEY = {(j, g): int(GR.value(j, lambda s: field(s, "second", g), g)[0]) % P for g in ACTIVE for j in (0, *GR.S)}
sm = lambda U: stream(PP, 1280, GR.seed[U], "sigma")
shat = (secret[:1280] - sum(sm(U) for U in SETS)) % PP
spt = {(j, p, at): point(j, p, sm, at=at) for j in GR.S for p in (P1, P2) for at in SLOTS}
TOL, AHEAD = [], False


def prepare(name):
    a = dict(name=name, E=coin())
    um = {(i, U): np.array(pieces([16] * 256, 43, GR.seed[U], "u", name, i), dtype=object) for i in ACTIVE for U in SETS if i not in U}
    mm = {U: stream(PP, 1280, GR.seed[U], "m", name) for U in SETS}
    usum, Y, cells, a["u"], a["y"] = 0, 0, 0, 0, 0
    for i in ACTIVE:
        r = sum(um[i, U] for U in SETS if i not in U)
        u = latent(part[i], TOL if len(TOL) < 300 else None)
        assert max(abs(u + r)) < 2**(bits(16, T, F, 43) - 1)
        m = (sum(mm[U] for U in SETS if min(set(ACTIVE) - set(U)) == i) + pads(i, ACTIVE, PP, 1280, "Y", name)) % PP
        y = nonce(part[i], u, -m % P1)
        w = (mat_vec(ahat, y[:1280], ZETAS) + y[1280:]) % Q
        usum, Y, cells, a["u"], a["y"] = usum + u + r, Y + (y[:1280] + m) % P2, cells + ((w + (w >> 10)) >> 13), a["u"] + u, a["y"] + y
    a["Y"], a["w"] = Y % P2 * P1 * pow(P1, -1, P2) % PP, ((2 * (cells % 1024) + 3) * Q >> 11) % Q
    a["m"] = {(j, p, at): point(j, p, mm.get, at=at) for j in GR.S for p in (P1, P2) for at in SLOTS}
    a["upt"] = {(j, p): ((usum % p).astype(np.int64) - sum(point(j, p, lambda U: um[i, U], i) for i in ACTIVE)) % p for j in GR.S for p in PR}
    a["R"], rpt = 0, {(j, p): 0 for j in GR.S for p in PR}
    for g in ACTIVE:  # rho = W hi + lo has bits from the seeds, and its speaker enters the halves of their sums
        for which, (ell, bound, times_) in enumerate(zip(WIDTHS, (G, W), (W, 1))):
            for n in range(99):
                bm = {U: np.array([x & 1 for x in H(GR.seed[U], "bit", name, g, which, n, size=ell)]) for U in SETS if g not in U}
                s = sum(bm.values())
                if (rho := int(sum(int(x) % 2 << l for l, x in enumerate(s)))) < bound:
                    break
            hm = {U: np.array(pieces([0] * ell, 43, GR.seed[U], "half", name, g, which), dtype=object) for U in bm}
            sent = s // 2 + sum(hm.values())
            a["R"] += times_ * rho
            for j, p in rpt:
                beta = point(j, p, bm.get, g) - 2 * ((sent % p).astype(np.int64) - point(j, p, hm.get, g))
                rpt[j, p] = (rpt[j, p] + times_ * sum(int(x) * pow(2, l, p) for l, x in enumerate(beta))) % p
    a["rpt"], a["b"] = rpt, hidden(a["R"], a["E"])
    poly = [[b] + field(rng.bytes(32), n=F) for b in a["b"]]
    a["zero"], a["s0"] = {g: [rng.integers(0, p, n) for p, n in zip(PR, LANES)] for g in ACTIVE}, {g: field(rng.bytes(32))[0] for g in ACTIVE}
    made = {g: garble(g, name, DELTA[0, g], a["zero"][g]) for g in ACTIVE}
    a["table"], a["keys"], a["mark"] = {g: made[g][0] for g in ACTIVE}, {g: made[g][1] for g in ACTIVE}, {g: H("s0", name, a["s0"][g]) for g in ACTIVE}
    a["rows"] = {(d, g): sum(GR.L[j] * SECOND_KEY[j, g] * sum(x * j**e for e, x in enumerate(poly[d])) + (a["s0"][g] if j == g else 0)
                             + (field("cover", name, j, d, g, made[j][1][d])[0] if j in ACTIVE else 0) + GR.pad(j, ("row", name, d, g)) for j in GR.S) % P for d in range(G) for g in ACTIVE}
    a["s1"] = {g: (a["s0"][g] + SECOND_KEY[0, g]) % P for g in ACTIVE}
    return a


def challenge(a, kappa, mu):
    plus = stream(9, 1280, "shift", kappa, a["name"]) - 4
    offset, w1, ct, c = _steer.steer(key, mu, (a["w"] + mat_vec(ahat, plus, ZETAS)) % Q)
    return dict(plus=plus + offset, w1=w1, ct=ct, c=c)


def body(j, a, c, dg, lock):
    """The message of signer j for one listed attempt: weighted points of v and of all labels, and its packed points of the response."""
    out, fc = [], form(c)
    for n, p in enumerate(PR):
        half = (49 * gpt[j, p][0] * pow(2, -1, p) + (fc[1:] // 2) @ gpt[j, p][1:]) % p
        v = (a["rpt"][j, p] - c @ a["upt"][j, p] - half) % p
        x = np.concatenate([[v]] + [DELTA[j, g][n] * v % p for g in ACTIVE]) * lagrange(j, 0, p)
        if j in ACTIVE:
            at = 1 + ACTIVE.index(j) * LANES[n]
            x[at:at + LANES[n]] += a["zero"][j][n]
        out.append((x + pads(j, GR.S, p, len(x), "body", dg, a["name"], n)) % p)
    for p in (P1, P2):
        x = sum(weight([s for s in SLOTS if s != at], at, j, p) * np.append(times(c, spt[j, p, at]) - a["m"][j, p, at], 0)[e::3] % p for e, at in enumerate(SLOTS))
        out.append((x + sum(stream(p, len(x), s, dg, p) for s in ([a["s1"][j]] if j in ACTIVE else [seed_of(j, g, a, dg) for g in ACTIVE]))) % p)
    box = b"".join(seed_of(l, j, a, dg) for l in GR.S if l not in ACTIVE) if j in ACTIVE else b""  # a speaker sends these seeds under its accept seed
    out.append((np.frombuffer(box, dtype=np.uint8) + stream(256, len(box), "box", dg, a["name"], a["s1"].get(j))) % 256)
    return unlock(j, out, a, dg, lock, 1)


def seed_of(j, g, a, dg): return H(GR.pair[min(j, g), max(j, g)], "z", a["name"], b"" if AHEAD else dg, size=32)
def unlock(j, x, a, dg, lock, sign=-1): return [(y + sign * (stream(p, len(y), "lock", dg, j, a["name"], n, lock) if lock else 0)) % p for n, (y, p) in enumerate(zip(x, PR + (P1, P2, 256)))]
def crt(res, ps): return sum(np.asarray(r, dtype=object) * (int(np.prod(ps)) // p) * pow(int(np.prod(ps)) // p, -1, p) for r, p in zip(res, ps)) % int(np.prod(ps))


def read(a, bodies, shift=0):
    """The coordinator's walk: (v, seeds, verdict), with verdict 0 if each seed fits its reject mark, and 1 otherwise."""
    tot = [sum(bodies[j][n] for j in GR.S) % p for n, p in enumerate(PR)]
    v = (int(crt([x[0] for x in tot], PR)) + shift) % M
    ends = {g: walk(g, a["name"], a["table"][g], v, [x[1 + e * n:1 + (e + 1) * n] for x, n in zip(tot, LANES)]) for e, g in enumerate(ACTIVE)}
    d = v // W
    seeds = {g: (a["rows"][d, g] - sum(field("cover", a["name"], j, d, g, ends[j][1])[0] for j in ACTIVE)) % P for g in ACTIVE}
    return v, seeds, int(not all(H("s0", a["name"], seeds[g]) == a["mark"][g] for g in ACTIVE))


def uncover(a, bodies, seeds, dg):
    """The packed points of all signers, for both primes, and the seeds in the boxes."""
    box = {g: bytes(((bodies[g][-1] - stream(256, 64, "box", dg, a["name"], seeds[g])) % 256).astype(np.uint8)) for g in ACTIVE}
    keys = {j: [seeds[j]] if j in ACTIVE else [box[g][32 * (j - 4):32 * (j - 3)] for g in ACTIVE] for j in GR.S}
    return {(j, p): (bodies[j][len(PR) + n] - sum(stream(p, 427, x, dg, p) for x in keys[j])) % p for j in GR.S for n, p in enumerate((P1, P2))}, keys


def response(a, bodies, seeds, ch, dg):
    pts = uncover(a, bodies, seeds, dg)[0]
    res = [np.stack([sum(lagrange(j, at, p) * pts[j, p] for j in GR.S) % p for at in SLOTS], axis=1).ravel()[:1280] for p in (P1, P2)]
    return ((crt(res, (P1, P2)).astype(np.int64) + a["Y"] + times(ch["c"], shat) + PP // 2) % PP) - PP // 2


def second_round(listed, kappa, mu, dg1):
    chs = [challenge(a, kappa, mu) for a in listed]
    dg, locks, out = H(dg1, kappa, [x["ct"] for x in chs]), {g: b"" for g in ACTIVE}, []
    for a, ch in zip(listed, chs):
        out.append({j: body(j, a, ch["c"], dg, locks.get(j)) for j in GR.S})
        locks = {g: H(dg, locks[g], a["s0"][g], size=32) for g in ACTIVE}
    return chs, dg, out


def first_round(n, listed, mus):
    """The coin: coefficients open as sums under pads on the request, and each signer tests its own point."""
    dg1 = {j: H("list", n, [a["name"] for a in listed], mus[j]) for j in GR.S}
    pts = {j: int(GR.value(j, lambda s: field(s, "coin", dg1[j]))[0]) for j in GR.S}
    inv = {j: np.polynomial.polynomial.polyfromroots([u for u in GR.S if u != j]).round().astype(np.int64).tolist() for j in GR.S}
    den = {j: pow(int(np.prod([j - u for u in GR.S if u != j])), -1, P) for j in GR.S}
    poly = [sum(pts[j] * inv[j][e] * den[j] + GR.pad(j, (dg1[j], e)) for j in GR.S) % P for e in range(F + 1)]
    return poly[0], dg1[1], all(sum(x * j**e for e, x in enumerate(poly)) % P == pts[j] for j in GR.S)


print(f"row: B {B:.4f}, level {LEVEL:.2f}, M = 2^{log2(M):.1f} has {G} digits of {W / S:.3f} nat, {LOW} of them below zero, an attempt passes with {RATE:.3f}")
count, free, made = dict(lists=0, listed=0, opened=0, passed=0, signed=0, verified=0, forged=0, relisted=0), [], 0
values, kept = [], None
while count["signed"] < SIGN:
    while len(free) < K:
        made += 1
        free.append(prepare(("attempt", made)))
    listed, free, msg = free[:K], free[K:], rng.bytes(16)  # the speakers mark the list
    mu = _mldsa.message_hash(pk, b"", msg)
    count["lists"], count["listed"], count["relisted"] = count["lists"] + 1, count["listed"] + K, count["relisted"] + sum("old" in a for a in listed)
    kappa, dg1, fits = first_round(count["lists"], listed, {j: mu for j in GR.S})
    chs, dg, sent = second_round(listed, kappa, mu, dg1)
    locks = {g: b"" for g in ACTIVE}
    for n, (a, ch) in enumerate(zip(listed, chs)):
        bodies = {j: unlock(j, sent[n][j], a, dg, locks.get(j)) for j in GR.S}
        v, seeds, b = read(a, bodies)
        true = (a["R"] - ch["c"] @ a["u"] - sum(form(ch["c"]) @ part[i]["g"] for i in ACTIVE) // 2) % M
        assert fits and v == true and b == a["b"][v // W] and seeds == (a["s1"] if b else a["s0"])
        count["opened"] += 1
        values.append(v)
        if b:
            z = response(a, bodies, seeds, ch, dg)
            assert ((z - a["y"][:1280] - times(ch["c"], secret[:1280])) % PP == 0).all()
            sig = _steer.combine(PS, ahat, t1, ch["w1"], ch["ct"], ch["c"], (z + ch["plus"]) % Q)
            count["passed"] += 1
            if sig:
                count["signed"] += 1
                count["verified"] += _mldsa.stock_verify(PS, pk, b"", msg, sig)
                count["forged"] += _mldsa.stock_verify(PS, pk, b"", msg + b"x", sig)
            if n + 1 < K and kept is None:
                kept = (listed, chs, dg, sent, locks, n, mu, z)
            free = [dict(x, old=1) for x in listed[n + 1:]] + free  # shown their own accept seeds, the speakers lift the later marks
            break
        locks = {g: H(dg, locks[g], seeds[g], size=32) for g in ACTIVE}
rate, error = count["passed"] / count["opened"], (RATE / count["opened"])**0.5
print("1.", count, f"; {2 * count['lists'] / SIGN:.2f} rounds; pass {rate:.3f} +- {error:.3f}")
print(f"   top digits of the opened values are uniform: p = {chisquare(np.bincount(np.array(values) // W, minlength=G))[1]:.2f}; seven times the largest honest residual of u is {max(TOL):.5f} nat, the margin is {slack(B):.5f}")
assert count["verified"] == SIGN and count["forged"] == 0 and abs(rate - RATE) < 3.5 * error and max(TOL) < slack(B)


print("2. The test, in the clear")
c, lean = chs[0]["c"], {"on": [], "off": [], "on, one digit below zero": []}
shift = sum(ifft(part[i]["x"] * fft(c)).ravel() for i in ACTIVE)
weigh, mean_ = shift / np.repeat(VAR[:, 0], 256), sum(form(c) @ part[i]["g"] for i in ACTIVE) // 2
for n in range(9000):
    u = {i: latent(part[i]) for i in ACTIVE}
    along = weigh @ (sum(nonce(part[i], u[i], rng.integers(0, P1, 1280)) for i in ACTIVE) + shift) / (3 * weigh @ shift)**0.5
    R = int(rng.integers(M))
    lean["off"].append(along)
    d = (R - c @ sum(u.values()) - mean_) % M // W
    if hidden(R, coin())[d]:
        lean["on"].append(along)
    if hidden(R, coin(), 1)[d]:
        lean["on, one digit below zero"].append(along)
for on, x in lean.items():
    print(f"   test {on}, {len(x)} kept: the sum leans {np.mean(x):.3f} +- {len(x)**-0.5:.3f} deviations along its shift")
bound = 3.2 * len(lean["on"])**-0.5  # both controls must lie above this bound
assert abs(np.mean(lean["on"])) < bound < np.mean(lean["off"]) and np.mean(lean["on, one digit below zero"]) > max(bound, 0.2)


def ripple(width):
    """The largest relative distance of the chance of a pass from C exp(theta), under hidden noise of 'width' steps."""
    from mpmath import mp, mpf, ncdf
    mp.prec, d = 200, mpf(STEP)
    f_ = lambda x: sum(mp.exp(-d * n) * (ncdf((x + n - 300) / width) - ncdf((x + n - 301) / width)) for n in range(200, 400)) / mp.exp(d * x)
    y = [f_(mpf(k) / 8) for k in range(8)]
    return float((max(y) - min(y)) / min(y) / 2)


balls = [x["c"] for x in (challenge(listed[0], n, mu) for n in range(200))]
spread, left = np.array([form(x) @ part[1]["g"] / S for x in balls]), min(form(x) @ part[1]["g"] / S - (part[1]["gamma"] * abs(fft(x))**2).mean() for x in balls)**0.5 / STEP
print(f"   the hidden part of one honest score is at least {left:.2f} steps wide; the grid of the coin shows at 2^{log2(ripple(1.2)):.0f} under 1.2 steps, and at 2^{log2(ripple(0.3)):.0f} under 0.3")
print(f"   with no mean term the chance of a pass moves with the challenge by a share 2^{log2(spread.std() / 2):.1f}, which reads the key; the proof allows 2^-50")
assert left >= 1.2 and ripple(1.2) < 2.0**-48 < 2.0**-14 < ripple(0.3) and spread.std() / 2 > 2.0**-15
other_, n = keygen()[1][1], 200000
cs = np.zeros((n, 256))
np.put_along_axis(cs, rng.random((n, 256)).argsort(axis=1)[:, :49], rng.choice((-1.0, 1.0), (n, 49)), axis=1)
power = abs(fft(cs))**2
one, two = power @ np.real(part[1]["hat"]) / 256, power @ np.real(other_["hat"]) / 256
theta = (fft(cs).conj() * np.sqrt(part[1]["hat"]) * fft(rng.standard_normal((n, 256)))).real.mean(axis=1)
gain = theta**2 / two - theta**2 / one + np.log(two / one)
print(f"   with R known, {n} opened values tell this key from another by {gain.mean() / gain.std() * n**0.5:.0f} standard errors")
assert gain.mean() / gain.std() * n**0.5 > 4

print("3. A coordinator with speakers 2 and 3")
listed, chs, dg, sent, locks, n, mu, z = kept
a, nxt = listed[n], listed[n + 1]
solve = lambda d, c_: np.rint(ifft(fft(d.reshape(5, 256)) / fft(c_))).astype(np.int64).ravel()
bodies = {j: unlock(j, sent[n][j], a, dg, locks.get(j)) for j in GR.S}
print("   a false value opens no seed:", all(read(a, bodies, s)[1][1] not in (a["s0"][1], a["s1"][1]) for s in (1, 77, W, 5 * W)))
assert all(read(a, bodies, s)[1][1] not in (a["s0"][1], a["s1"][1]) for s in (1, 77, W, 5 * W))
bare = [int((a["rows"][d, 2] - sum(field("cover", a["name"], j, d, 2, a["keys"][j][d])[0] for j in ACTIVE)) % P != a["s0"][2]) for d in range(G)]
tried = [(a["rows"][d, 2] - sum(field("cover", a["name"], j, d, 2, a["keys"][j][d])[0] for j in (2, 3))) % P in (a["s0"][2], a["s1"][2]) for d in range(G)]
print(f"   its own covers open {sum(tried)} rows; with no honest cover it reads all {G} bits: {bare == a['b']}")
assert not any(tried) and bare == a["b"]


def dead(seed):  # the next listing, with this value tried for the reject seed of the honest speaker
    lock = {g: H(dg, locks[g], seed if g == 1 else a["s0"][g], size=32) for g in ACTIVE}
    return {j: unlock(j, sent[n + 1][j], nxt, dg, lock.get(j)) for j in GR.S}


kappa, dg1, fits = first_round("again", [nxt], {j: mu for j in GR.S})
ch2, dg2, sent2 = second_round([nxt], kappa, mu, dg1)
score = lambda c_: -(c_ @ nxt["u"]) - sum(form(c_) @ part[i]["g"] for i in ACTIVE) // 2
gap = lambda seed: (read(nxt, dead(seed))[0] - read(nxt, sent2[0])[0] - score(chs[n + 1]["c"]) + score(ch2[0]["c"])) % M == 0
print(f"   a dead body and its relisting give the difference of two scores: with the accept seed {gap(a['s1'][1])}, with both seeds {gap(a['s0'][1])}")
assert not gap(a["s1"][1]) and gap(a["s0"][1])
second = (a["s1"][1] - a["s0"][1]) % P
_, got, b = read(nxt, sent2[0])
forced = {g: nxt["s1"][g] if g > 1 else (got[1] + (1 - b) * second) % P for g in ACTIVE}
found = solve(response(nxt, dead(a["s0"][1]), forced, chs[n + 1], dg) - response(nxt, sent2[0], forced, ch2[0], dg2), chs[n + 1]["c"] - ch2[0]["c"])
print("   both seeds give two responses on one nonce, and the first part of the key:", (found == secret[:1280]).all())
assert (found == secret[:1280]).all()
for AHEAD in (False, True):
    old, new = (second_round([nxt], k_, mu, dg1) for k_ in (1, 2))
    pts, keys = uncover(nxt, new[2][0], nxt["s1"], new[1])
    seen = (old[2][0][4][len(PR)] - sum(stream(P1, 427, x, old[1], P1) for x in keys[4]) - pts[4, P1]) % P1
    want = sum(weight([s for s in SLOTS if s != at], at, 4, P1) * np.append(times(old[0][0]["c"] - new[0][0]["c"], spt[4, P1, at]), 0)[e::3] % P1 for e, at in enumerate(SLOTS)) % P1
    print(f"   seeds of the response {'made ahead' if AHEAD else 'new in each listing'}: a pass opens the old point of an idle signer, 427 equations on its share of the key: {(seen == want).all()}")
    assert (seen == want).all() == AHEAD
known = (z - a["y"][:1280] % P1 + P1 // 2) % P1 - P1 // 2
print("   a known residue of the nonce gives the first part of the key from one signature:", (solve(known, chs[n]["c"]) == secret[:1280]).all())
assert (solve(known, chs[n]["c"]) == secret[:1280]).all()
print("   the coin fits on one message:", fits, "; with one signer on another message:", first_round("split", [nxt], {j: mu if j < 5 else b"x" for j in GR.S})[2])
assert fits and not first_round("split", [nxt], {j: mu if j < 5 else b"x" for j in GR.S})[2]
