"""The engine on seeds at full size: key generation, batches of the secret rounding and the capped window, for OpenSSL's ML-DSA-65 verifier.

Run: python3 seed_engine_sign.py   (about five minutes)
No part of the engine is ideal: seeds, pads, Join, the link with its tree, folds, Verdict and both tags run on points in GF(32), GF(2^320), F_q and
F_(q^11). Pair keys are given, and seeds come from the set-up. Shares of s1 lie modulo q. Stages, the peak test and the ledger do not run.
"""
import sys

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import BETA, G1, OMEGA, centre, challenge, high_bits, message_rep, pk_encode, power2round, sample_in_ball, sig_encode
from _seed_programs import *

done = []


def say(name, good, text):
    done.append(bool(good))
    print("ok  " if good else "FAIL", name + ":", text, flush=True)


class Group:
    def __init__(g, N, f, seed, S=None):
        g.keys, g.N, g.f, g.rng = Keys(N, f, seed), N, f, np.random.default_rng(seed)
        g.all, g.S = g.keys.all, S or g.keys.all[:f + 1]
        normal = lambda width, shape: np.rint(g.rng.normal(0, width, shape)).astype(np.int64)
        g.normal = normal
        g.key, party = run(g.keys, g.keys.request(g.all), keygen(g.S), entry={j: normal(64 / (N - f)**.5, 1280) for j in g.all})
        g.rounds = party[1].r
        one = g.key[1]
        g.A, g.t1 = expand_a(one.rho), power2round(one.t.reshape(6, 256))[0]
        g.pk = pk_encode(one.rho, g.t1)
        g.s2 = centre(value(P, {j: g.key[j].s2 for j in g.S}, g.S))

    def mv(g, x): return intt(mat(g.A, ntt(x % Q)))

    def batch(g, K_, b=16, **more):
        y = {j: g.normal(120000 / g.N**.5, (K_, 5, 256)) for j in g.all}
        W = {j: ((g.mv(y[j]) + g.normal(600, (K_, 6, 256))) % Q).ravel() for j in g.all}
        out, party = run(g.keys, g.keys.request(g.all), rounding(1536, K_, g.S, b, tags={"K": {j: g.key[j].K for j in g.all}}), entry=W, **more)
        return Box(out=out, party=party, y=y, cut=(g.f + 1, g.f * -(-Q >> b) + g.f + 1))

    def sign(g, a, k, msg, lie=False, tags=True, flip=None):
        S, out, party = g.S, a.out, a.party
        w, ok = top(party, out, S, k, dict.fromkeys(S, msg), flip)
        if tags and not all(ok.values()):
            return "tag on w1"
        w1 = word(w.reshape(4, 6, 256))
        ct = challenge(message_rep(g.pk, msg), w1)
        c, lo, hi = sample_in_ball(ct), a.cut[1] + 16 * BETA, Q - a.cut[0] - 16 * BETA
        psi, ok, _ = low_part(party, out, g.key, S, k, dict.fromkeys(S, (msg, w)), c, (lambda x: np.clip(x, lo, hi - 1)) if lie else None)
        if tags and not all(ok.values()):
            return "tag on the low part"
        if psi.min() < lo or psi.max() >= hi:
            return "window"
        times = lambda x: intt(ntt(c) * ntt(x) % Q)
        hand = lambda j, i: values(P, 1280, None, g.keys.pairs[i, j], "hand", out[i].digest, k, j, i).reshape(5, 256)
        helpers = [j for j in g.all if j not in S]
        z = sum(a.y[j][k] - sum(hand(j, i) for i in S) for j in helpers)
        for i in S:
            z = z + a.y[i][k] + sum(hand(j, i) for j in helpers) + times(weight(2, 0, i, S) * g.key[i].s1.reshape(5, 256) % Q) + party[i].pads(P, 1280, Q, S, "z", out[i].digest, k, msg, psi).reshape(5, 256)
        z = centre(z)
        h = high_bits(g.mv(z) - times(g.t1 << 13)) != w1
        if abs(z).max() >= G1 - BETA:
            return "released, too long"
        if h.sum() > OMEGA:
            return "released, too many hints"
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig_encode(ct, z, h), msg)
        except InvalidSignature:
            return "released, not valid"
        return "signed"


def tally(x): return ", ".join(f"{x.count(v)} {v}" for v in sorted(set(x)))


for N, f, K_, batches in ((3, 1, 8, 3), (5, 2, 8, 3)):
    g = Group(N, f, N)
    counts = np.bincount(g.s2 + 4, minlength=9)
    say(f"key generation, {f + 1} of {N}", len(counts) == 9 and counts.min() > 120 and len({k.digest for k in g.key.values()}) == 1, f"one batch of {g.rounds} rounds, counts of s2 on -4 .. 4: {counts.tolist()}")
    res = []
    for t in range(batches):
        a = g.batch(K_)
        assert all(not isinstance(o, str) for o in a.out.values())
        res += [g.sign(a, k, b"m%d-%d" % (t, k)) for k in range(K_)]
    p = a.party[1]
    say(f"{f + 1} of {N} signs", res.count("signed") >= 3 and set(res) <= {"signed", "window", "released, too long", "released, too many hints"}, f"{tally(res)}; a batch of {K_} attempts has {p.r} rounds, {sum(len(r[3]) for r in p.rows)} rows, trees of depth {[D.d for D in p.dealers.values()]}, {len(p.log['K'].coins)} levels")

a = g.batch(8)
res = [g.sign(a, k, b"lie", lie=True) for k in range(8)]
twin = [g.sign(a, k, b"lie", lie=True, tags=False) for k in range(8)]
say("a low part that is moved into the window", any(r == "tag on the low part" and t == "signed" for r, t in zip(res, twin)) and all((r == "tag on the low part") == (g.sign(a, k, b"lie") == "window") for k, r in enumerate(res)), f"with tags {tally(res)}; without (control) {tally(twin)}")
flip = lambda bit: lambda w, tags: (w ^ (np.arange(len(w)) == 1536 * bit + 5), tags)
res, twin = ([g.sign(a, k, b"x", flip=flip(bit), tags=t) for k in range(8) for bit in range(4)] for t in (True, False))
say("a false w1, in each of four bits", set(res) == {"tag on w1"} and set(twin) - {"window"}, f"with tags {tally(res)}; without (control) {tally(twin)}")
true, split = top(a.party, a.out, g.S, 0, dict.fromkeys(g.S, b"a"))[0], {1: b"a", 2: b"b", 3: b"a"}
hid, bare = (top(a.party, a.out, g.S, 0, split, drop=d)[0] == true for d in ((), ("message in pads",)))
say("two messages on one attempt", hid.mean() < 0.55 and bare.all(), f"{hid.mean():.2f} of the bits of w1 match, and {bare.mean():.2f} if pads do not read the message (control)")
c, other = sample_in_ball(challenge(message_rep(g.pk, b"a"), word(true.reshape(4, 6, 256)))), true ^ (np.arange(len(true)) == 3000)
low = lambda view, **x: low_part(a.party, a.out, g.key, g.S, 0, {j: (b"a", w) for j, w in zip(g.S, view)}, c, **x)
hid, bare = (low((true, other, true), drop=d)[0] == low((true,) * 3)[0] for d in ((), ("w1 in pads",)))
say("two values of w1 in Low, past the tag and on one challenge", hid.mean() < 0.01 and bare.all(), f"{hid.mean():.2f} of the low part matches, and {bare.mean():.2f} if pads do not read w1 (control)")
res = [list(low((true,) * 3, lie=lambda x: x + Q, drop=d)[1].values()) for d in ((), ("form",))]
say("a low part that is not reduced modulo q", res == [[False] * 3, [True] * 3], "all signers refuse it, and it passes their tags if they do not test its form (control)")
# A copy of the one honest signer answers Low under two challenges. The two others are corrupt and strip their pads.
got = []
for msg in (b"one", b"two"):
    w = top(a.party, a.out, g.S, 1, dict.fromkeys(g.S, msg))[0]
    c = sample_in_ball(challenge(message_rep(g.pk, msg), word(w.reshape(4, 6, 256))))
    got.append((c, low_part(a.party, a.out, g.key, g.S, 1, dict.fromkeys(g.S, (msg, w)), c)[0]))
d = ntt(got[1][0] - got[0][0])
s2 = centre(intt(ntt((got[0][1] - got[1][1]).reshape(6, 256)) * powq(16 * d % Q, Q - 2) % Q)).ravel()
say("limit: a copied signer", (s2 == g.s2).all(), f"two openings of one attempt give {(s2 == g.s2).sum()} of 1536 coefficients of s2")


def false_carry(stage, sent, reply, party):
    if stage == 15:
        for e in reply.values():
            e["add", 13, 0][7] ^= 1
out = g.batch(8, move=false_carry).out
twin = g.batch(8, move=false_carry, drop=(("row", "kept", "B"),)).out
say("one false carry among all gates of a batch of eight attempts", set(out.values()) == {"Verdict"} and not any(isinstance(o, str) for o in twin.values()), "nobody passes, and all pass if kept places are left out of the check (control)")


@njit
def solve(M):
    """Gaussian elimination modulo q on rows with a last column of values."""
    n, at = M.shape[1] - 1, 0
    for c in range(n):
        p = at
        while p < len(M) and M[p, c] == 0:
            p += 1
        if p == len(M):
            return M[:0, n]
        row = M[p].copy()
        M[p] = M[at]
        inv, x, e = 1, row[c], Q - 2
        while e:
            inv, x, e = inv * x % Q if e & 1 else inv, x * x % Q, e >> 1
        M[at] = row * inv % Q
        for i in range(len(M)):
            if i != at and M[i, c]:
                M[i, c:] = (M[i, c:] - M[i, c] * M[at, c:]) % Q
        at += 1
    return M[:n, n]


def lone_root(tau):
    """The root of x^3 + x - tau, where it has one only."""
    def mul(a, b):
        w = [sum(a[i] * b[k - i] % Q for i in range(3) if 0 <= k - i < 3) % Q for k in range(5)]
        return [(w[0] + tau * w[3]) % Q, (w[1] - w[3] + tau * w[4]) % Q, (w[2] - w[4]) % Q]
    one, x = np.ones_like(tau), [0 * tau, 0 * tau + 1, 0 * tau]
    p = [one, 0 * tau, 0 * tau]
    for bit in bin(Q)[2:]:
        p = mul(p, p)
        p = mul(p, x) if bit == "1" else p
    c, b, a = p[0], (p[1] - 1) % Q, p[2]  # x^q - x = a x^2 + b x + c holds the root
    u, v = b * powq(a, Q - 2) % Q, c * powq(a, Q - 2) % Q
    root = (tau - u * v) % Q * powq((1 - v + u * u) % Q, Q - 2) % Q
    return root, (a != 0) & ((root * root % Q * root + root - tau) % Q == 0)


res = []
for kept in (False, True):  # the coordinator alone spoils four key generations, and then lets one pass
    keys, rows = Keys(3, 1, ("again", kept)), []
    draw = lambda: {j: g.normal(45, 1280) for j in keys.all}
    pieces = draw()
    for t in range(4):
        seen = {}

        def spoil(stage, sent, reply, party):
            for e in reply.values():
                if stage == 1:
                    e["s2", 2] = (e["s2", 2] + 1) % Q
                if stage == 2:
                    seen["tau"], e["s2", 3] = seen.get("tau", e["s2", 3]), np.ones_like(e["s2", 3])
                seen.update({k: e[k] for k in ("rho", "t") if stage not in ("join", "verdict") and k in e})
        out, _ = run(keys, keys.request(keys.all), keygen((1, 2)), move=spoil, entry=pieces if kept else draw())
        assert set(out.values()) == {"Verdict"}
        x, one = lone_root(seen["tau"])
        trit = (x - x * x - 1) % Q * pow(1898495, -1, Q) % Q
        a = intt(expand_a(np.packbits(seen["rho"]).tobytes()))
        for i in np.flatnonzero(one[:1536] & one[1536:]):
            k = i % 256 - np.arange(256)
            rows.append(np.append((a[i // 256][:, k % 256] * np.where(k < 0, -1, 1) % Q).ravel(), (seen["t"][i] - 3 * trit[i] - trit[1536 + i]) % Q))
    out, _ = run(keys, keys.request(keys.all), keygen((1, 2)), entry=pieces)
    s1, got = value(P, {j: out[j].s1 for j in (1, 2)}, (1, 2)), solve(np.array(rows))
    res.append((len(rows), int((got == s1).sum())))
say("pieces of s1 that outlive a failed key generation", res[0][1] < 3 and res[1][1] == 1280, f"with fresh pieces {res[0][0]} equations give {res[0][1]} of 1280 coefficients of the next key, with kept pieces (control) {res[1][0]} give {res[1][1]}")


def two_challenges(g, a, k, drop):
    """Four of five sign, beside the cheaters 2 and 3. The honest signers 1 and 4 take two messages. The senders 1, 2 and 3 open x - 16 c1 s2, and the tag toward a cheater v, to which
    all signers add, opens on x - 16 (4 c1 - c4) s2 / 3, up to terms that the points of the cheaters give. Gives 11 equations on s2 for each cheater, or None if a tag of Top fails."""
    S, send, H2, C, out, party, key, msg = g.S, (1, 2, 3), (1, 4), (2, 3), a.out, a.party, g.key, {1: b"a", 2: b"a", 3: b"a", 4: b"b"}
    named = lambda j: 0 if drop else msg[j]
    turn = lambda ring, n, *x: np.bitwise_xor.reduce([party[l].pads(ring, n, None, (l, 4), "top", out[l].digest, k, named(j), *x) for l in C for j in (l, 4)])      # the cheaters fit their pads to 4
    w, ok = top(party, out, S, k, msg, lambda w, tags: (w ^ turn(B, len(w)), {v: t ^ turn(K, 1, v) for v, t in tags.items()}), drop)
    if not (ok[1] and ok[4]):
        return None
    c = {j: sample_in_ball(challenge(message_rep(g.pk, msg[j]), word(w.reshape(4, 6, 256)))) for j in H2}
    label = lambda j, *x: ("low", out[j].digest, k, named(j), w) + x
    point = lambda l: (out[l].x[k] - 16 * intt(ntt(c[1]) * ntt(key[l].s2.reshape(6, 256)) % Q).ravel()) % Q
    psi = sum(weight(2, 0, l, send) * point(l) + party[l].pads(P, 1536, Q, send, *label(1)) for l in send) % Q
    rows, L, step = [], lambda j: weight(2, 0, j, S), ntt((c[1] - c[4]) % Q) * (16 * pow(3, -1, Q) % Q) % Q
    for v in C:
        tag = lambda j, l: (out[l].low[v].mu[k:k + 1] - 16 * F.total(F.sc(ntt(c[j]), key[l].sigma[v].v))) % Q
        sent = sum(F.sc(L(j), tag(j, j)) + party[j].pads(F, 1, None, S, *label(j, v)) for j in H2)
        known = sum(party[l].pads(F, 1, None, (l, j), *label(j, v)) - F.sc(L(j) * weight(2, j, l, (0, 2, 3)) % Q, tag(j, l)) for j in H2 for l in C)
        gap = (F.dot(key[v].own, slots(psi)) - out[v].low[v].e[k] - sent - known) % Q
        unit = np.stack([F.mul(key[v].own, np.tile(e, (256, 1))) for e in np.eye(11, dtype=np.int64)[:6]], 1)
        rows.append(np.c_[(unit * step[:, None, None] % Q).reshape(1536, 11).T, gap.reshape(11)])
    return np.concatenate(rows)


g, rows, kept = Group(5, 2, 21, (1, 2, 3, 4)), [], []
for t in range(9):
    a = g.batch(8)
    rows += [two_challenges(g, a, k, ("message in pads",)) for k in range(8)]
    kept += [two_challenges(g, a, k, ()) for k in range(8)]
got = solve(np.concatenate(rows[:70]))
right = int((centre(intt(got.reshape(256, 6).T.copy())).ravel() == g.s2).sum()) if len(got) else 0
say("two messages on each attempt, four signers of five with f = 2", right == 1536 and kept == [None] * 72,
    f"a tag of Top fails in {kept.count(None)} of 72 attempts; if the pads of Top and Low do not read the message (control), 70 attempts give {right} of 1536 coefficients of s2, with no reply to Low and no release")
print(f"{sum(done)} of {len(done)} checks hold")
sys.exit(0 if all(done) else 1)
