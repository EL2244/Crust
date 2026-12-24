"""The stored value on packed helpers (proofs/stored-value.md): a one-process toy at full size.

Run: python3 stored_value_packed_toy.py

13 helpers, 4 corrupt, 3 slots. The batch is ideal: its outputs are drawn in the clear and shared on polynomials of degree 6.
Key generation is ideal and gives additive shares. Bare points of V, the hand-off by streams, tags as products of points, masks
that sum to zero, staged openings and one lock for each signer are real. Labels, MACs and nonces are not played. Each signature
goes to the ML-DSA-65 verifier of the package cryptography.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _stored_value import *

rng = np.random.default_rng(7)
M, H, KAP = 13, 4, 3
D0, PTS, SLOTS = H + KAP - 1, list(range(1, M + 1)), [-s for s in range(KAP)]


def weights(xs, at):
    out = []
    for x in xs:
        w = 1
        for y in xs:
            if y != x: w = w * (at - y) * pow(x - y, -1, Q) % Q
        out.append(w)
    return out
def share(vals, free):
    """Points of a polynomial with these values at the slots and 'free' further random values."""
    xs = SLOTS + [-KAP - i for i in range(free)]; ys = list(vals) + [rng.integers(0, Q, vals[0].shape) for _ in range(free)]
    return [sum(w * (y % Q) % Q for w, y in zip(weights(xs, a), ys)) % Q for a in PTS]
at_slot = lambda pts, xs, s: sum(w * p % Q for w, p in zip(weights(xs, SLOTS[s]), pts)) % Q
five = lambda E: np.append((np.append(E.ravel(), [0] * 4).reshape(308, 5) @ 16 ** np.arange(5)), []).astype(np.int64).reshape(28, 11)
digits = lambda e: ((e.reshape(308, 1) >> 4 * np.arange(5)) & 15).ravel()[:1536].reshape(6, 256)


def test(key, w1, c, o, ps, pl):
    v = (pl + w1) // 16 - G2; e = centre(mul(c, key.t0 % Q))
    return (bool((pl >= o + 16 * BETA).all() and (pl < o + Q - 16 * BETA).all() and v.min() >= -261683 and v.max() <= 261682),
            bool(((v + 9 + e > G2) | (v - 8 + e <= -G2)).sum() <= OMEGA), bool(ps.min() >= 8 * BETA and ps.max() < Q - 8 * BETA))


class World:
    def __init__(w, T):
        w.T, w.key = T, Key(rng); k = w.key; w.P = (k.mul(np.ones((5, 256), dtype=np.int64)) + 8 * G) % Q
        add = lambda v: (lambda r: r + [(v - sum(r)) % Q])([rng.integers(0, Q, v.shape) for _ in range(T - 1)])
        w.s = add(k.s1); w.K = [rng.integers(0, Q, (284, 11)) for _ in range(T)]; w.Kpt = [share([K] * KAP, H) for K in w.K]
        w.sig = [add(slotwise(K[:256], packed(8 * k.s1, 16 * k.mul(k.s1)))) for K in w.K]
    def group(w, lab, xi=None, digit=True, spoil=False):
        k, at = w.key, []
        for s in range(KAP):
            x_ = rng.integers(0, Q, (5, 256)) if xi is None or s else xi
            m = rng.integers(-4, 5, (5, 256)) + 9 * rng.integers(-32, 32, (5, 256)); m2 = rng.integers(-9, 9, (6, 256)); u = rng.integers(0, 16, (6, 256))
            y = x_ // 8 - G - m; x = (16 * (k.mul(y) + m2 + G2) + u) % Q; R = rng.integers(0, Q, (6, 256)); Dv = (x - R) % Q
            th = (Q - Dv + 512) // 1024; wrap = (R // 1024 >= th).astype(np.int64)
            at.append(dict(xi=x_, m=m, y=y, x=x, D=Dv, o=Dv + 1024 * th - Q, E=five((R % 16 - u - wrap) % 16), l=x_ % 8))
            assert ((x - 2 * k.mul(x_) - w.P - (16 * m2 + u - 2 * k.mul(8 * m + x_ % 8))) % Q == 0).all()      # Lemma 1
        pt = {n: share([a[n] for a in at], H) for n in ("xi", "x", "E", "m")}
        pt["V"] = [(pt["x"][a] - 2 * k.mul(pt["xi"][a]) - w.P) % Q for a in range(M)]
        if spoil: pt["V"][0] = (pt["V"][0] + 5) % Q
        pt["tau"] = [np.array([inner(w.Kpt[i][a], np.concatenate([packed(pt["xi"][a], pt["x"][a]), pt["E"][a]])) for i in range(w.T)]) for a in range(M)]
        st = lambda a, j, n: mod_q(pt[n][0].shape, "pair", a, j, lab, n)
        for s, a_ in enumerate(at):
            a_["V"] = at_slot(pt["V"][:D0 + 1], PTS[:D0 + 1], s) if digit else (at_slot(pt["V"][:D0 + 1], PTS[:D0 + 1], s) + 2 * k.mul(a_["l"])) % Q
            a_["sh"] = {n: [at_slot([st(a, j, n) for a in range(M)], PTS, s) for j in range(w.T)] for n in ("xi", "E", "m", "tau")}
            a_["co"] = {n: at_slot([(pt[n][a] - sum(st(a, j, n) for j in range(w.T))) % Q for a in range(M)], PTS, s) for n in ("xi", "E", "m", "tau")}
        return at
    def mask(w, d, shape):
        r = [mod_q(shape, "mask", d, j) for j in range(w.T)]; return [(r[j] - r[j - 1]) % Q for j in range(w.T)]
    def start(w, a, name, msg):
        k = w.key; d1 = hashed(name, msg); E = (sum(e + p for e, p in zip(a["sh"]["E"], w.mask(d1, (28, 11)))) + a["co"]["E"]) % Q
        w1 = (-a["D"] - digits(E)) % 16; ct = challenge(message_rep(k.pk, msg), w1); c = sample_in_ball(ct); d2 = hashed(d1, E)
        ps = [(x + 8 * mul(c, s) + p) % Q for x, s, p in zip(a["sh"]["xi"], w.s, w.mask(d2, (5, 256)))]
        return dict(E=E, w1=w1, ct=ct, c=c, d2=d2, ps=ps, low=[2 * k.mul(p) % Q for p in ps], pub=(2 * k.mul(a["co"]["xi"]) + w.P + a["V"] - 16 * mul(c, k.t)) % Q)
    def finish(w, a, v):
        ps = solve(w.key.inv, sum(l[:5] for l in v["low"]) * pow(2, -1, Q) % Q); return (ps + a["co"]["xi"]) % Q, (2 * w.key.mul(ps) + v["pub"]) % Q
    def unlock(w, a, v, ps, pl, off=False):
        """The sums of round 3, against the seeds that the signers drew."""
        k = w.key; d3 = hashed(v["d2"], ps, pl); g = [mod_q(11, "seed", j, d3) for j in range(w.T)]; ch = ntt(v["c"])
        told = np.concatenate([packed(ps, (pl + 16 * mul(v["c"], k.t)) % Q), v["E"]]); true = told if not off else np.concatenate([packed(ps, (2 * k.mul(ps) + w.P + a["V"]) % Q), v["E"]])
        sums = [(sum(a["sh"]["tau"][j][i] + ch @ w.sig[i][j] for j in range(w.T)) + a["co"]["tau"][i] + g[i] - inner(w.K[i], true)) % Q for i in range(w.T)]
        return all((s == x).all() for s, x in zip(sums, g))


def sign_many(T, nsig, stages, k_):
    w = World(T); k = w.key; ver = MLDSA65PublicKey.from_public_bytes(k.pk); q_, att, bits, rounds, stock, n = [], 0, 0, 0, 0, 0
    for i in range(nsig):
        msg = b"m%d" % i
        while True:
            if not q_: n += 1; q_ = list(enumerate(w.group(n)))
            s, a = q_.pop(); att += 1; v = w.start(a, (n, s), msg)
            lo, hi = np.maximum(a["o"] + 16 * BETA, 16 * (G2 - 261683) - v["w1"]), np.minimum(a["o"] + Q - 16 * BETA, 16 * (G2 + 261683) - v["w1"])
            go, have, r = staged(lambda b: [l >> (23 - b) for l in v["low"]], T, v["pub"], lo, hi, stages, k_)
            bits += 308 * 23 + have.sum(); rounds += 1 + r
            if not go: continue
            bits += (23 - have[:5]).sum(); rounds += 1; ps, pl = w.finish(a, v)
            if not all(test(k, v["w1"], v["c"], a["o"], ps, pl)): continue
            assert w.unlock(a, v, ps, pl); bits += (640 + 11 * T) * 23; rounds += 1
            z = ps // 8 - G - centre(sum(a["sh"]["m"]) + a["co"]["m"]); h = high_bits((k.mul(z) - mul(v["c"], k.t1 << D)) % Q) != v["w1"]
            ver.verify(sig_encode(v["ct"], z, h), msg); stock += k.stock(a["y"], v["w1"], v["c"], z, h); break
    print(f"T = {T}, stages {stages}: {nsig} verified, {stock} stock passes on the same nonce; attempts {att / nsig:.2f}, sent {bits / 8e3 / nsig:.1f} kB, rounds {rounds / nsig:.1f}", flush=True)


if __name__ == "__main__":
    sign_many(3, 60, (4, 16), 2.0); sign_many(17, 30, (6, 18), 2.5)
    w = World(3); k = w.key; n = 0; lie = [0, 0, 0]; bad = [0, 0]; wr = [0, 0, 0, 0]
    while lie[0] < 20 or bad[0] < 10 or wr[1] < 8:
        n += 1
        for s, a in enumerate(w.group(n)):
            v = w.start(a, (n, s), b"x"); ps, pl = w.finish(a, v); t = test(k, v["w1"], v["c"], a["o"], ps, pl)
            if t[2] and not t[0] and lie[0] < 20:
                fake = np.clip(pl, 40000, Q - 40000); told = all(test(k, v["w1"], v["c"], a["o"], ps, fake))      # a signer sends round 3 only if Test passes on the told view
                lie[0] += 1; lie[1] += told and w.unlock(a, v, ps, fake); lie[2] += told and w.unlock(a, v, ps, fake, True)
            edge = np.argwhere((ps < 8 * BETA) | (ps >= Q - 8 * BETA))
            if len(edge) == 1 and wr[1] < 8:      # the true low part, formed in the clear, beside V, with the digit inside and outside
                i = tuple(edge[0]); true = (a["xi"] + 8 * centre(mul(v["c"], k.s1)) - ps)[i] // Q; low = (a["x"] - 16 * mul(v["c"], k.s2)) % Q
                rest = lambda V: (low - 2 * k.mul(ps) + 16 * mul(v["c"], k.t) - w.P - V) % Q
                l = solve(k.inv, -rest((a["V"] + 2 * k.mul(a["l"])) % Q)[:5] * pow(2, -1, Q) % Q)
                wr[0] += 1; wr[1] += true != 0; wr[2] += bool(rest(a["V"]).any()); wr[3] += (l[i] - ps[i] - true) % 8 == 0
        if bad[0] < 10:
            for s, a in enumerate(w.group(-n, spoil=True)):
                v = w.start(a, (-n, s), b"x"); ps, pl = w.finish(a, v)
                if all(test(k, v["w1"], v["c"], a["o"], ps, pl)): bad[0] += 1; bad[1] += w.unlock(a, v, ps, pl)
    print("a false low part after a true failure: %d lies, seeds opened %d times; with a lock that does not read it %d" % tuple(lie))
    print("one false bare point of V, on views that then pass: %d cases, seeds opened %d times" % tuple(bad))
    print("one refused coefficient of the response, %d cases, %d wrapped: the four values leave a remainder %d times; with no digit in V the wrap is told %d times" % tuple(wr))
    won = [0, 0]
    for r in range(20):      # a nonce that enters a second group, after V and the low part of the first have opened; then the same move on a new nonce
        a = w.group(1000 + r)[0]; b = w.group(2000 + r, xi=a["xi"] if r < 10 else None)[0]; va, vb = w.start(a, r, b"x"), w.start(b, -r - 1, b"x")
        d = ntt(w.finish(a, va)[0] - w.finish(b, vb)[0]) * inverse(ntt(8 * (va["c"] - vb["c"]))) % Q; won[r // 10] += bool((centre(intt(d)) == k.s1).all())
    print("a nonce that serves again although no share of the response itself was sent: the key in %d of 10 runs; with a new nonce %d of 10" % tuple(won))
