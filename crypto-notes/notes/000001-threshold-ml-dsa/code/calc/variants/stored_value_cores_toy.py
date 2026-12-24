"""Outside helpers on cores (proofs/stored-value-cores.md): a one-process toy at full size.

Run: python3 stored_value_cores_toy.py

13 helpers, 4 corrupt. The batch and key generation are ideal: adders are exact sums of indices over five summands, and outputs are
shared at degree 4, residues modulo q and bits over GF(32). No MAC, salt or timeout is played, Take tests only that the batch is live,
and key shares are additive. The hand-off, subkeys, seeds, pads, three blocks, the reuse of nonces and blocks, marks, the lock on items at a vouch,
and both locks of each signer are real. Each signature goes to the ML-DSA-65 verifier of the package cryptography. Each attack runs with its rule kept and with the rule dropped.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _stored_value import *

rng = np.random.default_rng(13)
M, H, BY, BW, B2, W, I_, W2, BZ = 13, 4, 19, 15, 14, 144, 2, 18, G1 - BETA - 1
n1, inv = H + 1, lambda k: pow(k, -1, Q)
ranges = lambda b: (n1 * 2 ** (23 - b) - Q // 2 ** b, n1)
(KP, KM), (KP2, KM2), R1, R2 = ranges(BY), ranges(BW), n1 * (W - 1) + W * (I_ - 1), n1 * (W2 - 1)
C0, C2 = (8 * R1 + 7 * n1 - KP + KM) // 16, (16 * R2 + 15 * n1 - KP2 + KM2) // 32
MUL = np.zeros((32, 32), dtype=np.int64)
for a in range(32):
    for b in range(32):
        v = 0
        for i in range(5): v ^= (a << i) * (b >> i & 1)
        for i in range(8, 4, -1): v ^= (37 << (i - 5)) * (v >> i & 1)
        MUL[a, b] = v
INV = [0] + [int(np.nonzero(MUL[a] == 1)[0][0]) for a in range(1, 32)]
xor = lambda v: np.bitwise_xor.reduce(np.array(v), axis=0)
def lag_q(S):
    return [int(np.prod([y * inv(y - x) % Q for y in S if y != x], dtype=object)) % Q for x in S]
def lag_2(S):
    out = []
    for x in S:
        w = 1
        for y in S:
            if y != x: w = MUL[w, MUL[y, INV[x ^ y]]]
        out.append(int(w))
    return out
def share(v, mod2=False):
    co = [v] + [rng.integers(0, 32 if mod2 else Q, v.shape) for _ in range(H)]; out = {}
    for a in range(1, M + 1):
        y = np.zeros_like(v)
        for c in reversed(co): y = MUL[y, a] ^ c if mod2 else (y * a + c) % Q
        out[a] = y
    return out
def inner2(k, x):
    """An inner product in GF(2^260) = GF(32)[X]/(X^52 + X^3 + 1), on 24 elements."""
    m = xor(MUL[k[:, :, None], x[:, None, :]]); p = np.zeros(103, dtype=np.int64)
    for i in range(52): p[i:i + 52] ^= m[i]
    for i in range(102, 51, -1): p[i - 52] ^= p[i]; p[i - 49] ^= p[i]
    return p[:52]
to_bits = lambda w: np.append(((w.reshape(-1, 1) >> np.arange(4)) & 1).ravel(), [0] * 96)
to_k = lambda pts: xor([MUL[pts.reshape(24, 52, 5)[:, :, i], 1 << i] for i in range(5)])
from_bits = lambda b: (b[:6144].reshape(-1, 4) @ [1, 2, 4, 8]).reshape(6, 256)
F = lambda k, shape, mod, *lab: stream("F", k, *lab).integers(0, mod, shape)
seed = lambda k, *lab: np.frombuffer(hashed("F", k, *lab, n=32), dtype=np.uint8)
Gq = lambda shape, mod, *lab: stream("G", *lab).integers(0, mod, shape)
class Refused(Exception): pass


def item(rows, k, b):
    xi = rng.integers(0, Q, (n1, rows, 256)); Fv = np.minimum(xi + xi // 1023, (1 << 23) - 1)
    return dict(xi=xi.sum(0) % Q, I=((((-xi) % k) << b) + (Fv >> (23 - b))).sum(0))
def test(key, w1, c, Dv, ps, pl):
    J = (32 * Dv * 2 ** B2 + Q) // (2 * Q); rest = 16 * Dv - J * Q / 2 ** B2; v = pl + w1 - 8 * G; hi, lo, e = v // 16 + C2, -((15 * n1 - v) // 16) - (R2 - C2), centre(mul(c, key.t0 % Q))
    return (bool(((pl >= KP2 + rest + 16 * BETA) & (pl < Q - KM2 + rest - 16 * BETA) & (hi < G2 - BETA) & (lo > BETA - G2)).all()), bool(((hi + e > G2) | (lo + e <= -G2)).sum() <= OMEGA),
            bool(((ps >= max(KP + 8 * BETA, 8 * (G + R1 - C0 - BZ) + 7 * n1)) & (ps < min(Q - KM - 8 * BETA, 8 * (G - C0 + BZ) - 6))).all()))
top = lambda Dv: (32 * Dv * 2 ** B2 + Q) // (2 * Q) >> B2


class World:
    def __init__(w, T, off=""):
        w.T, w.off, w.key, w.items, w.n = T, off, Key(rng), {}, 0; k = w.key
        add = lambda v: (lambda r: r + [(v - sum(r)) % Q])([rng.integers(0, Q, v.shape) for _ in range(T - 1)])
        w.s, w.K, w.K2 = add(k.s1), [rng.integers(0, Q, (256, 11)) for _ in range(T)], [rng.integers(0, 32, (24, 52)) for _ in range(T)]
        w.Kp, w.K2p = [share(x) for x in w.K], [share(x, True) for x in w.K2]; w.sig = [add(slotwise(x, packed(8 * k.s1, 16 * k.mul(k.s1)))) for x in w.K]
        w.k = {(a, j): rng.bytes(32) for a in range(1, M + 1) for j in range(T)}; w.kk = {(i, j): rng.bytes(32) for i in range(T) for j in range(i)}
        w.restart()
    def restart(w):
        w.st, w.rec, w.live = [{} for _ in range(w.T)], [{} for _ in range(w.T)], [set() for _ in range(w.T)]
    def pad(w, j, shape, mod, *lab):
        p = [(1 if i < j else -1) * F(w.kk[max(i, j), min(i, j)], shape, mod, *lab) for i in range(w.T) if i != j]
        return xor(np.abs(p)) if mod in (32, 256) else sum(p) % mod
    def join(w, j, rid, names):
        for n in names:
            if n in w.items:
                if w.st[j].get(n) not in ("free", "bound"): raise Refused
                for r in w.rec[j].values():
                    if n in r["items"]: r["step"] = 9
                if w.off != "lock": w.st[j][n] = "locked"
        w.live[j].add(rid)
    def take(w, j, rid, names, R, Dh):
        if rid not in w.live[j] and w.off != "take": raise Refused
        w.live[j].discard(rid)
        for n in names: w.st[j][n] = "bound"
        w.rec[j][rid] = dict(step=0, items=names, R=R, D=Dh)
    def batch(w, names, vouch=True, spoil=False, lie=False):
        """One attempt on a nonce and three blocks, new or carried. Returns the hand-off."""
        w.n += 1; rid = b"b%d" % w.n; k = w.key
        if vouch:
            for j in range(w.T): w.join(j, rid, names)
        elif w.off != "vouch": raise Refused
        if spoil: return {n: w.items[n]["xi"] for n in names}
        out = {}
        for n in names:
            if n not in w.items:
                it = w.items[n] = item(5, 8, BY) if n[0] == "y" else item(2, 16, BW); it["pt"] = share(it["xi"])
                if n[0] == "y":
                    it["R"] = [1 + (w.n + i) % M for i in range(n1)]; it["u"] = rng.integers(0, 8, (n1, 5, 256)); it["g"] = ((it["I"] >> BY) + it["u"].sum(0)) % 8
                    it["co"] = sum(l * it["pt"][a] - sum(F(w.k[a, j], (5, 256), Q, n, "xi") for j in range(w.T)) for l, a in zip(lag_q(it["R"]), it["R"])) % Q
        y_, bl = w.items[names[0]], [w.items[n] for n in names[1:]]; R = y_["R"]; xi2 = np.concatenate([b["xi"] for b in bl])
        m, m2, u2, m0 = rng.integers(0, W, (n1, 5, 256)), rng.integers(0, W2, (n1, 6, 256)), rng.integers(0, 16, (n1, 6, 256)).sum(0), rng.integers(0, I_, (5, 256))
        y = ((y_["xi"] + y_["g"] - y_["u"].sum(0)) * inv(8) - G - m.sum(0) - W * m0 + C0) % Q; Dv = (k.mul(y) + m2.sum(0) - C2 + G2 - (xi2 - u2) * inv(16)) % Q
        J = (32 * Dv * 2 ** B2 + Q) // (2 * Q); w1 = ((((np.concatenate([b["I"] for b in bl]) >> (BW - B2)) + J) >> B2) + u2) % 16
        Wp, m0p = share(to_bits((w1 - top(Dv)) % 16), True), share(np.append(m0.ravel(), [0] * 18).reshape(59, 22) @ 2 ** np.arange(22))
        xp = {a: (np.concatenate([b["pt"][a] for b in bl]) + 16 * Dv) % Q for a in range(1, M + 1)}; P = (k.mul(2 * y_["g"] + 1) + 8 * G) % Q
        sd = lambda a, use: xor([seed(w.k[a, j], rid, use) for j in range(w.T)])
        out = dict(rid=rid, names=names, D=Dv, P=P, R=R, y=y, g=y_["g"], xi=y_["co"], rel={}, m0={},
                   V=sum(l * (xp[a] - 2 * k.mul(y_["pt"][a]) - P) - sum(Gq((6, 256), Q, "V", rid, a, j, seed(w.k[a, j], rid, "V")) for j in range(w.T)) for l, a in zip(lag_q(R), R)) % Q,
                   om=xor([(MUL[Wp[a], l] & 1) ^ Gq(6240, 2, "top", rid, a, sd(a, "top")) for l, a in zip(lag_2(R), R)]), seeds={a: sd(a, "rel") for a in R})
        if lie: out["om"] = out["om"] ^ np.tile([1, 0, 0, 0], 1560)
        for i, (l, a) in enumerate(zip(lag_q(R), R)):
            out["rel"][a] = (8 * m[i] + y_["u"][i] - Gq((5, 256), 2048, "rel", rid, a, sd(a, "rel"))) % 2048; out["m0"][a] = (l * m0p[a] - Gq(59, Q, "rel0", rid, a, sd(a, "rel"))) % Q
        Pn = list(range(1, 2 * H + 2)); pk = {a: packed(y_["pt"][a], xp[a]) for a in Pn}; wk = {a: to_k(Wp[a]) for a in Pn}
        out["ta"] = [sum(l * inner(w.Kp[i][a], pk[a]) - sum(F(w.k[a, j], 11, Q, rid, "ta", i) for j in range(w.T)) for l, a in zip(lag_q(Pn), Pn)) % Q for i in range(w.T)]
        out["tb"] = [xor([MUL[inner2(w.K2p[i][a], wk[a]), l] ^ xor([F(w.k[a, j], 52, 32, rid, "tb", i) for j in range(w.T)]) for l, a in zip(lag_2(Pn), Pn)]) for i in range(w.T)]
        for j in range(w.T): w.take(j, rid, names, R, hashed(Dv))
        return out
    def step1(w, j, rid, msg):
        r = w.rec[j][rid]
        if r["step"]: raise Refused
        r.update(step=1, msg=msg, d=hashed(rid, msg)); return [seed(w.k[a, j], rid, "top") ^ w.pad(j, 32, 256, r["d"], "top", a) for a in r["R"]]
    def fix(w, j, rid, w1):
        r = w.rec[j][rid]; k = w.key
        if r["step"] != 1: raise Refused
        c = sample_in_ball(challenge(message_rep(k.pk, r["msg"]), w1)); d = hashed(r["d"], w1); sk = [seed(w.k[a, j], rid, "V") for a in r["R"]]
        ps = (sum(F(w.k[a, j], (5, 256), Q, r["items"][0], "xi") for a in r["R"]) + 8 * mul(c, w.s[j])) % Q
        low = (2 * k.mul(ps) + sum(Gq((6, 256), Q, "V", rid, a, j, s) for a, s in zip(r["R"], sk)) + w.pad(j, (6, 256), Q, d, "low")) % Q
        r.update(step=2, w1=w1, c=c, d=d, sk=sk, low=low)
    def step2(w, j, rid, b):
        r = w.rec[j][rid]
        if r["step"] not in (2, 3) or b not in range(3): raise Refused
        if w.off != "block": w.st[j][r["items"][1 + b]] = "spent"
        return r["low"][2 * b:2 * b + 2]
    def step3(w, j, rid):
        r = w.rec[j][rid]
        if r["step"] not in (2, 3) and w.off != "closed": raise Refused
        for n in r["items"]: w.st[j][n] = "spent"
        r["step"] = 3; return r["sk"], r["low"]
    def step4(w, j, rid, ps, pl, Dv):
        r = w.rec[j][rid]; k = w.key
        if r["step"] != 3 or hashed(Dv) != r["D"]: raise Refused
        r["step"] = 9
        if not all(test(k, r["w1"], r["c"], Dv, ps, pl)): raise Refused
        d = hashed(r["d"], ps, pl); g, g2 = F(b"own%d" % j, 11, Q, d) * (w.off != "low"), F(b"own%d" % j, 52, 32, d, "k") * (w.off != "top"); Pn = range(1, 2 * H + 2); ch = ntt(r["c"])
        ta = [(sum(F(w.k[a, j], 11, Q, rid, "ta", i) for a in Pn) + ch @ w.sig[i][j] + w.pad(j, 11, Q, d, "a", i)) % Q for i in range(w.T)]
        tb = [xor([F(w.k[a, j], 52, 32, rid, "tb", i) for a in Pn]) ^ w.pad(j, 52, 32, d, "b", i) for i in range(w.T)]
        ta[j] = (ta[j] + g - inner(w.K[j], packed(ps, (pl + 16 * mul(r["c"], k.t)) % Q))) % Q; tb[j] = tb[j] ^ g2 ^ inner2(w.K2[j], to_k(to_bits((r["w1"] - top(Dv)) % 16)))
        return ta, tb, np.array([seed(w.k[a, j], rid, "rel") for a in r["R"]]) ^ Gq((n1, 32), 256, "lock", d, j, g, g2), d
    def start(w, B, msg):
        sd = xor([w.step1(j, B["rid"], msg) for j in range(w.T)]); w1 = (from_bits(B["om"] ^ xor([Gq(6240, 2, "top", B["rid"], a, s.astype(np.uint8)) for a, s in zip(B["R"], sd)])) + top(B["D"])) % 16
        for j in range(w.T): w.fix(j, B["rid"], w1)
        ct = challenge(message_rep(w.key.pk, msg), w1); c = sample_in_ball(ct)
        return w1, ct, c, (2 * w.key.mul(B["xi"]) + B["V"] + B["P"] - 16 * mul(c, w.key.t)) % Q
    def finish(w, B, pub):
        got = [w.step3(j, B["rid"]) for j in range(w.T)]; V = sum(Gq((6, 256), Q, "V", B["rid"], a, j, s) for j, g in enumerate(got) for a, s in zip(B["R"], g[0])) % Q
        ps = solve(w.key.inv, (sum(g[1][:5] for g in got) - V[:5]) * inv(2) % Q); return (ps + B["xi"]) % Q, (2 * w.key.mul(ps) + V + pub) % Q
    def unlock(w, B, ps, pl):
        got = [w.step4(j, B["rid"], ps, pl, B["D"]) for j in range(w.T)]; d = got[0][3]
        g = [(sum(x[0][i] for x in got) + B["ta"][i]) % Q * (w.off != "low") for i in range(w.T)]; g2 = [(xor([x[1][i] for x in got]) ^ B["tb"][i]) * (w.off != "top") for i in range(w.T)]
        return xor([x[2] ^ Gq((n1, 32), 256, "lock", d, j, g[j], g2[j]) for j, x in enumerate(got)]).astype(np.uint8)
    def fresh(w, old=None):
        new = lambda t: (t, rng.bytes(8).hex())
        return [n if old and w.st[0].get(n) == "bound" else new(t) for n, t in zip(old or [0] * 4, "yabc")]
opens = lambda B, sd: all((s == B["seeds"][a]).all() for a, s in zip(B["R"], sd))


def sign_many(T, nsig, stages, k_):
    w = World(T); k = w.key; ver = MLDSA65PublicKey.from_public_bytes(k.pk); names = None; z_ = dict.fromkeys("att non blk bits rounds stock".split(), 0)
    for i in range(nsig):
        msg = b"m%d" % i
        while True:
            names = w.fresh(names); B = w.batch(names); z_["att"] += 1; w1, ct, c, pub = w.start(B, msg); z_["bits"] += 256 * n1; z_["rounds"] += 1
            J = (32 * B["D"] * 2 ** B2 + Q) // (2 * Q); rest = 16 * B["D"] - J * Q / 2 ** B2; have = np.zeros((6, 256), dtype=np.int64)
            lo = np.maximum(KP2 + rest + 16 * BETA, 16 * (BETA - G2 + R2 - C2) + 15 * n1 + 8 * G - w1); hi = np.minimum(Q - KM2 + rest - 16 * BETA, 16 * (G2 - BETA - C2) + 8 * G - w1)
            for b in range(3):
                s = slice(2 * b, 2 * b + 2); go, have[s], r = staged(lambda bb: [w.step2(j, B["rid"], b) >> (23 - bb) for j in range(T)], T, pub[s], lo[s], hi[s], stages, k_)
                z_["blk"] += 1; z_["rounds"] += r
                if not go: break
            z_["bits"] += have.sum()
            if not go: continue
            z_["non"] += 1; z_["bits"] += 256 * n1 + (23 - have[:5]).sum(); z_["rounds"] += 1; ps, pl = w.finish(B, pub)
            if not all(test(k, w1, c, B["D"], ps, pl)): continue
            sd = w.unlock(B, ps, pl); z_["bits"] += T * 513 + 256 * n1; z_["rounds"] += 1
            mu = sum((B["rel"][a] + Gq((5, 256), 2048, "rel", B["rid"], a, s)) % 2048 for a, s in zip(B["R"], sd)); m0 = sum(B["m0"][a] + Gq(59, Q, "rel0", B["rid"], a, s) for a, s in zip(B["R"], sd)) % Q
            num = ps + B["g"] - mu - 8 * W * ((m0[:, None] >> np.arange(22)) & 1).ravel()[:1280].reshape(5, 256); assert (num % 8 == 0).all()
            z = num // 8 - G + C0; h = high_bits((k.mul(z) - mul(c, k.t1 << D)) % Q) != w1; ver.verify(sig_encode(ct, z, h), msg); z_["stock"] += k.stock(B["y"], w1, c, z, h); break
    print(f"T = {T}, stages {stages}, three blocks: {nsig} verified, {z_['stock']} stock passes on the same nonce; attempts {z_['att'] / nsig:.2f}, cores {z_['blk'] / 3 / nsig:.2f}, "
          f"nonces {z_['non'] / nsig:.2f}, sent {z_['bits'] / 8e3 / nsig:.1f} kB, rounds {z_['rounds'] / nsig:.1f}", flush=True)
def attack(off, kind, runs=8):
    won = 0
    for _ in range(runs):
        w = World(3, off); k = w.key; names = w.fresh(); B = w.batch(names); w1, ct, c, pub = w.start(B, b"x")
        try:
            if kind == "lock":         # a vouched batch is spoiled, and a third batch names its nonce again
                xi = w.batch(names[:1], spoil=True)[names[0]]; B3 = w.batch(names); _, _, c3, pub3 = w.start(B3, b"y")
                won += bool((centre(intt(ntt(w.finish(B3, pub3)[0] - xi) * inverse(ntt(8 * c3)) % Q)) == k.s1).all())
            if kind == "vouch":        # a batch names a live nonce and is spoiled, and step 3 is then asked on the old attempt
                xi = w.batch(names[:1], vouch=off != "vouch", spoil=True)[names[0]]; won += bool((centre(intt(ntt(w.finish(B, pub)[0] - xi) * inverse(ntt(8 * c)) % Q)) == k.s1).all())
            if kind == "block":        # a block that has opened is carried into the next batch
                a = (sum(w.step2(j, B["rid"], 0) for j in range(3)) + pub[:2] - 16 * B["D"][:2]) % Q; B2_ = w.batch(names); _, _, c2, pub2 = w.start(B2_, b"x")
                b = (sum(w.step2(j, B2_["rid"], 0) for j in range(3)) + pub2[:2] - 16 * B2_["D"][:2]) % Q; won += bool((centre(intt(ntt(a - b) * inverse(ntt(16 * (c2 - c))) % Q)) == k.s2[:2]).all())
            if kind == "closed":       # subkeys from an attempt that was closed when its nonce was carried on
                [w.step2(j, B["rid"], b) for j in range(3) for b in range(3)]; B2_ = w.batch(w.fresh(names)); _, _, c2, pub2 = w.start(B2_, b"x"); p2 = w.finish(B2_, pub2)[0]
                won += bool((centre(intt(ntt(w.finish(B, pub)[0] - p2) * inverse(ntt(8 * (c - c2))) % Q)) == k.s1).all())
        except Refused: pass
    return won
def lies(off, runs):
    w = World(3, off); k = w.key; n, opened = [0, 0], [0, 0]
    while min(n) < runs:
        for t in (0, 1):
            if n[t] >= runs: continue
            B = w.batch(w.fresh(), lie=bool(t)); w1, ct, c, pub = w.start(B, b"x"); ps, pl = w.finish(B, pub); r = test(k, w1, c, B["D"], ps, pl)
            if t == 0 and r[2] and not r[0]: n[0] += 1; opened[0] += opens(B, w.unlock(B, ps, np.clip(pl, 40000, Q - 40000)))
            if t == 1 and all(r): n[1] += 1; opened[1] += opens(B, w.unlock(B, ps, pl))
    return opened


if __name__ == "__main__":
    sign_many(3, 40, (4, 18), 2.5); sign_many(17, 12, (6, 18), 2.5)
    for kind, text in (("vouch", "a batch with no vouch names a live nonce and is spoiled: s1"), ("lock", "no lock at the vouch, a spoiled nonce is named again: s1"), ("block", "bits of a block with no mark, and the block carried: two polynomials of s2"), ("closed", "subkeys from a closed attempt: s1")):
        print(f"{text} in {attack(kind, kind)} of 8 runs; with the rule kept {attack('', kind)} of 8", flush=True)
    print("a false low part, and false high bits: seeds opened %s times of 12 each; with no first lock %s, with no second lock %s" % (lies("", 12), lies("low", 12), lies("top", 12)))
