"""Attacks on loose readings of proofs/stored-value-cores.md, at full size, on the toy as a library.

Run: python3 stored_value_cores_attacks.py
"""
from math import comb, log2
import numpy as np
import stored_value_cores_toy as T
from stored_value_cores_toy import *
F0, G0 = T.F, T.Gq
def fmul(k):
    out = np.zeros((11, 11), dtype=np.int64)
    for i in range(11):
        e = np.zeros(11, dtype=np.int64); e[i] = 1; out[:, i] = fold(np.outer(k, e) % Q)
    return out
def solve_mod(M_, y):
    M_ = np.concatenate([M_ % Q, y[:, None] % Q], axis=1); n = M_.shape[1] - 1; r = 0
    for c in range(n):
        p = np.nonzero(M_[r:, c])[0]
        if not len(p): return None
        p = p[0] + r; M_[[r, p]] = M_[[p, r]]; M_[r, c:] = M_[r, c:] * pow(int(M_[r, c]), -1, Q) % Q
        M_[r + 1:, c:] = (M_[r + 1:, c:] - M_[r + 1:, c, None] * M_[r, c:]) % Q; r += 1
    x = np.zeros(n, dtype=np.int64)
    for c in range(n - 1, -1, -1): x[c] = (M_[c, n] - int((M_[c, c + 1:n] * x[c + 1:] % Q).sum() % Q)) % Q
    return x
def lin(key, Kv):
    """Slot by slot, the 11 by 5 map s1 -> K * (8 s1, 16 A s1)."""
    out = np.zeros((256, 11, 5), dtype=np.int64)
    for n in range(256):
        Bn = np.concatenate([8 * np.eye(5, dtype=np.int64), 16 * key.A[:, :, n] % Q]); m = fmul(Kv[n])
        out[n] = sum(m[:, i, None] * Bn[i][None, :] % Q for i in range(11)) % Q
    return out
is_key = lambda key, x: x is not None and bool((centre(intt(x.reshape(256, 5).T)) == key.s1).all())
MID = lambda: (np.full((5, 256), Q // 2), np.full((6, 256), 8 * G))

def tag_streams(loose, Tn=17):
    """Streams of the tags do not name the owner i. No helper is corrupt. Signer 0 is honest. One approval, no step 4."""
    T.F = (lambda k, sh, mod, *lab: F0(k, sh, mod, *(lab[:2] if len(lab) == 3 and lab[1] == "ta" else lab))) if loose else F0
    w = World(Tn); k = w.key; L = [lin(k, (w.K[i] - w.K[1]) % Q) for i in range(2, Tn)]; rows, ys, n = [], [], 0
    while 11 * len(rows) < 1290:
        B = w.batch(w.fresh()); w1, ct, c, pub = w.start(B, b"x"); ps, pl = w.finish(B, pub); n += 1; ch = ntt(c); tv = packed(ps, (pl + 16 * mul(c, k.t)) % Q)
        for i in range(2, Tn):
            rows.append((L[i - 2] * ch[:, None, None] % Q).transpose(1, 0, 2).reshape(11, 1280)); ys.append((inner((w.K[i] - w.K[1]) % Q, tv) - B["ta"][i] + B["ta"][1]) % Q)
    T.F = F0
    return n, is_key(k, solve_mod(np.concatenate(rows), np.concatenate(ys)))

def no_step3(loose, Tn=17):
    """Locks with no step 3: nonce and blocks stay free and are carried. Signer 0 is honest, and no helper is corrupt."""
    w = World(Tn); k = w.key; L = [lin(k, w.K[i]) for i in range(1, Tn)]; names = w.fresh(); got = []
    for b in range(9):
        B = w.batch(names); w1, ct, c, pub = w.start(B, b"m%d" % b); ps, pl = MID()
        if loose:
            for j in range(Tn): w.rec[j][B["rid"]]["step"] = 3
        try: out = [w.step4(j, B["rid"], ps, pl, B["D"]) for j in range(Tn)]
        except Refused: return "refused"
        d = out[0][3]; one = []
        for i in range(1, Tn):
            sm = (sum(x[0][i] for x in out) + B["ta"][i] - F0(b"own%d" % i, 11, Q, d)) % Q
            one.append((sm + inner(w.K[i], packed(ps, (pl + 16 * mul(c, k.t) - 16 * B["D"]) % Q))) % Q)
        got.append((ntt(c), one))
    rows = [(L[i] * ((ch - got[0][0]) % Q)[:, None, None] % Q).transpose(1, 0, 2).reshape(11, 1280) for ch, one in got[1:] for i in range(Tn - 1)]
    ys = [(one[i] - got[0][1][i]) % Q for ch, one in got[1:] for i in range(Tn - 1)]
    return len(got), is_key(k, solve_mod(np.concatenate(rows), np.concatenate(ys)))

def one_cover(loose, runs=12):
    """One 32-byte cover for all parts o_aj. One helper of R is corrupt, no signer is. Told values are constant and false."""
    T.Gq = (lambda sh, mod, *lab: np.tile(G0(32, mod, *lab), (n1, 1)) if lab[0] == "lock" else G0(sh, mod, *lab)) if loose else G0
    w = World(3); k = w.key; won = refused = 0
    for _ in range(runs):
        B = w.batch(w.fresh()); w1, ct, c, pub = w.start(B, b"x"); ps, pl = w.finish(B, pub); refused += not all(test(k, w1, c, B["D"], ps, pl))
        out = [w.step4(j, B["rid"], *MID(), B["D"]) for j in range(3)]; a = B["R"][0]
        sd = xor([x[2] ^ (x[2][0] ^ seed(w.k[a, j], B["rid"], "rel")) for j, x in enumerate(out)]).astype(np.uint8); won += opens(B, sd)
    T.Gq = G0
    return won, refused

def retake(loose, runs=8):
    """After a restart of all signers the coordinator replays request, salts, pub and verdicts."""
    won = 0
    for _ in range(runs):
        w = World(3, "take" if loose else ""); k = w.key; names = w.fresh(); B = w.batch(names); w1, ct, c, pub = w.start(B, b"x"); p1 = w.finish(B, pub)[0]
        w.restart()
        try:
            for j in range(3): w.take(j, B["rid"], names, B["R"], hashed(B["D"]))
            w1, ct, c2, pub2 = w.start(B, b"y"); p2 = w.finish(B, pub2)[0]
            won += bool((centre(intt(ntt(p1 - p2) * inverse(ntt(8 * (c - c2))) % Q)) == k.s1).all())
        except Refused: pass
    return won

def top_again(loose, runs=12):
    """Step 2 is told false high bits, and step 4 is handed the true ones. Coordinator alone."""
    w = World(3); k = w.key; n = won = good = 0
    while n < runs:
        B = w.batch(w.fresh()); rid = B["rid"]; sd = xor([w.step1(j, rid, b"x") for j in range(3)])
        w1 = (from_bits(B["om"] ^ xor([G0(6240, 2, "top", rid, a, s.astype(np.uint8)) for a, s in zip(B["R"], sd)])) + top(B["D"])) % 16
        fake = rng.integers(0, 16, (6, 256))
        for j in range(3): w.fix(j, rid, fake)
        c = w.rec[0][rid]["c"]; pub = (2 * k.mul(B["xi"]) + B["V"] + B["P"] - 16 * mul(c, k.t)) % Q; ps, pl = w.finish(B, pub)
        if not all(test(k, w1, c, B["D"], ps, pl)): continue
        n += 1
        if loose:
            for j in range(3): w.rec[j][rid]["w1"] = w1
        try: sd = w.unlock(B, ps, pl)
        except Refused: continue
        if not opens(B, sd): continue
        won += 1
        mu = sum((B["rel"][a] + G0((5, 256), 2048, "rel", rid, a, s)) % 2048 for a, s in zip(B["R"], sd)); m0 = sum(B["m0"][a] + G0(59, Q, "rel0", rid, a, s) for a, s in zip(B["R"], sd)) % Q
        z = (ps + B["g"] - mu - 8 * W * ((m0[:, None] >> np.arange(22)) & 1).ravel()[:1280].reshape(5, 256)) // 8 - G + C0
        hint = high_bits((k.mul(z) - mul(c, k.t1 << D)) % Q) != w1
        good += bool(np.abs(z).max() < G1 - BETA and hint.sum() <= OMEGA and (high_bits((k.mul(z) - mul(c, k.t)) % Q) == w1).all())
    return won, good

def nonce_only(loose, runs=8):
    """Step 3 marks the nonce alone, so blocks that it has opened are carried. Coordinator alone."""
    won = 0
    for _ in range(runs):
        w = World(3); k = w.key; names = w.fresh(); B = w.batch(names); _, _, c, pub = w.start(B, b"x"); a = w.finish(B, pub)[1] - 16 * B["D"]
        for j in range(3 * loose): w.st[j].update(dict.fromkeys(names[1:], "bound"))
        try: B2 = w.batch(w.fresh()[:1] + names[1:])
        except Refused: continue
        _, _, c2, pub2 = w.start(B2, b"x"); b = w.finish(B2, pub2)[1] - 16 * B2["D"]
        won += bool((centre(intt(ntt((a - b) % Q) * inverse(ntt(16 * (c2 - c))) % Q)) == k.s2).all())
    return won

if __name__ == "__main__":
    print("challenges: log2 =", round(log2(comb(256, 49)) + 49, 1), flush=True)
    print("one cover: (opened, true views that Test refuses) rule dropped", one_cover(True), "kept", one_cover(False), "of 12", flush=True)
    print("take after a restart: key, rule dropped", retake(True), "kept", retake(False), "of 8", flush=True)
    print("w1 handed again in step 4: (opened, valid response to the chosen challenge under the true w1) rule dropped", top_again(True), "kept", top_again(False), "of 12", flush=True)
    print("tag streams with no owner, T = 17: (attempts, key) rule dropped, two runs", tag_streams(True), tag_streams(True), "kept", tag_streams(False), flush=True)
    print("locks with no step 3, T = 17: (answers, key) rule dropped, two runs", no_step3(True), no_step3(True), "kept", no_step3(False), flush=True)
    print("step 3 marks the nonce alone: s2, rule dropped", nonce_only(True), "kept", nonce_only(False), "of 8", flush=True)
