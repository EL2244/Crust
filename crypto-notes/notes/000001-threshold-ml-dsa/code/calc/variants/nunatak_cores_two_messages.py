"""Nunatak on cores (proofs/nunatak-cores.md, section 5, near form 7): with labels that lack M', two approved messages bring one attempt to its release, which gives s2.

Run:  python3 nunatak_cores_two_messages.py        (numpy and cryptography, under a minute)

Items and attempts are those of nunatak_cores_toy.py, with 13 signers and f = 12. Steps 1 to 4 run at two honest signers, at the points 1 and 2, on points of degree 12,
with digests, pads between the two, the tests (T1) and (T2), the count of hints and tags on residues. The adversary holds the points 3 to 14: eleven signers, and a helper at 11.
The batch is ideal. A tag has one coordinate of the eleven, the top is split into terms modulo 16 and has no tag, and pads toward cheaters are left out, since the adversary knows them.
Each honest signer forms c from its own message. The sums then open under 20/11 c1 - 9/11 c2, the tags fit this value, and after the release w1 shows (c1 - c2) s2 modulo 11.
For honest signers at x1 and x2 and a corrupt helper at h the weight of c1 is x2 (h - x1) / ((x2 - x1) h). The move needs a set of signers for which its denominator is 11 or 13.
Labels without the attempt or the step, and two messages with one mu, are not played here.
"""
import hashlib
import sys
from functools import reduce
from nunatak_cores_toy import *

H2, C = (1, 2), list(range(3, 15)); S = [1, 2] + [x for x in C if x != 11]
lag = lambda at, xs, j: reduce(lambda p, k: p * (at - k) * inv(j - k) % Q, [k for k in xs if k != j], 1)
lam = {j: lag(0, S, j) for j in H2}; alpha = lam[1] * lag(1, [0] + C, 0) % Q; assert alpha * 11 % Q == 20 and len(S) == T and len(C) == f
Hash = lambda *a: hashlib.shake_256(b"".join(x if isinstance(x, bytes) else np.ascontiguousarray(x, dtype=np.int64).tobytes() for x in a)).digest(64)
dot = lambda a, b: int((a * b % Q).sum() % Q)
def points(v):
    co = rng.integers(0, Q, (f,) + v.shape)
    return {x: (reduce(lambda p, a: (p + a) * x % Q, co, 0) + v) % Q for x in (*H2, *C)}
def rest(P, j): return sum(lag(j, [0] + C, k) * P[k] % Q for k in C) % Q      # the part of point j that the points of the adversary give

A, s1, s2, t, t1, t0, pk = keygen(); k12 = rng.bytes(32); P1, P2 = points(s1 % Q), points(s2 % Q)
KEY = {v: rng.integers(0, Q, (L + K, 256)) for v in H2}; SIG = {v: points((KEY[v] * ntt(np.r_[8 * s1, -16 * s2]) % Q).sum(0) % Q) for v in H2}
def pad(j, d, step, shape, m):
    x = np.frombuffer(hashlib.shake_256(k12 + d + step).digest(8 * int(np.prod(shape))), dtype=np.uint64) % m
    return (1 if j == 1 else -1) * x.astype(np.int64).reshape(shape)


def play(msg, label):
    """One attempt. msg gives the approved message of each honest signer, and label says if the first digest reads it. It gives where the attempt ended, and the view at a release."""
    a = None
    while a is None: n, c = nonce(), core(K, 16, BW); a = attempt(A, n, c)
    rid = rng.bytes(64); X, X2, zeta = points(n["xi"]), points(c["xi"]), {v: rng.integers(0, Q, 1) for v in H2}
    Z = {v: points(zeta[v]) for v in H2}; note = {v: dot(KEY[v], ntt(np.r_[n["xi"], c["xi"]])) - int(zeta[v][0]) for v in H2}
    W = rng.integers(0, 16, (2, K, 256)); own = (a["w1"] - W.sum(0)) % 16                       # own: the terms of the cheaters, with the public part
    d = {j: Hash(rid, msg[j] if label else b"") for j in H2}
    w1 = (sum(W[j - 1] + pad(j, d[j], b"top", (K, 256), 16) for j in H2) + own) % 16              # step 1
    d = {j: Hash(d[j], w1) for j in H2}; ch = {j: sample_in_ball(challenge(message_rep(pk, msg[j]), w1)) for j in H2}; low = np.zeros((K, 256), np.int64)
    for b in range(3):                                                                            # step 2
        sl = slice(2 * b, 2 * b + 2)
        sent = sum(lam[j] * ((X2[j][sl] - 16 * mul(ch[j], P2[j][sl])) % Q) % Q + pad(j, d[j], b"block%d" % b, (2, 256), Q) for j in H2)
        low[sl] = (sent - sum(lam[j] * ((rest(X2, j)[sl] - 16 * mul(ch[j], rest(P2, j)[sl])) % Q) % Q for j in H2)) % Q
        d = {j: Hash(d[j], low[sl]) for j in H2}; p2 = (low + 16 * a["Dt"]) % Q
        if not ((p2[sl] >= LO2 + 16 * BETA) & (p2[sl] < Q - UP2 - 16 * BETA)).all(): return "(T1)", None
    for j in H2:
        v = (p2 + w1 - 8 * G) // 16 + mul(ch[j], t0)
        if ((v > G2) | (v <= -G2)).sum() > OMEGA: return "hints", None
    sent = sum(lam[j] * ((X[j] + 8 * mul(ch[j], P1[j])) % Q) % Q + pad(j, d[j], b"nonce", (L, 256), Q) for j in H2)      # step 3
    psi = (sent - sum(lam[j] * ((rest(X, j) + 8 * mul(ch[j], rest(P1, j))) % Q) % Q for j in H2)) % Q
    for v in H2:
        term = lambda j: lam[j] * ((int(Z[v][j][0]) + dot(ntt(ch[j]), SIG[v][j])) % Q) + int(pad(j, d[j], b"tag%d" % v, (1,), Q)[0])
        reply = term(3 - v) - sum(lam[j] * ((int(rest(Z[v], j)[0]) + dot(ntt(ch[j]), rest(SIG[v], j))) % Q) for j in H2)
        if (reply + term(v) + note[v] - dot(KEY[v], ntt(np.r_[psi, low]))) % Q: return "check", None      # step 4, at signer v
    if not ((psi >= LO + 8 * BETA) & (psi < Q - UP - 8 * BETA)).all(): return "(T2)", None
    d = {j: Hash(d[j], psi) for j in H2}; m = 1 << int(72 * T - 1).bit_length()
    out = sum(8 * a["m"][j - 1] + n["u"][j - 1] + pad(j, d[j], b"release", (L, 256), m) for j in H2) + (8 * a["m"][2:] + n["u"][2:]).sum(0)
    return "released", dict(w1=w1, psi=psi, g=n["g"], ch=ch, out=(out + 32 * T) % m - 32 * T)


def solve(v):
    """s2 from the view of a release and the public key."""
    z = ((v["psi"] + v["g"] - v["out"]) * inv(8) - G) % Q
    r = (intt(mat(A, ntt(z))) - alpha * mul(v["ch"][1], t) - (1 - alpha) % Q * mul(v["ch"][2], t)) % Q      # A y less the mixed challenge times s2
    k = np.abs(np.stack([centre(r + k * Q // 11 - G * v["w1"]) for k in range(11)])).argmin(0)
    dc = v["ch"][1] - v["ch"][2]; M = np.c_[[np.r_[dc[i::-1], -dc[:i:-1]] for i in range(256)], (-k * Q * pow(20, -1, 11)).T] % 11
    for col in range(256):
        p = col + np.nonzero(M[col:, col])[0][0]; M[[col, p]] = M[[p, col]]; M[col] = M[col] * pow(int(M[col, col]), -1, 11) % 11
        row = M[col].copy(); M = (M - np.outer(M[:, col], row)) % 11; M[col] = row
    return centre(M[:, 256:].T, 11)


bad = []
def check(text, good): print("ok  " if good else "FAIL", text, flush=True); bad.extend([] if good else [text])
def run(count, msg, label):
    out = [play(msg, label) for _ in range(count)]; ends = {e: sum(o[0] == e for o in out) for e in ("(T1)", "hints", "check", "(T2)", "released")}
    return ", ".join("%s %d" % x for x in ends.items()), ends, [o[1] for o in out if o[1]]
text, ends, views = run(40, {1: b"one", 2: b"one"}, True)
z = [(v["psi"] + v["g"] - v["out"]) // 8 - G for v in views]; h = [(high_bits((intt(mat(A, ntt(x))) - mul(v["ch"][1], t1 << D)) % Q) != v["w1"]).astype(int) for x, v in zip(z, views)]; n = 0
for x, y, v in zip(z, h, views):
    if y.sum() <= OMEGA: MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(challenge(message_rep(pk, b"one"), v["w1"]), x, y), b"one"); n += 1
check("one message, all rules, 40 attempts end at: %s; %d signatures verify" % (text, n), ends["check"] == 0 < n)
text, ends, views = run(60, {1: b"one", 2: b"two"}, False); right = [int((solve(v) == s2).sum()) for v in views]      # the judge
check("two messages, no M' in the digest, 60 attempts end at: %s; entries of s2, of 1536, from each release alone: %s" % (text, right), ends["check"] == 0 and right and min(right) == 1536)
text, ends, views = run(60, {1: b"one", 2: b"two"}, True)
check("control, two messages under all rules, 60 attempts end at: %s" % text, ends["released"] == 0 < ends["check"])
sys.exit(bool(bad))
