#!/usr/bin/env python3
"""Copies inside a session of Flurry, plain and gated, on the reference code at 3 of 5 (proofs/resets-short-keys.md, sections 6 and 7).
Run: python3 resets-short-keys-branches.py      (it imports the references in specs/reference; about a minute)
Real: keys, shares, nonces, masks and all steps, which are the reference's at full size. Ideal: pair keys are drawn directly, and G is SHAKE256 on the label and the input, for speed.
A copy is a copy of a key state, taken with its nonce after Commit, or before Commit in the plays on a repeated seed. The coordinator lies, and applications approve each message.
The adversary computes on messages and on the states of corrupt parties. A value shows when what it computed equals the true one, which only the judge reads."""
import copy, hashlib, importlib, random, struct, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")
Obj, Q, X, mul, pack, unpack, centre, b = R.Obj, R.Q, R.X, R.mul, R.pack, R.unpack, R.centre, F.b
class Stream:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 64))
        s.at += n; return s.buf[s.at - n:s.at]
G = R.G = F.G = lambda label, x: Stream(bytes([len(label)]) + label.encode() + x)
D, T, SEEDS = b(1, 2, 3, 4, 5), 3, 5
BIND = {  # line 6 of Answer, and three forms that leave out a part of its input
    "request and ctilde": F.bind, "request alone": lambda bw, rq, ct: G("bind", b(bw) + rq).read(64),
    "ctilde alone": lambda bw, rq, ct: G("bind", b(bw) + ct).read(64), "neither": lambda bw, rq, ct: G("bind", b(bw)).read(64)}

ROOT = [pow(1753, 2 * k + 1, Q) for k in range(256)]  # the roots of X^256 + 1 modulo q
AT, BACK = (np.array([[pow(r, s * n, Q) for n in range(256)] for r in ROOT]) for s in (1, -1))
def times(m, v): return ((m @ (v & 4095) + (m @ (v >> 12) % Q << 12)) % Q)  # exact in 63 bits
def divide(v, a):
    """The vector v over the polynomial a in Z_q[X]/(X^256 + 1), or None if a is no unit."""
    at = times(AT, a % Q)
    if not at.all(): return None
    inv = np.array([pow(int(x), -1, Q) for x in at])
    return np.array([times(BACK.T, times(AT, p % Q) * inv % Q) * pow(256, -1, Q) % Q for p in v])

class World:
    def __init__(w, seed, gated, S, corrupt):
        rng = random.Random(seed); w.fresh = lambda n=64: rng.randbytes(n); w.gated, w.S, w.C, w.n = gated, b(*S), corrupt, 0
        sk = [R.KeyGen_internal(w.fresh(32)) for _ in D]
        lst = F.make_list(bytes([65, T, 5]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk), w.fresh())
        pair = {(i, j): w.fresh(32) for i in D for j in D if i <= j}
        w.P = {i: Obj(sk=sk[i - 1], lst=lst, i=i, epoch=1, count=0, K={j: pair[min(i, j), max(i, j)] for j in D}) for i in D}
        w.key = {}; said = dict(F.NewKey(w.P, w.key, lst, D, struct.pack("<QQBB", 1, 900, 1, int(gated)), w.fresh(32), w.fresh))
        w.kid, w.pk, w.row, w.lam = w.key[0].kid, w.key[0].pk, w.key[0].row, dict(zip(w.S, F.lagrange(w.S, 0)))
        _, Fk, _, total, _, _ = F.read(said["open request"], "set", (64,), 32, 4416, 64, "terms")
        w.t = F.OpenSum("share", lst.lid, D, Fk, said["finish request"][:48 * len(D)], F.turn(w.kid, D), total, 23)  # the whole of t, from messages
    def s1(w): return centre(sum(w.lam[i] * w.key[i].share.astype(object) for i in w.S) % Q, Q).astype(np.int64)  # for the judge
    def commit(w, keys, seeds={}):
        w.n += 1; ask = F.enc(w.S) + b"".join(w.key[0].life[i] for i in w.S) + F.u64(*[w.n] * len(w.S)) if w.gated else None
        return (F.label(w.kid, ask) if ask else b""), {i: F.Commit(w.P[i], keys[i], seeds.get(i) or w.fresh(), ask) for i in w.S if i in keys}
    def session(w, keys, lab, made, M, who, old=None, same=(), keep_w=False, more=None):
        """One request to the states in who. With old it reuses the openings of that session. The salt is searched until the places in same have their old rotation.
        With keep_w a false sum brings back the opened vector of old, and more adds a corrupt last place to the set. Gives the responses less the masks that corrupt parties share."""
        S, row, Fs, mu, ops = w.S, w.row, b"".join(made[i][0][:64] for i in w.S), R.mu_of(R.H(w.pk, 64), b"", M), old and old.ops
        if more: op = w.fresh(48); S, Fs, ops = S + b(more), Fs + R.padded("nonce", w.kid + b(more) + lab + op, row.bw)[0], ops + op
        while True:
            salt = w.fresh(32); g = dict(zip(S, F.spin(w.kid, mu, S, Fs, salt, lab)))
            if all(g[i] == old.g[i] for i in same): break
        if keep_w:
            pad = {i: R.padded("nonce", w.kid + b(i) + lab + op, row.bw)[1] for i, op in zip(S, F.cut(ops, 48))}
            total = old.total - sum(X(old.g[i], pad[i]) for i in w.S) + sum(X(g[i], pad[i]) for i in S)
        else: total = sum(X(g[i], unpack(made[i][0][64:], row.bw)) for i in S)
        request = F.enc(S) + Fs + salt + pack(total % (1 << row.bw), row.bw)
        rep = {i: F.Reveal(w.P[i], keys[i], [copy.copy(made[i][1][0])], request, b"", M) for i in who}
        ops = ops or (F.xor(*[rep[i][0] for i in S]) if lab else b"".join(rep[i][0] for i in S))
        _, (_, _, ct, c) = F.challenge_of(w.kid, mu, lab, S, Fs, salt, pack(total % (1 << row.bw), row.bw), ops, row)
        bd = F.bind(row.bw, w.kid + mu + lab + request, ct)
        z = {i: F.below_q(F.Answer(w.P[i], keys[i], rep[i][1], ops)) for i in who if i not in w.C}
        mask = lambda i, j: F.mask_sign(i, j) * F.polys(G("mask", w.P[j].K[i] + w.kid + bd + F.both(i, j)), 5)
        return Obj(ops=ops, c=c, g=g, total=total, z={i: (z[i] - sum(mask(i, j) for j in w.C if j in S)) % Q for i in z})

def twice(seed, gated, S, corrupt, copied, M=b"second", **how):
    """All sign once. Then copies of the states in copied answer a second request on the same tokens."""
    w = World(seed, gated, S, corrupt); lab, made = w.commit(w.key); twins = {i: copy.copy(w.key[i]) for i in copied}
    one = w.session(w.key, lab, made, b"first", w.S)
    return w, made, one, w.session(twins, lab, made, M, copied, one, **how)
def share(seed, gated, S=(1, 2, 5), corrupt=(5,)):  # one copy of party 1
    w, _, one, two = twice(seed, gated, S, corrupt, (1,), same=(1,))
    got = divide(one.z[1] - two.z[1], (one.c - two.c) * int(w.lam[1]))
    return got is not None and bool((got == w.key[1].share % Q).all())
def nonce(seed, gated):  # one copy of party 1 gets another salt, and a sum that brings back the challenge
    w, made, one, two = twice(seed, gated, (1, 2, 5), (5,), (1,), b"first", keep_w=True)
    unit = np.eye(1, 256, dtype=np.int64)[0]; got = divide(one.z[1] - two.z[1], X(one.g[1], unit) - X(two.g[1], unit))
    return got is not None and bool((got == made[1][1][0].y1 % Q).all())
def wider(seed, gated):  # honest 1, 2 and 3 sign; a copy of 1 answers the old challenge for the set with corrupt 5 added, where its weight differs
    try: w, _, one, two = twice(seed, gated, (1, 2, 3), (5,), (1,), b"first", same=(1,), keep_w=True, more=5)
    except R.Abort as why: assert gated and str(why) == "refused"; return False  # a gated nonce serves only the set of its Commit
    got = divide(one.z[1] - two.z[1], one.c * int(w.lam[1] - F.lagrange(b(1, 2, 3, 5), 0)[0]))
    return got is not None and bool((got == w.key[1].share % Q).all())
def key(seed, gated, S, corrupt, copied):  # all honest signers of the session are copied
    w, _, one, two = twice(seed, gated, S, corrupt, copied, same=copied)
    got = divide(sum(one.z[i] - two.z[i] for i in copied), one.c - two.c)
    return got is not None and bool((centre((got + sum(int(w.lam[j]) * w.key[j].share % Q for j in corrupt)) % Q, Q) == w.s1()).all())
def renewed(seed, gated, again=False):  # a copy of party 1 commits on the same seed, for the next session or again on the request of the first Commit
    w = World(seed, gated, (1, 2, 5), (5,)); twin, s = copy.copy(w.key[1]), w.fresh()
    first = w.commit(w.key, {1: s})[1][1][1][0].y1; w.n -= again
    return bool((first != w.commit({1: twin}, {1: s})[1][1][1][0].y1).any())
def hint(seed):
    """An honest session beside two corrupt signers, with no copy. The adversary forms d. The judge tests d = c s2 + X^g y2 + r, with r the rounding of Enc."""
    w = World(seed, False, (1, 4, 5), (4, 5)); s, row, A = w.fresh(), w.row, R.ExpandA(R.rho())
    lab, made = w.commit(w.key, {1: s}); one = w.session(w.key, lab, made, b"first", w.S)
    own = R.Dec((unpack(made[1][0][64:], row.bw) - R.padded("nonce", w.kid + b(1) + one.ops[:48], row.bw)[1]) % (1 << row.bw), row.bw)
    u = (one.z[1] + sum(mul(one.c, int(w.lam[j]) * w.key[j].share % Q) for j in w.C)) % Q
    d = centre((X(one.g[1], own) - R.matvec(A, u) + mul(one.c, w.t)) % Q, Q)
    st = G("draw-nonce", s + w.P[1].K[1] + w.kid + w.key[1].life + F.u64(0)); st.read(48); R.Draw(st, row.uy1, 5); y2 = X(one.g[1], R.Draw(st, row.uy2, 6))
    cs2, step = mul(one.c, centre((w.t - R.matvec(A, w.s1())) % Q, Q)), Q // (2 << row.bw) + 2
    return R.size(d - cs2 - y2) <= step, R.size(d - y2) <= step, float(np.std(d - cs2))

good = []
def row(name, f, want):
    got = [sum(f(s, g) for s in range(SEEDS)) for g in (False, True)]
    good.append(got == want); print("%s | %d of %d | %d of %d" % (name, got[0], SEEDS, got[1], SEEDS), flush=True)
if __name__ == "__main__":
    print("play | plain | gated")
    for name, want in (("request and ctilde", 0), ("request alone", 0), ("ctilde alone", 0), ("neither", SEEDS)):
        F.bind = BIND[name]
        row("masks keyed on %s: a copy of 1 beside honest 2 answers a second request, and share 1 shows" % name, share, [want, want])
    for name, want in (("request and ctilde", 0), ("ctilde alone", SEEDS)):
        F.bind = BIND[name]
        row("masks keyed on %s: the same on the old challenge under another rotation (the gated form has none), and the nonce of 1 shows" % name, nonce, [want, 0])
        row("masks keyed on %s: the same on the old challenge for a larger set (a gated nonce refuses it), and share 1 shows" % name, wider, [want, 0])
    F.bind = BIND["request and ctilde"]
    row("all rules: a copy of 1 on a repeated seed draws a new nonce for the next session", renewed, [0, SEEDS])
    row("all rules: the same on the request of the first Commit", lambda s, g: renewed(s, g, True), [0, 0])
    row("all rules, no good signer: a copy of 1 beside corrupt 4 and 5, and s1 shows", lambda s, g: key(s, g, (1, 4, 5), (4, 5), (1,)), [SEEDS, SEEDS])
    row("all rules, no good signer: copies of 1 and 2 beside corrupt 5, and s1 shows", lambda s, g: key(s, g, (1, 2, 5), (5,), (1, 2)), [SEEDS, SEEDS])
    fit, without, dev = zip(*[hint(s) for s in range(SEEDS)]); width = 12.8 * sum(x * x for x in F.row_of(D).uy2) ** 0.5
    good.append(all(fit) and not any(without))
    print("all rules, plain, no copy: a session beside corrupt 4 and 5 shows c s2 under the second part of one nonce and the rounding in %d of %d (control, with c s2 left out: %d); deviation %.0f, width of the nonce %.0f"
          % (sum(fit), SEEDS, sum(without), np.mean(dev), width))
    print("all lines as expected" if all(good) else "FAIL: a line differs from what is expected")
    sys.exit(0 if all(good) else 1)
