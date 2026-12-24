"""Attacks on near forms of the signers in proofs/stored-value.md (Table 1 and section 5), at full size, on the two toys as libraries.

Run: python3 stored_value_attacks.py

Streams, subkeys, corrections, records, marks and locks are real. The adder, the batch on packed helpers and key generation are
ideal. Approvals, links, tokens, verdicts, labels and MACs are not played, and the parties of the toy on three helpers do not test
the plan of an early batch. Each move runs with its rule dropped and with it kept, and the last one with a signer copied and not
copied. A move wins if it computes s1 of the key.
"""
import copy

import stored_value_packed_toy as pk
from stored_value_toy import *


def fmul_matrix(k):
    """11 by 11 matrix of x -> k x in F_q[X]/(X^11 - 2): column i is k X^i."""
    out = np.zeros((11, 11), dtype=np.int64)
    for i in range(11):
        e = np.zeros(11, dtype=np.int64); e[i] = 1
        out[:, i] = fold(np.outer(k, e) % Q)
    return out
def solve_mod(M, y):
    M = np.concatenate([M % Q, y[:, None] % Q], axis=1); n = M.shape[1] - 1; r = 0
    for c in range(n):
        p = np.nonzero(M[r:, c])[0]
        if not len(p): return None
        p = p[0] + r; M[[r, p]] = M[[p, r]]; M[r, c:] = M[r, c:] * pow(int(M[r, c]), -1, Q) % Q
        M[r + 1:, c:] = (M[r + 1:, c:] - M[r + 1:, c, None] * M[r, c:]) % Q; r += 1
    x = np.zeros(n, dtype=np.int64)
    for c in range(n - 1, -1, -1):
        x[c] = (M[c, n] - int((M[c, c + 1:n] * x[c + 1:] % Q).sum() % Q)) % Q
    return x
def gives_key(key, got):
    """s1 from two responses on one nonce, each with its challenge, against the true key."""
    (c0, p0), (c1, p1) = got
    return bool((centre(intt(ntt(p0 - p1) * inverse(ntt(8 * (c0 - c1))) % Q)) == key.s1).all())
def world_of(cls, off=""):
    key = Key(rng); S = [cls(j, key, off) for j in range(3)]; return key, S, Helpers(key, S, off)

class NoThree(Signer):
    """Step 4 does not ask for step 3, so no mark is set."""
    def step4(o, rid, a, ps, pl):
        if o.rec[rid, a]["step"] == 2: o.rec[rid, a]["step"] = 3
        return super().step4(rid, a, ps, pl)
def four_without_three(cls):
    """The locks are sent on an attempt whose nonce is not spent. One helper (D) is corrupt and knows the locks of A and B. No signer is corrupt.
    Each answer is a release on a message of its own, for a constant view that passes the test."""
    key, S, H = world_of(cls); rows, ys, asked = [], [], 0
    for b in range(2):
        rid = b"f%d" % b; B = H.batch(rid, [(a, (rid, 0)) for a in range(32)]); K = {J: H.St(J, rid, "K") for J in "AB"}; got = []
        MK = {J: np.array([fmul_matrix(K[J][n])[:, :5] for n in range(256)]) for J in "AB"}      # slot, coordinate, polynomial
        for a in range(32):
            w1, ct, c, own, pub = start(key, S, B, rid, a, b"m%d" % asked); low = (sum(s.step2(rid, a) for s in S) + pub) % Q
            ps, pl = np.full((5, 256), Q // 2), np.full((6, 256), 8 * G)
            try: seeds = unlock(S, B, rid, a, c, ps, pl)
            except Refused: return None
            asked += 1; one = {}
            for i, J in enumerate("AB"):
                kap = (seeds[i][0] - H.St(J, rid, "Rm", a)) % Q
                one[J] = (kap - inner(K[J][:256], packed(0 * ps, (low - pl) % Q)) + inner(K[J][:256], packed(ps, 0 * pl))) % Q      # <K, (psi, 0)>
            got.append((ntt(c), one))
        for ch, one in got[1:]:
            d = 8 * (ch - got[0][0]) % Q
            for J in "AB":
                rows.append((MK[J] * d[:, None, None] % Q).transpose(1, 0, 2).reshape(11, 1280)); ys.append((one[J] - got[0][1][J]) % Q)
    x = solve_mod(np.concatenate(rows), np.concatenate(ys))
    return asked, x is not None and bool((centre(intt(x.reshape(256, 5).T)) == key.s1).all())

def piece_of_V(H, J, rid, a, n):
    """V_J of attempt a on the nonce n, as both holders of J form it."""
    m2, u2 = stream(H.pair[J], rid, a, "m2").integers(-9, 9, (6, 256)), stream(H.pair[J], rid, a, "u2").integers(0, 16, (6, 256))
    return (16 * m2 + u2 - 2 * H.key.mul(8 * Gm(rid, a, J, H.St(J, rid, "Rm", a)) + Gu(n, J, H.St(J, n[0], "Ru", n[1])))) % Q
def early_deal(H, rid, plan):
    """The row of D in the early form, after its test on the plan: no named nonce, and no place twice."""
    if any(n[0] != rid for a, n in plan) or len({n for a, n in plan}) < len(plan): raise Refused
    return {a: sum(piece_of_V(H, J, rid, a, n) - GV(rid, a, "all", J, H.St(J, rid, "Re", a)) for J in "AB") % Q for a, n in plan}
def form_outside_rid(runs, inside):
    """E2 is corrupt. D keeps nothing and answers one request in the late form and in the early form. The plan has one attempt on a new
    nonce, which both forms admit. V opens there with no step 3. A later batch names the nonce, and step 3 gives the second response."""
    won = 0
    for _ in range(runs):
        key, S, H = world(3); rid = b"x"; n = (rid, 0); B = H.batch(rid, [(0, n)])
        rid2 = rid + b"early" if inside else rid; early = early_deal(H, rid2, [(0, (rid2, 0))])[0]      # the name that D forms for the early request
        w1, ct, c, own, pub = start(key, S, B, rid, 0, b"x"); R = S[0].rec[rid, 0]["Re"]      # the seeds that step 1 opened
        V = (early + GV(rid2, 0, "all", "A", R[0]) + GV(rid2, 0, "all", "B", R[1]) + piece_of_V(H, "C", rid, 0, n)) % Q      # E2 holds piece C
        low = (sum(s.step2(rid, 0) for s in S) + pub) % Q
        ps = solve(key.inv, ((low + 16 * mul(c, key.t) - B["att"][0]["Pg"] - V) % Q)[:5] * pow(2, -1, Q) % Q); free = all(s.non[n] == "free" for s in S)
        B2 = H.batch(b"later", [(0, n)]); w1, ct, c2, own, pub = start(key, S, B2, b"later", 0, b"x")
        won += free and gives_key(key, [(c, ps), (c2, finish(key, S, b"later", 0, c2, own, pub, 0)[0])])
    return won

class NoMark(Signer):
    """Step 1 of the early form leaves the nonce free."""
    def step1(o, rid, a, msg):
        out = super().step1(rid, a, msg); o.non[o.rec[rid, a]["n"]] = "free"; return out
def early_reuse(runs, cls):
    """The early form with two attempts on one nonce. Only shares of 2 A psi are taken."""
    won = 0
    for _ in range(runs):
        key, S, H = world_of(cls, "early"); rid = b"y"; plan = [(0, (rid, 0)), (1, (rid, 0))]; B = H.batch(rid, plan); got = []
        try:
            for a, n in plan:
                w1, ct, c, own, pub = start(key, S, B, rid, a, b"x"); sent = [2 * key.mul(s.early2(rid, a))[:5] % Q for s in S]
                got.append((c, (solve(key.inv, sum(sent) * pow(2, -1, Q) % Q) + own) % Q))
            won += gives_key(key, got)
        except Refused: pass
    return won

class Local(Signer):
    """Marks kept under the batch of the attempt, in place of the batch that made the nonce. Steps 1 and 3 test them there."""
    def step1(o, rid, a, msg):
        r = o.rec[rid, a]; k = (rid, r["n"][1])
        if r["step"] or o.non.get(k, "free") != "free": raise Refused
        for s in o.rec.values():
            if s["n"] == r["n"] and 0 < s["step"]: s["step"] = 9
        r.update(step=1, msg=msg); return [F(o.k[J], rid, "Re", a) for J in P3]
    def step3(o, rid, a):
        r = o.rec[rid, a]; k = (rid, r["n"][1])
        if r["step"] not in (2, 3) or (r["step"] == 2 and o.non.get(k, "free") != "free"): raise Refused
        o.non[k] = "spent"; r["step"] = 3; return r["sk"], r["ps"]
def run(cls):
    key, S, H = world_of(cls); n = (b"old", 0)
    B1 = H.batch(b"old", [(0, n)]); B2 = H.batch(b"new", [(0, n)]); got = []
    try:
        for rid, B in ((b"old", B1), (b"new", B2)):
            w1, ct, c, own, pub = start(key, S, B, rid, 0, b"x"); got.append((c, finish(key, S, rid, 0, c, own, pub, 0)[0]))
    except Refused: return False
    return gives_key(key, got)

class Round2:
    """Round 2 of signer j on packed helpers. Fix takes the reply of round 1 once and writes the record, and a request for bits reads the record."""
    def __init__(o, w, a, j, d1, msg, off): o.w, o.a, o.j, o.d1, o.msg, o.off, o.rec = w, a, j, d1, msg, off, None
    def form(o, Es):
        w, k = o.w, o.w.key; c = sample_in_ball(challenge(message_rep(k.pk, o.msg), (-o.a["D"] - pk.digits(Es)) % 16))
        return (o.a["sh"]["xi"][o.j] + 8 * mul(c, w.s[o.j]) + w.mask(hashed(o.d1, Es), (5, 256))[o.j]) % Q
    def fix(o, Es):
        if o.rec is not None and o.off != "once": raise Refused
        o.rec = o.form(Es)
    def bits(o, Es):
        if o.rec is None: raise Refused
        return 2 * o.w.key.mul(o.form(Es) if o.off == "record" else o.rec) % Q
def two_replies(runs, off):
    """Packed helpers: the coordinator gives two replies of round 1, and names each again in its request for all bits of 2 A psi_j."""
    w = pk.World(3); k = w.key; won = refused = 0
    for r in range(runs):
        a = w.group(r)[0]; got = []; d1 = hashed(r, b"x"); E = (sum(e + p for e, p in zip(a["sh"]["E"], w.mask(d1, (28, 11)))) + a["co"]["E"]) % Q
        S = [Round2(w, a, j, d1, b"x", off) for j in range(3)]
        for Es in (E, E ^ 1):
            try:
                for s in S: s.fix(Es)
            except Refused: refused += 1
            c = sample_in_ball(challenge(message_rep(k.pk, b"x"), (-a["D"] - pk.digits(Es)) % 16))
            got.append((c, solve(k.inv, sum(s.bits(Es)[:5] for s in S) * pow(2, -1, Q) % Q)))
        won += gives_key(k, got)
    return won, refused

def form_from_coordinator(runs, keep):
    """Late batch. The signer takes step 1 in the late form, and is then asked for step 2 of the early form (bits of psi_j once c is fixed)."""
    won = 0
    for _ in range(runs):
        key, S, H = world(3, "" if keep else "form"); rid = b"z"; B = H.batch(rid, [(0, (rid, 0)), (1, (rid, 0))]); got = []
        try:
            for a in (0, 1):
                w1, ct, c, own, pub = start(key, S, B, rid, a, b"x")
                got.append((c, (own + sum(s.early2(rid, a) for s in S)) % Q))
            free = all(s.non[rid, 0] == "free" for s in S)
            won += free and gives_key(key, got)
        except Refused: pass
    return won


def copied(runs, twin):
    """All rules are kept. Two of three signers are corrupt, and the memory of the third is copied after the batch. Each copy takes step 3 on the nonce."""
    won = 0
    for _ in range(runs):
        key, S, H = world(3); rid = b"k"; B = H.batch(rid, [(0, (rid, 0)), (1, (rid, 0))]); got = []
        again = copy.deepcopy(S[:2]) + [copy.deepcopy(S[2]) if twin else S[2]]
        try:
            for a, side in ((0, S), (1, again)):
                w1, ct, c, own, pub = start(key, side, B, rid, a, b"x"); got.append((c, finish(key, side, rid, a, c, own, pub, a)[0]))
            won += gives_key(key, got)
        except Refused: pass
    return won


if __name__ == "__main__":
    print("the form outside rid, the dealer answers twice: the key in %d of 10, with V open on a free nonce; with the form in rid %d of 10" % (form_outside_rid(10, False), form_outside_rid(10, True)), flush=True)
    print("early form, a nonce serves twice: the key in %d of 10; with the mark %d of 10" % (early_reuse(10, NoMark), early_reuse(10, Signer)), flush=True)
    print("marks under the batch of the attempt: the key in %d of 10; under the batch that made the nonce %d of 10" % (sum(run(Local) for _ in range(10)), sum(run(Signer) for _ in range(10))), flush=True)
    print("locks with no step 3 (answers, key found):", [four_without_three(NoThree) for _ in range(2)], "; with the rule kept the first request is", "refused" if four_without_three(Signer) is None else "answered", flush=True)
    print("packed helpers, round 2 on two replies of round 1 (keys, second replies refused, of 10): c fixed again %s; the reply read from the request %s; both rules kept %s"
          % (two_replies(10, "once"), two_replies(10, "record"), two_replies(10, "")), flush=True)
    print("the form of a step read from the coordinator: the key in %d of 10, with the nonce still free; read from rid %d of 10" % (form_from_coordinator(10, False), form_from_coordinator(10, True)), flush=True)

    print("a copied signer, under all rules: the key in %d of 10; with no copy %d of 10" % (copied(10, True), copied(10, False)))
