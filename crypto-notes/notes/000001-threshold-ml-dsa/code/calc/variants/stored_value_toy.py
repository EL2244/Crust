"""The stored value on three helpers (proofs/stored-value.md, section 3): a one-process toy at full size.

Run: python3 stored_value_toy.py

Signers keep seeds, marks and records. The helpers' adder is an exact sum of indices, and links, tokens and verdicts are not
played. Streams, subkeys, corrections, staged openings and the locks over the field of q^11 elements are real. Each signature goes
to the ML-DSA-65 verifier of the package cryptography. Each attack runs with its rule dropped and with it kept. Bytes are counted from the sizes of the values that one signer sends.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _stored_value import *

rng = np.random.default_rng(2026)
P3, HOLD = "ABC", dict(D="AB", E1="AC", E2="BC")
COVER = dict(A=dict(D="AB", E1="C"), B=dict(D="AB", E2="C"), C=dict(E1="AC", E2="B"))
SHAPE = dict(xi=(5, 256), s=(5, 256), Ru=11, Rm=11, Re=11, K=(259, 11), M=(2, 11), sg=(256, 11), ta=11)
F = lambda k, rid, use, *n: mod_q(SHAPE[use], "F", k, rid, use, *n)
sub = lambda k, rid, a: hashed("F", k, rid, "V", a, n=32)
GV = lambda rid, a, j, J, sk: mod_q((6, 256), "G", "V", rid, a, j, J, sk)
Gu = lambda n, J, R: stream("G", "u", n, J, R).integers(0, 8, (5, 256))
Gm = lambda rid, a, J, R: stream("G", "m", rid, a, J, R).integers(-171, 171, (5, 256))
Ge = lambda rid, a, J, R: stream("G", "e", rid, a, J, R).integers(0, 16, (6, 256))
rnd = lambda X, k, b: ((sum((x << b) // Q for x in X) + 1) >> b) % k
LO, HI = 512 + 16 * BETA, Q - 512 - 16 * BETA


def test(key, w1, c, ps, pl):
    v = pl + w1 - 8 * G; e = centre(mul(c, key.t0 % Q))
    return (bool(pl.min() >= LO and pl.max() < HI), bool((((v + 432) // 16 + e > G2) | (-((429 - v) // 16) + e <= -G2)).sum() <= OMEGA),
            bool(ps.min() >= 128 + 8 * BETA and ps.max() < Q - 128 - 8 * BETA))


class Refused(Exception): pass


class Signer:
    def __init__(o, j, key, off=""):
        o.j, o.key, o.off, o.k, o.non, o.rec, o.mark = j, key, off, {J: rng.bytes(32) for J in P3}, {}, {}, {}
    def sum(o, rid, use, *n): return sum(F(o.k[J], rid, use, *n) for J in P3) % Q
    def join(o, rid, plan, omega, form):
        for a, n in plan:
            if n[0] == rid: o.non.setdefault(n, "free")
            elif o.non.get(n) != "free": raise Refused
            o.rec[rid, a] = dict(n=n, step=0, omega=omega[a], form=form)
    def name(o, a): return 0 if o.off == "label" else a      # the name of the attempt in a subkey
    def step1(o, rid, a, msg):
        r = o.rec[rid, a]
        if r["step"] or o.non[r["n"]] != "free": raise Refused
        for s in o.rec.values():
            if s["n"] == r["n"] and 0 < s["step"]: s["step"] = 9
        if r["form"] == "early": o.non[r["n"]] = "spent"
        r.update(step=1, msg=msg); return [F(o.k[J], rid, "Re", a) for J in P3]
    def fix(o, rid, a, Re):
        r = o.rec[rid, a]
        if r["step"] != 1: raise Refused
        w1 = (r["omega"] - sum(Ge(rid, a, J, R) for J, R in zip(P3, Re))) % 16; ct = challenge(message_rep(o.key.pk, r["msg"]), w1); c = sample_in_ball(ct)
        ps = (o.sum(r["n"][0], "xi", r["n"][1]) + 8 * mul(c, o.sum(rid, "s"))) % Q; sk = [sub(o.k[J], rid, o.name(a)) for J in P3]
        low = (2 * o.key.mul(ps) + sum(GV(rid, a, o.j, J, s) for J, s in zip(P3, sk))) % Q
        r.update(step=3 if r["form"] == "early" else 2, Re=Re, w1=w1, c=c, ps=ps, low=low, sk=sk)
    def step2(o, rid, a):
        r = o.rec[rid, a]
        if r["step"] not in (2, 3): raise Refused
        return r["low"]
    def early2(o, rid, a):
        """Step 2 of the early form: bits of psi_j once c is fixed. The signer reads the form from the record of the batch."""
        r = o.rec[rid, a]
        if r["step"] not in (2, 3) or (r["form"] != "early" and o.off != "form"): raise Refused
        return r["ps"]
    def step3(o, rid, a):
        r = o.rec[rid, a]
        if r["step"] not in (2, 3) and "closed" not in o.off: raise Refused
        if o.mark.get(r["n"], (rid, a)) != (rid, a) and "mark" not in o.off: raise Refused
        if o.off != "spend": o.non[r["n"]], o.mark[r["n"]] = "spent", (rid, a)
        r["step"] = 3; return r["sk"], r["ps"]
    def step4(o, rid, a, ps, pl):
        r = o.rec[rid, a]
        if r["step"] != 3: raise Refused
        r["step"] = 9
        if not all(test(o.key, r["w1"], r["c"], ps, pl)): raise Refused
        x = np.concatenate([packed(ps, pl), np.array(r["Re"])]); dl = mod_q((2, 11), "H", rid, a, r["msg"], np.array(r["Re"]), ps, pl); ch = ntt(r["c"]); out = []
        if o.off == "low": x[:256, 5:] = 0
        if o.off == "seeds": x[256:] = 0
        for J in P3:
            four = lambda use, *n: sum(F(o.k[I], rid, use, J, P, *n) for P in COVER[J] for I in HOLD[P]) % Q
            sg = four("sg"); t = (four("ta", a) + ch @ sg - inner(F(o.k[J], rid, "K"), x) - inner(F(o.k[J], rid, "M"), dl)) % Q
            out.append(((F(o.k[J], rid, "Rm", a) + t) % Q, (F(o.k[J], r["n"][0], "Ru", r["n"][1]) + 2 * t) % Q))
        return out, dl


class Helpers:
    def __init__(o, key, S, off=""):
        o.key, o.S, o.off, o.pair = key, S, off, {J: rng.bytes(32) for J in P3}
        o.s1 = dict(A=rng.integers(0, Q, (5, 256)), B=rng.integers(0, Q, (5, 256))); o.s1["C"] = (key.s1 - o.s1["A"] - o.s1["B"]) % Q
        o.v = {J: packed(8 * o.s1[J], -16 * ((J == "C") * key.t - key.mul(o.s1[J]))) for J in P3}
        if off == "low":
            for J in P3: o.v[J][:, 5:] = 0
    def St(o, J, rid, use, *n): return sum(F(s.k[J], rid, use, *n) for s in o.S) % Q
    def both(o, P, rid, use, *n): return sum(o.St(I, rid, use, *n) for I in HOLD[P]) % Q
    def nonce(o, n):
        xi = {J: o.St(J, n[0], "xi", n[1]) for J in P3}; u = {J: Gu(n, J, o.St(J, n[0], "Ru", n[1])) for J in P3}
        X = {J: xi[J] + Q * ((u[J] - xi[J]) % 8) for J in P3}; return xi, u, X, rnd(X.values(), 8, 16)
    def batch(o, rid, plan):
        K = {J: o.St(J, rid, "K") for J in P3}; key = o.key
        out = dict(s=(o.s1["A"] + o.s1["B"] - o.both("D", rid, "s") + o.s1["C"] - o.St("C", rid, "s")) % Q, M={J: o.St(J, rid, "M") for J in P3}, att={},
                   sg={J: sum(slotwise(K[J][:256], sum(o.v[I] for I in c) % Q) - o.both(P, rid, "sg", J, P) for P, c in COVER[J].items()) % Q for J in P3})
        for a, n in plan:
            xi, u, X, g = o.nonce(n); Re = {J: o.St(J, rid, "Re", a) for J in P3}; m = {J: Gm(rid, a, J, o.St(J, rid, "Rm", a)) for J in P3}
            m2 = {J: stream(o.pair[J], rid, a, "m2").integers(-9, 9, (6, 256)) for J in P3}; u2 = {J: stream(o.pair[J], rid, a, "u2").integers(0, 16, (6, 256)) for J in P3}
            X2 = {J: (16 * ((key.mul(X[J] // 8 - m[J] - (J == "C") * (2 * G * g + G)) + m2[J]) % Q) + u2[J] + (J == "C") * 8 * G) % (16 * Q) for J in P3}
            w1 = rnd(X2.values(), 16, 14); V = {J: (16 * m2[J] + u2[J] - 2 * key.mul(8 * m[J] + u[J])) % Q for J in P3}; Pg = (key.mul(2 * g + 1) + 8 * G) % Q
            assert all(((X2[J] - 2 * key.mul(xi[J]) - V[J] - (J == "C") * Pg) % Q == 0).all() for J in P3)      # the identity of section 2
            pad = lambda J: GV(rid, a, "all", J, Re[J]) if o.off == "early" else sum(GV(rid, a, s.j, J, sub(s.k[J], rid, s.name(a))) for s in o.S)
            x = {J: np.concatenate([packed(xi[J], X2[J] % Q), np.array([Re[J] * (I == J) for I in P3])]) for J in P3}
            for J in P3:
                if o.off == "low": x[J][:256, 5:] = 0
                if o.off == "seeds": x[J][256:] = 0
            out["att"][a] = dict(g=g, Pg=Pg, omega=(w1 + sum(Ge(rid, a, J, Re[J]) for J in P3)) % 16, V=(V["A"] + V["B"] - pad("A") - pad("B") + V["C"] - pad("C")) % Q,
                                 ta={J: sum(inner(K[J], sum(x[I] for I in c) % Q) - o.both(P, rid, "ta", J, P, a) for P, c in COVER[J].items()) % Q for J in P3},
                                 n=n, y=sum(X[J] // 8 - m[J] for J in P3) - 2 * G * g - G, U=sum(u.values()), N=(sum(X.values()) - Q * g + 4 * Q) % (8 * Q) - 4 * Q,
                                 trueV=sum(V.values()) % Q, seeds={J: o.St(J, rid, "Rm", a) for J in P3})
        for s in o.S: s.join(rid, plan, {a: out["att"][a]["omega"] for a, n in plan}, "early" if o.off == "early" else "late")
        return out


def start(key, S, B, rid, a, msg):
    """Steps 1 and the reply; returns the challenge and the coordinator's own terms of the response and of the low part."""
    at = B["att"][a]; Re = [sum(x) % Q for x in zip(*[s.step1(rid, a, msg) for s in S])]
    for s in S: s.fix(rid, a, Re)
    w1 = (at["omega"] - sum(Ge(rid, a, J, R) for J, R in zip(P3, Re))) % 16; ct = challenge(message_rep(key.pk, msg), w1); c = sample_in_ball(ct)
    own = 8 * mul(c, B["s"]) % Q
    return w1, ct, c, own, (2 * key.mul(own) + at["V"] + at["Pg"] - 16 * mul(c, key.t)) % Q
def finish(key, S, rid, a, c, own, pub, name):
    """Step 3: subkeys and five whole polynomials of the low part give the response, and then the sixth."""
    V = sum(GV(rid, name, s.j, J, k) for s in S for J, k in zip(P3, s.step3(rid, a)[0])) % Q
    low5 = sum(s.step2(rid, a)[:5] for s in S) % Q; ps = (solve(key.inv, (low5 - V[:5]) * pow(2, -1, Q) % Q) + own) % Q
    return ps, (2 * key.mul(ps - own) + V + pub) % Q
def unlock(S, B, rid, a, c, ps, pl):
    got = [s.step4(rid, a, ps, pl) for s in S]; dl = got[0][1]; out = []
    for i, J in enumerate(P3):
        k = (B["att"][a]["ta"][J] + ntt(c) @ B["sg"][J] + inner(B["M"][J], dl)) % Q
        out.append(((sum(g[0][i][0] for g in got) + k) % Q, (sum(g[0][i][1] for g in got) + 2 * k) % Q))
    return out
def world(T, off=""):
    key = Key(rng); S = [Signer(j, key, off) for j in range(T)]; return key, S, Helpers(key, S, off)


def sign_many(T, nsig, stages, k):
    key, S, H = world(T); ver = MLDSA65PublicKey.from_public_bytes(key.pk); z_ = dict.fromkeys("att non bits rounds stock".split(), 0); free, queue, b = [], [], 0
    for i in range(nsig):
        msg = b"m%d" % i
        while True:
            if not queue:
                b += 1; rid = b"batch%d" % b; names = (free + [(rid, n) for n in range(3)])[:3]; plan = [(a, names[a % 3]) for a in range(9)]
                B = H.batch(rid, plan); queue = list(plan); free = list(names)
            a, n = queue.pop(0)
            if n not in free: continue
            z_["att"] += 1; w1, ct, c, own, pub = start(key, S, B, rid, a, msg)
            go, have, r = staged(lambda bb: [s.step2(rid, a) >> (23 - bb) for s in S], T, pub, LO, HI, stages, k)
            z_["bits"] += 33 * 23 + have.sum(); z_["rounds"] += 1 + r
            if not go: continue
            free.remove(n); z_["non"] += 1; z_["bits"] += 768 + (23 - have[:5]).sum(); z_["rounds"] += 1
            ps, pl = finish(key, S, rid, a, c, own, pub, a)
            if not all(test(key, w1, c, ps, pl)): continue
            seeds = unlock(S, B, rid, a, c, ps, pl); z_["bits"] += 66 * 23; z_["rounds"] += 1
            num = ps + B["att"][a]["g"] - sum(Gu(n, J, s[1]) for J, s in zip(P3, seeds)); assert (num % 8 == 0).all()
            z = num // 8 - G - sum(Gm(rid, a, J, s[0]) for J, s in zip(P3, seeds)); h = high_bits((key.mul(z) - mul(c, key.t1 << D)) % Q) != w1
            ver.verify(sig_encode(ct, z, h), msg); z_["stock"] += key.stock(B["att"][a]["y"], w1, c, z, h); break
    print(f"T = {T}, stages {stages}: {nsig} verified, {z_['stock']} stock passes on the same nonce; attempts {z_['att'] / nsig:.2f}, nonces spent {z_['non'] / nsig:.2f}, "
          f"sent {z_['bits'] / 8e3 / nsig:.1f} kB, rounds {z_['rounds'] / nsig:.1f}", flush=True)


def sign_early(T, nsig):
    """The early form with whole responses: V opens with the high bits, and each attempt has a nonce of its own."""
    key, S, H = world(T, "early"); ver = MLDSA65PublicKey.from_public_bytes(key.pk); att = stock = bits = 0
    for i in range(nsig):
        msg = b"e%d" % i
        while True:
            att += 1; rid = b"e%d" % att; n = (rid, 0); B = H.batch(rid, [(0, n)]); w1, ct, c, own, pub = start(key, S, B, rid, 0, msg)
            ps = (own + sum(s.early2(rid, 0) for s in S)) % Q; pl = (2 * key.mul(ps - own) + pub + sum(GV(rid, 0, "all", J, R) for J, R in zip(P3, S[0].rec[rid, 0]["Re"]))) % Q
            bits += (33 + ps.size) * 23
            if not all(test(key, w1, c, ps, pl)): continue
            seeds = unlock(S, B, rid, 0, c, ps, pl); bits += 66 * 23; z = (ps + B["att"][0]["g"] - sum(Gu(n, J, s[1]) for J, s in zip(P3, seeds))) // 8 - G - sum(Gm(rid, 0, J, s[0]) for J, s in zip(P3, seeds))
            h = high_bits((key.mul(z) - mul(c, key.t1 << D)) % Q) != w1; ver.verify(sig_encode(ct, z, h), msg); stock += key.stock(B["att"][0]["y"], w1, c, z, h); break
    print(f"T = {T}, early form, responses whole: {nsig} verified, {stock} stock passes on the same nonce; attempts {att / nsig:.2f}, sent {bits / 8e3 / nsig:.1f} kB", flush=True)
def late_keys(off, runs):
    """Take the low part of one attempt, run a second attempt on the same nonce, and then ask the closed one for its subkeys."""
    won = 0
    for _ in range(runs):
        key, S, H = world(3, off); rid = b"c"; B = H.batch(rid, [(0, (rid, 0)), (1, (rid, 0))])
        _, _, c0, own0, _ = start(key, S, B, rid, 0, b"x"); low = sum(s.step2(rid, 0)[:5] for s in S); _, _, c1, own1, pub = start(key, S, B, rid, 1, b"x"); p1 = finish(key, S, rid, 1, c1, own1, pub, 1)[0]
        try: V = sum(GV(rid, 0, s.j, J, k) for s in S for J, k in zip(P3, s.step3(rid, 0)[0])) % Q
        except Refused: continue
        p0 = (solve(key.inv, (low - V[:5]) * pow(2, -1, Q) % Q) + own0) % Q; won += bool((centre(intt(ntt(p0 - p1) * inverse(ntt(8 * (c0 - c1))) % Q)) == key.s1).all())
    return won
def two_on_one(off, runs, other=False):
    """Two attempts on one nonce: ask for the subkeys of the first and then run the second. With other, ask only for those of an attempt on another nonce, and try them on both."""
    won = 0
    for _ in range(runs):
        key, S, H = world(3, off); rid = b"r"; B = H.batch(rid, [(0, (rid, 0)), (1, (rid, 0)), (2, (rid, 1))]); got = []
        try:
            if other:
                start(key, S, B, rid, 2, b"x"); ks = [s.step3(rid, 2)[0] for s in S]
            for a in (0, 1):
                w1, ct, c, own, pub = start(key, S, B, rid, a, b"x")
                if other:
                    V = sum(GV(rid, a, s.j, J, k) for s, x in zip(S, ks) for J, k in zip(P3, x)) % Q
                    got.append((c, (solve(key.inv, (sum(s.step2(rid, a)[:5] for s in S) - V[:5]) * pow(2, -1, Q) % Q) + own) % Q))
                else: got.append((c, finish(key, S, rid, a, c, own, pub, a)[0]))
            d = ntt(8 * (got[0][0] - got[1][0])); won += bool((centre(intt(ntt(got[0][1] - got[1][1]) * inverse(d) % Q)) == key.s1).all())
        except Refused: pass
    return won
def lies(off, runs):
    """After a true view that fails, report a low part that passes, or start from a false seed of the high bits."""
    key, S, H = world(3, off); opened = [0, 0]; n = [0, 0]; b = 0
    while min(n) < runs:
        b += 1; rid = b"l%d" % b; B = H.batch(rid, [(0, (rid, 0)), (1, (rid, 1))]); w1, ct, c, own, pub = start(key, S, B, rid, 0, b"x"); ps, pl = finish(key, S, rid, 0, c, own, pub, 0); t = test(key, w1, c, ps, pl)
        fake = np.clip(pl, 40000, Q - 40000)
        if t[2] and not t[0] and n[0] < runs and all(test(key, w1, c, ps, fake)):
            n[0] += 1; opened[0] += all((s[0] == B["att"][0]["seeds"][J]).all() for J, s in zip(P3, unlock(S, B, rid, 0, c, ps, fake)))
        if n[1] < runs:
            Re = [sum(x) % Q for x in zip(*[s.step1(rid, 1, b"x") for s in S])]; Re[0] = (Re[0] + 1) % Q
            for s in S: s.fix(rid, 1, Re)
            r = S[0].rec[rid, 1]; c = r["c"]; own = 8 * mul(c, B["s"]) % Q; pub = (2 * key.mul(own) + B["att"][1]["V"] + B["att"][1]["Pg"] - 16 * mul(c, key.t)) % Q
            ps, pl = finish(key, S, rid, 1, c, own, pub, 1)
            if all(test(key, r["w1"], c, ps, pl)):
                n[1] += 1; opened[1] += all((s[0] == B["att"][1]["seeds"][J]).all() for J, s in zip(P3, unlock(S, B, rid, 1, c, ps, pl)))
    return opened
def wraps(runs):
    """A response whose refused coefficient may have wrapped. With the low digit U inside V nothing is left over; with it outside, 2AU is.
    No hand-off without the digit runs here: V + 2AU is taken from the helpers' values and set beside the response and the low part of a true run."""
    key, S, H = world(3); seen = told = left = wrapped = b = 0
    while wrapped < runs:
        b += 1; rid = b"w%d" % b; B = H.batch(rid, [(0, (rid, 0))]); at = B["att"][0]; w1, ct, c, own, pub = start(key, S, B, rid, 0, b"x"); ps, pl = finish(key, S, rid, 0, c, own, pub, 0)
        low = (sum(s.step2(rid, 0) for s in S) + pub) % Q; rest = lambda V: (low - 2 * key.mul(ps) + 16 * mul(c, key.t) - at["Pg"] - V) % Q
        bad = np.argwhere((ps < 128 + 8 * BETA) | (ps >= Q - 128 - 8 * BETA))
        if len(bad) != 1: continue
        i = tuple(bad[0]); seen += 1; true = int((at["N"] + 8 * centre(mul(c, key.s1)) - ps)[i] // Q); wrapped += true != 0; left += bool(rest(at["trueV"]).any())
        U = centre(solve(key.inv, -rest((at["trueV"] + 2 * key.mul(at["U"])) % Q)[:5] * pow(2, -1, Q) % Q)); told += (-(ps + at["g"] - U)[i] - true) % 8 == 0
    return seen, wrapped, left, told


if __name__ == "__main__":
    sign_many(3, 60, (4, 16), 2.0); sign_many(3, 60, (3, 6, 18), 2.5); sign_many(17, 40, (6, 18), 2.5); sign_many(17, 40, (4, 7, 18), 2.5); sign_early(3, 30)
    print("subkeys with the nonce left free: the key in %d of 10 runs; with the rule kept %d of 10" % (two_on_one("spend", 10), two_on_one("", 10)))
    print("subkeys from a closed attempt, with no test of the mark: the key in %d of 10 runs; with closing kept %d of 10; with the test of the mark kept %d of 10" % tuple(late_keys(x, 10) for x in ("closed, mark", "mark", "closed")))
    print("subkeys that do not name the attempt: the key in %d of 10 runs; with the rule kept %d of 10" % (two_on_one("label", 10, True), two_on_one("", 10, True)))
    print("a false low part, a false seed of the high bits: seeds opened %s times of 20 each; with the low part outside the lock %s; with the seeds outside %s" % tuple(lies(x, 20) for x in ("", "low", "seeds")))
    print("one refused coefficient of the response, %d cases, %d wrapped: the four values leave a remainder %d times; with no digit in V the wrap is told %d times" % wraps(8))
