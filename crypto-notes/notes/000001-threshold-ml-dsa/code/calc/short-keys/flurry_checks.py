#!/usr/bin/env python3
"""Flurry with one rule dropped: plays on rows of specs/flurry.md, section 8, and on remarks in proofs/flurry.md, section 4.

Run: python3 flurry_checks.py   (about two minutes; it imports the references in specs/reference)

Honest parties run the steps of specs/reference/flurry.py at full size. A play names one rule, which their steps then skip.
T - 1 places are corrupt (none in the plays on unequal pair keys), the coordinator lies, and applications approve each gift and each message but the target.
A play reads messages, ledgers, which are public, the keys of corrupt places and, in a replay, the disk of a party for another list. Only the judge reads honest shares.
G is SHAKE256 on the label and the input in place of cSHAKE256, for speed. Pair keys are drawn directly, but for the plays on Pair and Join.
Plays on the budget run at 3 of 5 with B = 6,000 in place of the row's, and hosts set no cap on open nonces. They work if the sum of |c|^2 / k of Lemma 3
passes B at a root, over sessions whose responses add up to c s1 plus nonces. The first three run until all ledgers refuse, and the others stop at 1.5 B.
Plays on the key work if the reference's ML-DSA verifier takes a signature on the target.
Two plays change more than the rule, also in their controls: one lowers the peak to 300, so that the peak test fails often, and one gives party 1 another build.
"""
import contextlib, copy, hashlib, importlib, itertools, random, struct, sys
from fractions import Fraction
from math import lcm, prod
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R, F = importlib.import_module("nilas"), importlib.import_module("flurry")


class Stream:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n
        return s.buf[s.at - n:s.at]


G = R.G = F.G = lambda label, x: Stream(bytes([len(label)]) + label.encode() + x)
Q, b, ROWS, SMALL, TARGET, TERMS = R.Q, F.b, F.ROWS, 6000, b"a message that nobody approves", struct.pack("<QQB", 1, 900, 0)
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
def weight(nodes, m, x): return prod(Fraction(x - n, m - n) for n in nodes if n != m)  # of the value at m in the value at x
def added(parts): parts = list(parts); return None if any(p is None for p in parts) else sum(parts) % Q
def times(f, v): return (v.astype(object) * (f.numerator * pow(f.denominator, -1, Q) % Q) % Q).astype(np.int64)


@contextlib.contextmanager
def changed(module, **names):
    old = {n: vars(module).get(n) for n in names}
    vars(module).update(names)
    try: yield
    finally:
        for n, v in old.items(): vars(module).pop(n) if v is None else vars(module).update({n: v})


class World:
    """A list, its parties and one key. The methods reveal, answer, enter and take are honest steps, less the rule that drop names."""

    def __init__(w, T, N, C, drop=None, D=None, budget=None, seed=1, pairing=None, peak=640, stop=1.5):
        w.rng, w.T, w.C, w.drop, w.approved, w.refused, w.leak, w.count = random.Random(seed), T, tuple(C), drop, set(), set(), np.zeros(128), 0
        F.ROWS, F.PEAK, w.stop, w.binders = [R.Obj(**vars(r) | dict(B=budget or r.B)) for r in ROWS], peak, stop, {}
        every, sk = range(1, N + 1), [R.KeyGen_internal(w.fresh(32)) for _ in range(N)]
        raw = bytes([65, T, N]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk)
        if pairing:
            pairing(w, raw, sk)
        else:
            pair, w.lst = {(i, j): w.fresh(32) for i in every for j in every if i <= j}, F.make_list(raw, w.fresh())
            w.P = {i: R.Obj(sk=sk[i - 1], lst=w.lst, i=i, epoch=1, count=0, K={j: pair[min(i, j), max(i, j)] for j in every}) for i in every}
        w.make(b(*(D or every)))

    def fresh(w, n=64): return w.rng.randbytes(n)
    def step(w, f, *args, **rules):
        try:
            with changed(F, **rules): return f(*args)
        except R.Abort as why: w.refused.add(str(why))

    def make(w, D):
        lst, salt, (offers, held) = w.lst, w.fresh(32), zip(*[F.Offer(w.P[i], w.fresh()) for i in D])
        w.D, w.F, w.row = D, b"".join(o[:64] for o in offers), F.row_of(D)
        w.kid = F.key_id(lst, D, w.F, salt, TERMS)
        a = F.turn(w.kid, D)
        total = R.pack(sum(R.X(x, F.below_q(o[64:4480])) for x, o in zip(a, offers)) % Q, 23)
        replies, opened = zip(*[F.Open(w.P[i], h, F.enc(D) + w.F + salt + total + lst.lid + TERMS) for i, h in zip(D, held)])
        ops = b"".join(r[:48] for r in replies)
        w.pk = F.public_key(lst, D, w.kid, w.F, ops, total)
        w.dealt = dealt = [dict(zip([n for n in lst.all if n not in F.free(j, lst)], F.cut(o[4480:], 3680))) for j, o in zip(D, offers)]
        w.e = {i: R.pack((np.zeros((5, 256), np.int64) + sum(R.X(x, F.below_q(d[i])) for x, d in zip(a, dealt) if i in d)) % Q, 23) for i in lst.all}
        rules = dict(start=lambda B, nu: B << 32) if w.drop == "start" else {}
        done = {i: w.step(F.Finish, w.P[i], o, ops + F.to(i, D, [r[48:] for r in replies]) + w.e[i], w.fresh(32), **rules) for i, o in zip(D, opened)}
        w.key, w.keep = {i: d[1] for i, d in done.items() if d}, {i: d[0][3309:] for i, d in done.items() if d}
        w.theirs = {c: F.form_share(w.P[c], D, w.F, w.kid, w.e[c]) for c in w.C}  # corrupt places hold shares, makers or not
        if len(w.key) >= w.T: w.s1 = R.centre(sum(times(weight(list(w.key)[:w.T], i, 0), w.key[i].share) for i in list(w.key)[:w.T]), Q)  # for the judge

    def rate(w): return dict(nu=lambda S, lst: len(w.D) - w.T + 1) if w.drop == "rate" else {}
    def bind(w, bw, rq, ctilde):  # the sum is the last field of rq
        return G("bind", b(bw) + {"request": b"", "sum": rq[:-192 * bw]}.get(w.drop, rq) + ctilde * (w.drop != "ctilde")).read(64)
    def reveal(w, i, key, nonce, request, M):
        rules = w.rate()
        if w.drop == "within": rules["inside"] = lambda S, D, lst: len(S) >= lst.T and R.rises(S, lst.N)
        if w.drop == "size": rules["inside"] = lambda S, D, lst: R.rises(S, lst.N) and set(S) <= set(D)
        if w.drop == "binds": rules["take"] = lambda state: copy.copy(state[0])
        if w.drop == "covers": rules["reserve"] = lambda nu: -(-(49 << 32) // nu ** 2)
        w.approved.add(M)
        out = w.step(F.Reveal, w.P[i], key, nonce, request, b"", M, **rules)
        if out: w.binders.setdefault((request, M), set()).add(i)  # for the judge
        if out and w.drop == "paid": key.ledger, out[1][0].res = key.ledger + out[1][0].res, 0
        return out
    def answer(w, i, key, bound, ops, tries=16):
        rules = w.rate() | dict(bind=w.bind) | (dict(take=lambda state: state[0]) if w.drop == "taken" else {})
        held = bound[:]
        with changed(R, TRIES=tries): out = w.step(F.Answer, w.P[i], key, bound, ops, **rules)
        if out is None and w.drop == "before": bound[:] = held  # the nonce is taken only with a response
        return out
    def enter(w, i):
        inv, key = F.Enter(w.P[i], F.enc(w.D) + w.kid + w.pk + TERMS + w.F + w.e[i] + w.keep[i] + w.fresh(32), w.fresh())
        if w.drop == "zero": key.ledger = key.ledger + F.start(w.row.B, F.nu(w.D, w.lst))
        return inv, key
    def take(w, i, key, inv, gifts):
        rules = dict(DROP=2) if w.drop == "T - 1" else dict(sorted=lambda x, reverse=False: sorted(x)) if w.drop == "largest" else {}
        w.step(F.Take, w.P[i], key, inv + b"".join(b(j) + F.u64(x) + t for j, x, t in sorted(gifts)), **rules)

    # ---- the coordinator and the corrupt places ----
    def give(w, j, key, i, inv, x): return j, x, F.Give(w.P[j], key, b(i) + inv + F.u64(x))
    def false_gifts(w, i, inv, x=1 << 55): return [(c, x, F.gift(w.P[c].K[i], w.kid, c, i, inv, x)) for c in w.C]
    def tokens(w, S, keys=None):
        """A commitment for each place. A corrupt place commits to the nonce zero."""
        out = {}
        for i in S:
            if i in w.C:
                cm, pad = R.padded("nonce", w.kid + b(i) + (op := w.fresh(48)), w.row.bw)
                out[i] = R.Obj(cm=cm, body=pad, op=op, pad=pad)
            else:
                made, nonce = F.Commit(w.P[i], (keys or w.key)[i], w.fresh())
                out[i] = R.Obj(cm=made[:64], body=R.unpack(made[64:], w.row.bw), nonce=nonce)
        return out
    def request(w, S, tk, M=b"m", salt=None, total=None):
        z = R.Obj(S=b(*S), tk=tk, M=M, salt=salt or w.fresh(32), F=b"".join(tk[i].cm for i in S), mu=R.mu_of(R.H(w.pk, 64), b"", M), bound={})
        z.g = dict(zip(S, F.spin(w.kid, z.mu, z.S, z.F, z.salt, b"")))
        z.total = R.pack((sum(R.X(z.g[i], tk[i].body) for i in S) if total is None else total(z)) % (1 << w.row.bw), w.row.bw)
        z.sent = F.enc(z.S) + z.F + z.salt + z.total
        return z
    def open(w, z, who, keys=None):
        for i in who:
            if not (out := w.reveal(i, (keys or w.key)[i], z.tk[i].nonce, z.sent, z.M)): return False
            z.tk[i].op, z.bound[i] = out
            z.tk[i].pad = R.padded("nonce", w.kid + b(i) + out[0], w.row.bw)[1]
        return True
    def challenge(w, z, tries=16):
        with changed(R, TRIES=tries): return F.challenge_of(w.kid, z.mu, b"", z.S, z.F, z.salt, z.total, b"".join(z.tk[i].op for i in z.S), w.row)[1]
    def response(w, z, i, keys=None, tries=16):
        """The response of i, less the masks that corrupt signers share with it and less what the corrupt shares give of its share."""
        if (out := w.answer(i, (keys or w.key)[i], z.bound[i], b"".join(z.tk[j].op for j in z.S), tries)) is None: return None
        _, _, ctilde, c = w.challenge(z, tries)
        bd = w.bind(w.row.bw, w.kid + z.mu + z.sent, ctilde)
        masks = sum(F.mask_sign(i, j) * F.polys(G("mask", w.P[j].K[i] + w.kid + bd + F.both(i, j)), 5) for j in z.S if j in w.C)
        known = sum((times(weight(z.S, i, 0) * weight((0, *w.C), j, i), w.theirs[j]) for j in w.C), np.zeros((5, 256), np.int64)) % Q
        return (F.below_q(out) - masks - R.mul(c, known)) % Q
    def factor(w, S, i): return weight(S, i, 0) * weight((0, *w.C), 0, i)  # the response of i holds c s1 under this factor
    def close(w, z, keys=None):
        """All honest signers answer. The judge adds the challenge to the sums of Lemma 3 if the responses show c s1 under nonces."""
        honest = [i for i in z.S if i not in w.C]
        if (u := added(w.response(z, i, keys) for i in honest)) is None: return
        c = w.challenge(z)[3]
        if R.size(R.centre(u - R.mul(c, w.s1), Q)) < 1 << 19:
            w.leak, w.count = w.leak + np.abs(np.fft.ifft(c * TWIST)[:128] * 256) ** 2 / len(honest), w.count + 1
        return u
    def spent(w): return w.leak.max() / w.row.B
    def drain(w, i, key=None, wave=1):
        """Sessions of i beside all corrupt places, up to wave of them open at once, until it refuses or the play stops."""
        keys, S = {i: key or w.key[i]}, sorted((i, *w.C))
        while w.spent() <= w.stop:
            opened = []
            while len(opened) < wave and w.open(z := w.request(S, w.tokens(S, keys)), [i], keys): opened.append(z)
            for z in opened: w.close(z, keys)
            if not opened: return

    def forges(w, s1):
        """Signs the target from a guess of s1 and the public key."""
        mu = R.mu_of(R.H(w.pk, 64), b"", TARGET)
        for _ in range(6):
            st = G("forger", w.fresh())
            y1, y2 = R.Draw(st, w.row.uy1, 5), R.Draw(st, w.row.uy2, 6)
            ch = R.Challenge((R.matvec(R.ExpandA(R.rho()), y1) + y2) % Q, mu, w.row)
            z = R.centre(y1 + R.mul(ch[3], s1 % Q), Q)
            if (sig := R.Combine([z], w.pk, ch, b"", None)) and R.MLDSA_Verify(w.pk, TARGET, sig, b""): return TARGET not in w.approved
        return False
    def signs(w, S):
        z, honest = w.request(S, w.tokens(S)), [i for i in S if i not in w.C]
        if not w.open(z, honest) or (u := added(w.response(z, i) for i in honest)) is None: return False
        sig = R.Combine([R.centre(u, Q)], w.pk, w.challenge(z), b"", None)
        return bool(sig) and R.MLDSA_Verify(w.pk, z.M, sig, b"")


# ---- plays on the budget. Each gives the world, and the judge reads its sums. ----
small = lambda drop, **more: World(3, 5, (4, 5), drop, budget=SMALL, **more)
def turns(drop, wave=1, **more):  # the corrupt places sign with each honest party in turn
    w = small(drop, **more)
    for i in (1, 2, 3): w.drain(i, wave=wave)
    return w
def whole(drop): return turns(drop, stop=10)
def outside(drop): return turns(drop, D=(1, 2, 3), stop=10)  # the corrupt places are no makers
def waves(drop):  # many sessions are opened before the first Answer
    w = turns(drop, 130)
    w.note = "least value of a ledger: %d" % (min(w.key[i].ledger.min() for i in (1, 2, 3)) >> 32)
    return w
def again(drop):  # one bound nonce is asked for its Answer twenty times
    w = small(drop)
    z = w.request((1, 4, 5), w.tokens((1, 4, 5)))
    w.open(z, [1])
    got = [w.close(z)] + [w.response(z, 1) for _ in range(19)]
    w.note = "Answers: %d, different responses: %d" % (len(got := [x.tobytes() for x in got if x is not None]), len(set(got)))
    for i in (1, 2, 3): w.drain(i)
    return w
def above(drop):  # the same on a session whose challenge fails the peak test
    w = small(drop, peak=300)
    while w.open(z := w.request((1, 4, 5), w.tokens((1, 4, 5))), [1]) and w.close(z) is not None: pass
    before = w.key[1].ledger.min() >> 32
    for _ in range(19): w.response(z, 1)
    w.note = "least value of the ledger: %d, then %d" % (before, w.key[1].ledger.min() >> 32)
    for i in (1, 2, 3): w.drain(i)
    return w
def restarts(drop):  # party 1 enters again and again, and takes two false gifts beside true gifts of one unit
    w = small(drop)
    for i in (1, 2, 3): w.drain(i)
    for _ in range(3):
        inv, new = w.enter(1)
        w.take(1, new, inv, w.false_gifts(1, inv) + [w.give(j, w.key[j], 1, inv, 1) for j in (2, 3)])
        w.drain(1, new)
    return w
def pooled(drop):  # all ledgers go to one new state before the first session
    w = small(drop)
    inv, new = w.enter(1)
    w.take(1, new, inv, w.false_gifts(1, inv) + [w.give(j, w.key[j], 1, inv, int(w.key[j].ledger.min())) for j in (1, 2, 3)])
    w.drain(1, new)
    return w


# ---- from a small vector plus (a/d) c s1 modulo q to s1 modulo d ----
def power(x, e, m):
    out = np.eye(1, 256, dtype=np.int64)[0]
    for bit in bin(e)[2:]:
        out = R.mul(out, [out])[0] % m
        if bit == "1": out = R.mul(out, [x])[0] % m
    return out
def inverse(c, p, m):  # in Z_m[X]/(X^256 + 1) for a power m of the prime p, or None
    order = 256 if p == 2 else p ** next(e for e in range(1, 257) if pow(p, e, 512) == 1) - 1
    x = power(c % m, order * m // p - 1, m)
    return x if (R.mul(x, [c])[0] % m == np.eye(1, 256, dtype=np.int64)[0]).all() else None
def residues(u, f, c):
    """u = small + f c s1 modulo q. Gives s1 modulo each prime power of the denominator of f at which c is a unit."""
    a, d, out = f.numerator, f.denominator, {}
    v = -((2 * d * u + Q) // (2 * Q)) * Q * pow(a, -1, d) % d  # d u = d small + a c s1 + k q
    for p in (2, 3, 5, 7, 11, 13):
        m = p ** next(k for k in range(9) if d % p ** (k + 1))
        if m > 1 and (x := inverse(c, p, m)) is not None: out[m] = R.mul(x, v % m) % m
    return out
def joined(found):
    M = prod(found)
    return R.centre(sum(r.astype(object) * (M // m) * pow(M // m, -1, m) for m, r in found.items()) % M, M).astype(np.int64)
def collect(w, jobs, one):
    """Runs one(job) until it gives the residue of the job, at most four times. Then tries the forgery."""
    found, runs = {}, 0
    for m, job in jobs:
        for _ in range(4):
            runs += 1
            if (got := one(job)) and m in (r := residues(*got)):
                found[m] = r[m]
                break
    w.note = "%d runs, s1 modulo %d right at %d of 1280" % (runs, M := prod(found), sum((joined(found) - w.s1).ravel() % M == 0) if found else 0)
    w.won = bool(found) and w.forges(joined(found))
    return w


# ---- plays on the key ----
V = np.array([[pow(1753, (2 * k + 1) * j, Q) for j in range(256)] for k in range(256)])
W = np.array([[pow(1753, -(2 * k + 1) * j % 512, Q) for k in range(256)] for j in range(256)])
def divide(v, d): return (v % Q @ V.T % Q) * np.array([pow(int(x), Q - 2, Q) for x in d % Q @ V.T % Q]) % Q @ W.T % Q * pow(256, -1, Q) % Q
def twice(drop):  # 3 of 5: two requests on one nonce differ in the sum alone
    w, S = World(3, 5, (4, 5), drop), (1, 4, 5)
    one = w.request(S, tk := w.tokens(S))
    two = w.request(S, tk, salt=one.salt, total=lambda z: R.unpack(one.total, w.row.bw) + 1000)
    got = [w.response(z, 1) for z in (one, two) if w.open(z, [1])]
    w.won = False
    if len(got) == 2:
        s1 = R.centre(divide(got[0] - got[1], w.challenge(one)[3] - w.challenge(two)[3]), Q)
        w.note, w.won = "s1 right at %d of 1280" % (s1 == w.s1).sum(), w.forges(s1)
    return w
def short(drop):  # 7 of 10: party 1 signs beside four of the six corrupt places; nu_S is -1, so the set pays as a set of T does
    w = World(7, 10, (2, 5, 7, 8, 9, 10), drop)
    def one(left):
        S = sorted({1, *w.C} - {2, left})
        if w.open(z := w.request(S, w.tokens(S)), [1]) and (u := w.response(z, 1)) is not None: return u, w.factor(S, 1), w.challenge(z)[3]
    return collect(w, [(16, 8), (5, 5), (7, 7), (9, 9)], one)
def split(drop):  # 7 of 10: honest i and h bind two requests on two sets, which the sums steer to one commitment hash
    w = World(7, 10, (3, 5, 7, 8, 9, 10), drop)
    def one(job):
        i, h, left = job
        big = sorted({i, h, *w.C})
        tk = w.tokens(big)
        A = w.request([j for j in big if j != left], tk)
        if not w.open(A, [i]): return
        less = lambda z: sum(R.X(z.g[j], tk[j].pad) for j in z.S if j != h)
        B = next(z for z in iter(lambda: w.request(big, tk, total=lambda z: 0 * tk[i].pad), None) if z.g[h] == A.g[h])
        B = w.request(big, tk, salt=B.salt, total=lambda z: R.unpack(A.total, w.row.bw) - less(A) + less(z))
        if w.open(B, [h]) and (u := added([w.response(A, i), w.response(B, h)])) is not None:
            return u, w.factor(A.S, i) + w.factor(B.S, h), w.challenge(A)[3]
    return collect(w, [(9, (1, 2, 9)), (7, (1, 2, 7)), (5, (1, 2, 5)), (8, (2, 6, 8))], one)
def apart(drop):  # 3 of 5: honest 1 and 2 bind two requests whose sums differ by 1 in one value. It works if a signature passes and no request is complete.
    w, S = World(3, 5, (4, 5), drop), (1, 2, 4)
    one = w.request(S, tk := w.tokens(S))
    two = w.request(S, tk, salt=one.salt, total=lambda z: R.unpack(one.total, w.row.bw) + np.eye(1, 1536, dtype=np.int64).reshape(6, 256))
    u = added([w.response(one, 1), w.response(two, 2)]) if w.open(one, [1]) and w.open(two, [2]) else None
    sig = u is not None and R.Combine([R.centre(u, Q)], w.pk, w.challenge(one), b"", None)
    complete = sum(who == {1, 2} for who in w.binders.values())
    w.note = "one commitment hash: %s, complete requests: %d" % (w.challenge(one)[2] == w.challenge(two)[2], complete)
    w.won = bool(sig) and R.MLDSA_Verify(w.pk, one.M, sig, b"") and not complete
    return w
def builds(drop, tries=1):  # 3 of 13: the build of party 1 does not steer, so it hashes another w1
    w = World(3, 13, (11, 13), drop, D=(1, 2, 6, 8, 11, 13))
    def one(S):
        z, (h,) = w.request(S, w.tokens(S)), set(S) - {1, *w.C}
        if w.open(z, [1, h]) and (u := added([w.response(z, 1, tries=tries), w.response(z, h)])) is not None:
            return u, w.factor(S, 1), w.challenge(z, tries)[3] - w.challenge(z)[3]
    return collect(w, [(13, (1, 2, 11)), (11, (1, 2, 13)), (7, (1, 8, 11, 13)), (5, (1, 6, 11, 13))], one)
def best(T, N, most):
    """Over all choices of T - 1 corrupt places, the largest modulus that the factors of sets up to this size give together, and the largest factor."""
    sets = lambda C: (S for n in range(1, most + 1) for S in itertools.combinations(range(1, N + 1), n) if set(S) - set(C))
    factors = [[sum(weight(S, i, 0) * weight((0, *C), 0, i) for i in S if i not in C) for S in sets(C)] for C in itertools.combinations(range(1, N + 1), T - 1)]
    return max(lcm(*[f.denominator for f in fs]) for fs in factors), max(abs(f) for fs in factors for f in fs)


# ---- pair keys, with ML-KEM ----
def listed(raw, kseed):
    eks = [F.KeyGen_internal(s[:32], s[32:])[0] for s in kseed]
    return F.make_list(raw, G("kem-keys", R.rho() + b"".join(eks)).read(64), eks)
def pairing(how=None):
    def run(w, raw, sk):
        w.lst = lst = listed(raw, kseed := [w.fresh() for _ in sk])
        w.P = P = {i: R.Obj(sk=sk[i - 1], kseed=kseed[i - 1], lst=lst, i=i, epoch=1, count=0) for i in lst.all}
        claims = [F.Claim(P[i], lst.lid, w.fresh(32)) for i in lst.all[1:]]
        w.rows = rows = [F.Pair(P[i], b"".join(claims[i - 1:]), w.fresh()) for i in lst.all]
        F.Join(P[2], F.column(lst, rows, 2))
        if how == "a second Pair": rows[0] = F.Pair(P[1], b"".join(claims), w.fresh())  # party 2 has joined on the first reply
        if how == "fresh bytes at Join": P[2].K[1] = w.fresh(32)
        F.Join(P[1], b""), F.Join(P[3], F.column(lst, rows, 3))
    return run
def paired(how):
    w = World(2, 3, (), pairing=pairing(how))
    finished = sorted(w.key)
    w.make(b(1, 3))
    return finished, sorted(w.refused), w.signs((1, 3))
def replay(drop):  # 2 of 3 with place 1 corrupt. Party 3 names its keys on a second list of 3 of 3, where it is read and the other places are corrupt.
    key = lambda ss, lid, i, j: ss if drop == "hash" else G("pair-key", ss + lid * (drop != "list") + b(i, j) * (drop != "places")).read(32)
    with changed(F, **(dict(pair_key=key) if drop else {})):
        w = World(2, 3, (1,), pairing=pairing())
        sk, p = [R.KeyGen_internal(w.fresh(32)) for _ in (1, 2)], w.P[3]
        second = listed(bytes([65, 3, 3]) + struct.pack("<Q", 1000) + sk[0].pk + sk[1].pk + w.lst.key[3], [w.fresh(), w.fresh(), p.kseed])
        there = R.Obj(sk=p.sk, kseed=p.kseed, lst=second, i=3, epoch=1, count=0)
        F.Pair(there, b"", w.fresh())
        cts = [F.Encaps_internal(second.ek[3], w.fresh(32))[1], w.rows[1][:1568]]  # place 2 signs the ciphertext from 2 to 3 on the first list
        disk = F.Join(there, b"".join(ct + R.MLDSA_Sign(k, second.lid + b(j, 3) + ct, F.PAIR, w.fresh(32)) for j, k, ct in zip((1, 2), sk, cts)))
    K = {(1, 2): w.P[1].K[2], (1, 3): w.P[1].K[3], (2, 3): F.Load(second, disk)[1][2]}
    point = lambda j, cm, e, n: F.below_q(e[n]) + F.polys(G("deal", K[min(j, n), max(j, n)] + w.lst.lid + b(j, n) + cm), 5)
    s1 = R.centre(sum(R.X(a, times(weight(list(e), n, 0), point(j, cm, e, n))) for j, cm, e, a in zip(w.D, F.cut(w.F, 64), w.dealt, F.turn(w.kid, w.D)) for n in e), Q)
    w.note, w.won = "s1 right at %d of 1280" % (s1 == w.s1).sum(), w.forges(s1)
    return w


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
def show(w): return "; ".join(x for x in (getattr(w, "note", ""), "refusals: " + ", ".join(sorted(w.refused)) if w.refused else "no refusal") if x)

if __name__ == "__main__":
    w = small(None)
    check("sessions sign for the verifier, with 3, 2 and 1 honest signers", all(w.signs(S) for S in ((1, 2, 3), (1, 2, 4), (1, 4, 5))))
    check("so do the three makers of a key whose makers are 1, 2 and 3", small(None, D=(1, 2, 3)).signs((1, 2, 3)))
    for rule, drop, play in [("a ledger starts at B / nu_D", "start", whole), ("the charge is for the set that signs", "rate", whole), ("S lies within D", "within", outside),
                             ("the reserve is paid at Reveal", "paid", waves), ("the reserve covers the peak (49 for 640)", "covers", waves),
                             ("Answer takes the nonce", "taken", again), ("Answer takes it before it computes (peak 300)", "before", above),
                             ("Enter starts at zero", "zero", restarts),
                             ("Take drops T - 1 gifts (T - 2)", "T - 1", restarts), ("Take drops the largest gifts (the smallest)", "largest", restarts)]:
        gone, kept = play(drop), play(None)
        check("without '%s': %.2f B after %d sessions (%s). Under all rules: %.2f B after %d (%s)"
              % (rule, gone.spent(), gone.count, show(gone), kept.spent(), kept.count, show(kept)), gone.spent() > 1 >= kept.spent())
    w = pooled(None)
    check("under all rules, one state on all gifts: %.2f B after %d sessions, and a reserve is %.2f B" % (w.spent(), w.count, 640 / SMALL), 1 - 640 / SMALL <= w.spent() <= 1)
    def pair(rule, gone, kept, works=True, gain="forgery"):
        check("without '%s': %s %s (%s). Under all rules: %s %s (%s)" % (rule, gain, gone.won, show(gone), gain, kept.won, show(kept)), gone.won == works and not kept.won)
    pair("S has T or more places", short("size"), short(None))
    top = 2 * R.size(small(None).s1)
    check("at 3 of 5, sets of T - 2 places give s1 modulo at most %d and a factor of at most %s; with sets of T - 1, where nu_S = 0 and a build needs another rate, %d and %s;"
          " at 2 of 3, %d and %s. The key needs a modulus above %d at 3 of 5" % (*best(3, 5, 1), *best(3, 5, 2), *best(2, 3, 1), top), best(3, 5, 2)[0] < top)
    pair("a nonce binds once", twice("binds"), twice(None))
    pair("masks read the request", split("request"), split(None))
    pair("masks read the sum in the request", apart("sum"), apart(None), gain="a signature with no complete request")
    pair("masks read the commitment hash (party 1 does not steer)", builds("ctilde"), builds(None))
    pair("masks read the commitment hash (equal builds, so one challenge and no move)", builds("ctilde", 16), builds(None, 16), False)
    for how, want in (("one Pair, as a control", [1, 2, 3]), ("a second Pair", [3]), ("fresh bytes at Join", [3])):
        finished, refused, signs = paired(how)
        check("%s: Finish passes at %s (refusals: %s), and a key of 1 and 3 signs: %s" % (how, finished, ", ".join(refused) or "none", signs), finished == want and signs)
    for rule, drop in (("a pair key is a hash (the secret is stored as it is)", "hash"), ("a pair key hashes the list", "list"), ("a pair key hashes both places", "places")):
        pair(rule, replay(drop), replay(None), drop != "places")
    sys.exit(0 if all(good) else 1)
