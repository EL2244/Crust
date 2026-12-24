#!/usr/bin/env python3
"""Copies against Nilas and against Nilas with handles and tags (proofs/resets-short-keys.md, section 4), on the reference code at real parameters.
Run: python3 randomness-nilas-copies.py      (it imports the reference in specs/reference)
Three signers, T = 3: parties 1 and 2 are honest, party 3 is corrupt and the coordinator is the adversary.
G is SHAKE256 on the label and the input in place of cSHAKE256, for speed. Each play runs on five seeds.
Key generation, draws, challenge and verifier are those of the reference. Handle, Commit, Reveal and Answer of the five forms are
written here, pair keys are drawn at random in place of ML-KEM, and the applications approve each request of a session.
The plays that are marked 'as printed' run the steps of the reference alone.
A play 'reads' a share when the value that the adversary computes from messages equals the true one."""
import copy, hashlib, random, struct
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
import importlib
import numpy as np
R = importlib.import_module("nilas")
Obj, Q, K, L, H, X, pack, unpack, mul, matvec, need, Abort, Draw, Enc, Dec = (getattr(R, n) for n in "Obj Q K L H X pack unpack mul matvec need Abort Draw Enc Dec".split())
class St:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 4096))
        s.at += n; return s.buf[s.at - n:s.at]
G = R.G = lambda label, x: St(bytes([len(label)]) + label.encode() + x)
xor = lambda *a: np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in a]).tobytes()
TW = np.exp(1j * np.pi * np.arange(256) / 256)
ev = lambda v: np.fft.fft(v * TW); back = lambda V: np.rint((np.fft.ifft(V) / TW).real).astype(np.int64)
PEAK = 640

# ---- the variant. form = (handles, tags, seal); (0, 0, 0) is the printed form, with the variant's ledger ----
def Handle(p, seed):
    h = G("handle", seed + p.hedge + p.kid + struct.pack("<I", p.drawn)).read(32)
    p.drawn, p.handles = p.drawn + 1, p.handles | {h}
    return h
def Commit(p, seed, hs):
    row, lab = p.lst.row, b""
    if p.form[0]:
        need(hs[p.p] in p.handles, "no such handle"); p.handles = p.handles - {hs[p.p]}
        lab = G("label", p.kid + b"".join(hs)).read(64)
    st, p.made = G("draw-nonce", seed + p.hedge + p.kid + lab + struct.pack("<I", p.made)), p.made + 1
    op, y1, y2 = st.read(48), Draw(st, row.uy1, L), Draw(st, row.uy2, K)
    cm, pad = R.padded("nonce", p.kid + bytes([p.i]) + lab + op, row.bw)
    p.tokens = p.tokens | {cm: (y1, op, lab)}
    return cm, (Enc((matvec(R.ExpandA(R.rho()), y1) + y2) % Q, row.bw) + pad) % (1 << row.bw)
def tag(link, kid, cd, a, b): return G("tag", link + kid + cd + bytes([a, b])).read(32)
def content(kid, mu, lab, F, salt, total, row): return G("content", kid + mu + lab + b"".join(F) + salt + pack(total, row.bw)).read(64)
def seal(cd, i, key): return G("seal", cd + bytes([i]) + key).read(48)
def Reveal(p, F, salt, total, M):
    need(F[p.p] in p.tokens, "no such nonce")
    y1, op, lab = p.tokens[F[p.p]]; p.tokens = {k: v for k, v in p.tokens.items() if k != F[p.p]}
    need((p.ledger + (PEAK << 32) <= p.lst.row.B << 32).all(), "no reserve"); p.ledger = p.ledger + (PEAK << 32)
    mu = R.mu_of(p.tr, b"", M); cd = content(p.kid, mu, lab, F, salt, total, p.lst.row)
    key = xor(*[tag(p.link[j], p.kid, cd, j, p.i) for j in p.S if j != p.i])
    p.bound = p.bound | {cd: (y1, mu, lab, F, salt, total, key)}
    return cd, xor(op, seal(cd, p.i, key)) if p.form[2] else op, {j: tag(p.link[j], p.kid, cd, p.i, j) for j in p.S if j != p.i}
def challenge(lst, kid, S, mu, lab, F, salt, total, ops, test=True):  # the adversary calls it with no test
    g = R.exponents(G("spin", kid + mu + salt + b"".join(F)), lst.T)
    for j in range(len(S)):
        cm, pad = R.padded("nonce", kid + S[j:j + 1] + lab + ops[j], lst.row.bw); need(cm == F[j] or not test, "false opening")
        total = total - X(g[j], pad)
    return g, R.Challenge(Dec(total % (1 << lst.row.bw), lst.row.bw), mu, lst.row)
def Answer(p, cd, ops, key):
    y1, mu, lab, F, salt, total, want = p.bound[cd]; p.bound = {k: v for k, v in p.bound.items() if k != cd}
    need(not p.form[1] or key == want, "false tags")
    g, (_, _, _, c) = challenge(p.lst, p.kid, p.S, mu, lab, F, salt, total, ops)
    p.ledger = p.ledger - (PEAK << 32); need((e := R.Charge(c)).max() <= PEAK << 32, "peak"); p.ledger = p.ledger + e
    return X(g[p.p], y1) + mul(c, p.s1)

# ---- the adversary ----
class World:
    def __init__(w, seed, form):
        w.rng = rng = random.Random(seed); w.fresh = lambda n=64: rng.randbytes(n); w.form, w.refused = form, set()
        sk = [R.KeyGen_internal(w.fresh(32)) for _ in range(3)]
        w.lst = lst = R.parse_list(bytes([65, 3, 3]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk))
        w.S, w.terms = bytes([1, 2, 3]), struct.pack("<QQB", 1, 900, 0)
        w.P = {i: Obj(sk=sk[i - 1], lasting=w.fresh(), lst=lst, i=i, form=form) for i in w.S}
        offers = [R.Offer(w.P[i], w.fresh()) for i in w.S]
        F, salt = [o[:64] for o in offers], w.fresh(32)
        w.kid = R.key_id(lst, w.S, F, salt, w.terms); a = R.exponents(G("turn", w.kid), 3)
        total = sum(X(e, unpack(o[64:], 23)) for e, o in zip(a, offers)) % Q
        ops = [R.Open(w.P[i], w.terms + w.S + b"".join(F) + salt + pack(total, 23), w.terms) for i in w.S]
        w.t = R.OpenSum("share", lst.lid, w.S, F, ops, a, total, 0); w.pk = R.rho() + pack(R.Power2Round(w.t)[0], 10)
        w.vouch = [R.Finish(w.P[i], ops, bytes(32)) for i in w.S]
        pair = {(i, j): w.fresh(32) for i in w.S for j in w.S if i < j}
        for i, p in w.P.items():
            p.link = {j: G("link", pair[min(i, j), max(i, j)] + w.kid + bytes([min(i, j), max(i, j)])).read(32) for j in w.S if j != i}
            p.drawn, p.handles, p.tokens, p.bound = 0, frozenset(), {}, {}
    def commit(w, who):  # who: party -> process
        hs = [Handle(who[i], w.fresh()) for i in w.S]
        return hs, {i: Commit(who[i], w.fresh(), hs) for i in w.S}
    def request(w, made, M):
        F, salt = [made[i][0] for i in w.S], w.fresh(32)
        g = R.exponents(G("spin", w.kid + R.mu_of(H(w.pk, 64), b"", M) + salt + b"".join(F)), 3)
        return F, salt, sum(X(e, made[i][1]) for e, i in zip(g, w.S)) % (1 << w.lst.row.bw), M
    def lab(w, hs): return G("label", w.kid + b"".join(hs)).read(64) if w.form[0] else b""
    def ask(w, step, p, *args):  # a request to a process; the refusals of honest parties are noted
        try: return step(p, *args)
        except Abort as e:
            if p.i != 3: w.refused.add(f"{step.__name__}: {e}")
    def finish(w, who, rq, hs, ops_known=None):
        """Reveal at the processes in who, open what can be opened, and ask each for its response. hs is the list of handles
        behind the tokens, or one list for each party."""
        mu, lab = R.mu_of(H(w.pk, 64), b"", rq[3]), {i: w.lab(hs[i] if isinstance(hs, dict) else hs) for i in w.S}
        rep = {i: r for i, p in who.items() if (r := w.ask(Reveal, p, *rq))}
        cd = {i: content(w.kid, mu, lab[i], *rq[:3], w.lst.row) for i in w.S}
        three = w.P[3].link  # the corrupt party tags anything
        tags = lambda i: [tag(three[i], w.kid, cd[i], 3, i) if j == 3 else rep[j][2][i] if j in rep else w.fresh(32) for j in w.S if j != i]
        key = {i: xor(*tags(i)) for i in w.S}
        ops = dict(ops_known or {})
        for i in rep: ops.setdefault(i, xor(rep[i][1], seal(cd[i], i, key[i])) if w.form[2] else rep[i][1])
        ops, out, seen = [ops.get(i) or w.fresh(48) for i in w.S], {}, None
        for i in rep:
            z = w.ask(Answer, who[i], cd[i], ops, key[i])
            if z is not None:
                g, ch = challenge(w.lst, w.kid, w.S, mu, lab[i], *rq[:3], ops, test=False)
                out[i], seen = (z, g[i - 1], ch[3]), (ops, ch)
        return out, seen
    def solve(w, a, b):  # two responses on one nonce
        (z, g, c), (z2, g2, c2) = a, b
        return back(ev(X(g2, z) - X(g, z2)) / ev(X(g2, c) - X(g, c2)))
    def forge(w, s1, M):
        A, t1, mu = R.ExpandA(R.rho()), unpack(w.pk[32:], 10), R.mu_of(H(w.pk, 64), b"", M)
        for _ in range(200):
            y = np.array([[w.rng.randrange(-2 ** 18, 2 ** 18) for _ in range(256)] for _ in range(L)])
            w1 = R.HighBits(matvec(A, y)); ct = H(mu + pack(w1, 4), 48); c = R.SampleInBall(ct); z = y + mul(c, s1)
            v = (matvec(A, z) - mul(c, t1 << 13)) % Q; h = (R.HighBits(v) != w1).astype(np.int64)
            if h.sum() <= 55 and (R.UseHint(h, v) == w1).all(): return R.MLDSA_Verify(w.pk, M, R.sigEncode(ct, z, h), b"")
        return False
snap = copy.copy  # all fields of a process are replaced and never changed in place

def replay(w, v, n):  # copy v after Commit; all sign once; the copy gets another request with the old openings
    hs, made = w.commit(w.P); twin = snap(w.P[v])
    one, seen = w.finish(w.P, w.request(made, b"first %d" % n), hs)
    two, _ = w.finish({v: twin}, w.request(made, b"second %d" % n), hs, dict(zip(w.S, seen[0])))
    return w.solve(one[v], two[v]) if v in one and v in two else None
def rejoin(w, v, n):  # the copy brings its nonce to a new session of the good signer u; party 3 brings its token of the old list
    hs, made = w.commit(w.P); twin, three, u = snap(w.P[v]), snap(w.P[3]), 3 - v
    one, seen = w.finish(w.P, w.request(made, b"first %d" % n), hs)
    for old in (0, 1):  # u commits on a new list, then it is asked to commit on the old one
        use = hs if old else [Handle(w.P[i], w.fresh()) for i in w.S]
        new = w.ask(Commit, w.P[u], w.fresh(), use)
        if new is None: continue
        two, _ = w.finish({v: snap(twin), u: w.P[u], 3: snap(three)}, w.request({**made, u: new}, b"second %d" % n),
                          {v: hs, u: use, 3: hs}, {v: seen[0][v - 1], 3: seen[0][2]})
        if v in one and v in two: return w.solve(one[v], two[v])
def alone(w, v, n):  # the copy gets a session in which the coordinator makes up the other two commitments under its label
    hs, made = w.commit(w.P); twin = snap(w.P[v])
    one, seen = w.finish(w.P, w.request(made, b"first %d" % n), hs)
    ops = {i: seen[0][i - 1] if i == v else w.fresh(48) for i in w.S}
    fake = {i: R.padded("nonce", w.kid + bytes([i]) + w.lab(hs) + ops[i], w.lst.row.bw) for i in w.S if i != v}
    two, _ = w.finish({v: twin}, w.request({**made, **fake}, b"second %d" % n), hs, ops)
    return w.solve(one[v], two[v]) if v in one and v in two else None
def both(w, v, n):  # both honest signers are copied after Commit
    hs, made = w.commit(w.P); twins = {i: snap(p) for i, p in w.P.items()}
    one, _ = w.finish(w.P, w.request(made, b"first %d" % n), hs)
    two, _ = w.finish(twins, w.request(made, b"second %d" % n), hs)
    return w.solve(one[v], two[v]) if v in one and v in two else None
def read(w, play, v, n=0):
    s = play(w, v, n); return s is not None and (s == w.P[v].s1).all()
def in_turn(w):  # party 1 is copied in one session and party 2 in a later one; each session keeps a good signer
    got = {v: [s for play in (replay, rejoin, alone) if (s := play(w, v, v)) is not None] for v in (1, 2)}
    return all(got.values()) and w.forge(got[1][0] + got[2][0] + w.P[3].s1, b"nobody approved this")
def split(w):  # 1 and 2 bind different messages on one list: do both openings show?
    hs, made = w.commit(w.P); a, b = w.request(made, b"A"), w.request(made, b"B")
    r1, r2 = Reveal(w.P[1], *a), Reveal(w.P[2], *b); shown = 0
    for i, r, other in ((1, r1, r2), (2, r2, r1)):
        key = xor(other[2][i], tag(w.P[3].link[i], w.kid, r[0], 3, i))
        op = xor(r[1], seal(r[0], i, key)) if w.form[2] else r[1]
        shown += R.padded("nonce", w.kid + bytes([i]) + w.lab(hs) + op, w.lst.row.bw)[0] == made[i][0]
    return shown == 2
def chosen(w, good=False):  # 1 and 2 are copied once; the first copies bind different requests, and the second ones a steered request
    row, M = w.lst.row, b"approved"; mu = R.mu_of(H(w.pk, 64), b"", M)
    w1 = np.array([[w.rng.randrange(16) for _ in range(256)] for _ in range(K)]); want = R.SampleInBall(H(mu + pack(w1, 4), 48))
    hs, made = w.commit(w.P); twins = {1: snap(w.P[1]), 2: w.P[2] if good else snap(w.P[2]), 3: w.P[3]}
    ops = {2: w.fresh(48), 3: w.P[3].tokens[made[3][0]][1]}
    for i in (1,) if good else (1, 2):
        cd, out, _ = Reveal(w.P[i], *w.request(made, M))  # a salt of its own, so the other honest tag is never sent
        ops[i] = xor(out, seal(cd, i, xor(tag(w.P[3].link[i], w.kid, cd, 3, i), w.fresh(32)))) if w.form[2] else out
    F, salt = [made[i][0] for i in w.S], w.fresh(32); g = R.exponents(G("spin", w.kid + mu + salt + b"".join(F)), 3)
    one = np.zeros((L, 256), np.int64); one[0, 0] = 1
    total = Enc((w1 * 523776 - matvec(R.ExpandA(R.rho()), one)) % Q, row.bw)
    for i in w.S: total = total + X(g[i - 1], R.padded("nonce", w.kid + bytes([i]) + w.lab(hs) + ops[i], row.bw)[1])
    out, seen = w.finish(twins, (F, salt, total % (1 << row.bw), M), hs)
    return seen is not None and 1 in out and 2 in out and (seen[1][3] == want).all()
def honest(w):
    hs, made = w.commit(w.P); out, (ops, ch) = w.finish(w.P, w.request(made, b"m"), hs)
    sig = R.Combine([out[i][0] for i in w.S], w.pk, ch, w.S, lambda j: True)
    return sig is not None and R.MLDSA_Verify(w.pk, b"m", sig, b"")
def printed(w, copied):  # the steps of the reference; each party in copied is copied once, in a session of its own
    row, got = w.lst.row, {3: w.P[3].s1}
    def session(who, made, M, ops=None):  # who: party -> (process, nonce)
        F, salt, total, _ = w.request(made, M); rq = salt + b"".join(F) + pack(total, row.bw) + b"\0" + M
        rep = {i: r for i, (p, nonce) in who.items() if (r := w.ask(R.Reveal, p, nonce, rq, b"", M))}
        ops = ops or [rep[i][0] for i in w.S]
        g, ch = R.challenge_of(w.lst, w.kid, w.S, R.mu_of(H(w.pk, 64), b"", M), salt, F, total, ops)
        z = {i: unpack(R.Answer(who[i][0], rep[i][1], ops), row.bz) - (1 << row.bz - 1) for i in rep}
        return {i: (z[i], g[i - 1], ch[3]) for i in rep}, ops
    for v in (1, 2):
        made = {i: R.Commit(w.P[i], w.fresh()) for i in w.S}
        who = {i: (w.P[i], made[i][1]) for i in w.S}
        twin = snap(w.P[v]); again = (twin, [(twin, *made[v][1][0][1:])]) if v in copied else who[v]
        sent = {i: (made[i][0][:64], unpack(made[i][0][64:], row.bw)) for i in w.S}
        one, ops = session(who, sent, b"first")
        two, _ = session({v: again}, sent, b"second", ops)
        if v in two: got[v] = w.solve(one[v], two[v])
    return [v for v in (1, 2) if v in got and (got[v] == w.P[v].s1).all()], w.forge(sum(got.values()), b"nobody approved this")
def steer(w, copied=True):  # a second run of party 2, copied before Open, is led to vouch for the key of the first
    p = Obj(sk=w.P[2].sk, lasting=w.P[2].lasting, lst=w.lst, i=2); o = R.Offer(p, w.fresh()); twin = snap(p) if copied else p
    own = {j: w.fresh(48) for j in (1, 3)}; pads = {j: R.padded("share", w.lst.lid + bytes([j]) + own[j], 0) for j in own}
    F = [pads[1][0], o[:64], pads[3][0]]
    op = R.Open(p, w.terms + w.S + b"".join(F) + w.fresh(32) + bytes(4416), w.terms)
    pads[2], salt = R.padded("share", w.lst.lid + bytes([2]) + op, 0), w.fresh(32)
    a = R.exponents(G("turn", R.key_id(w.lst, w.S, F, salt, w.terms)), 3)
    total = (w.t + sum(X(a[j - 1], pads[j][1]) for j in w.S)) % Q
    w.ask(R.Open, twin, w.terms + w.S + b"".join(F) + salt + pack(total, 23), w.terms)
    v = R.Finish(twin, [own[1], op, own[3]], bytes([7] * 32))
    same = R.MLDSA_Verify(w.lst.key[2], w.lst.lid + bytes([3]) + w.S + w.pk + w.terms, v, R.VOUCH)
    return same and not w.forge(w.P[1].s1 + twin.s1 + w.P[3].s1, b"x")
def count(play, form):  # the seeds on which the play works, and the refusals of honest parties on the way
    worlds = [World(s, form) for s in range(5)]
    return sum(bool(play(w)) for w in worlds), sorted(set().union(*[w.refused for w in worlds]))

if __name__ == "__main__":
    forms = [("neither", (0, 0, 0)), ("tags alone", (0, 1, 0)), ("handles alone", (1, 0, 0)), ("handles and tags", (1, 1, 0)), ("with the seal", (1, 1, 1))]
    plays = [("an honest session signs", honest), ("replay of the others' openings reads share 1", lambda w: read(w, replay, 1)),
             ("the copy joins a new session of the good signer and share 1 is read", lambda w: read(w, rejoin, 1)),
             ("the copy gets a session with made-up commitments and share 1 is read", lambda w: read(w, alone, 1)),
             ("both honest signers copied: share 1 is read", lambda w: read(w, both, 1)),
             ("1 and 2 copied in turn: a forgery verifies", in_turn), ("a split list shows both openings", split),
             ("both copied, each token on one closed request: a challenge chosen ahead is answered", chosen),
             ("the same beside a good signer", lambda w: chosen(w, True))]
    print("play | " + " | ".join(n for n, _ in forms))
    stops = []
    for name, play in plays:
        got = [count(play, f) for _, f in forms]
        print(name + " | " + " | ".join(f"{n} of 5" for n, _ in got), flush=True)
        stops += [f"{name} | {form} | " + ("; ".join(why) or "none") for (form, _), (n, why) in zip(forms, got) if n == 0]
    print("refusals of honest parties in the plays that do not work:\n" + "\n".join(stops))
    plain = (0, 0, 0)
    for name, copied, want in (("1 and 2 copied in turn: both shares are read and a forgery verifies", (1, 2), ([1, 2], True)),
                               ("only party 1 copied: its share is read and the two known shares do not sign", (1,), ([1], False)),
                               ("control, no copy: no share is read and no forgery verifies", (), ([], False))):
        n, why = count(lambda w: printed(w, copied) == want, plain)
        print(f"as printed, {name}: {n} of 5; refusals: " + ("; ".join(why) or "none"))
    for name, copied in (("a copied second run of party 2", True), ("control, a second run with no copy", False)):
        n, why = count(lambda w: steer(w, copied), plain)
        print(f"as printed, {name} vouches for the same statement, and its share does not sign: {n} of 5; refusals: " + ("; ".join(why) or "none"))
