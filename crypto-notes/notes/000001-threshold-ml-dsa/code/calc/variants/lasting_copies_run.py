#!/usr/bin/env python3
"""The take and coins of the logged form of proofs/glaze-lasting-copies.md, with the gates and seals of the sealed form of ideas/test-hidden/glaze-lasting-hardened.md, around the full-size run of lasting_whole_run.py, with a stock ML-DSA-87 verifier.
Run: python3 lasting_copies_run.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; about two minutes on one thread)

All random bytes of the signers are zero. A request holds the sum of gates of the round before. Each call takes its step in a log, draws from the root key, the count of starts
and the node of its round, and replies under a seal. A node hashes the whole requests of all signers, and the first node hashes the task alone. The log holds counts and entries.
The store and the signing key are dealt, digits have 3 bits in place of 11, and commitments and proofs of scores are ideal, as in that script. Callers approve each message that is scored.
In the plays the first signer is honest and the other 16 cheat. They follow the steps on copies of their memory, set their own logs back at will and give the coordinator their values.
Each play runs twice: with the log of the honest signer as it stands, and with this log set back to the moment of the copy (Limit 1).
"""
import pickle
import sys

import _lasting_whole as whole
from _inputs_kit import xor
from _lasting_whole import *
from _lasting_whole import _mldsa, _steer

log, own, dead = {i: dict(count=0, open={}) for i in range(N)}, lambda x, i: H(x.disk.root, "root key", i), []
gate = lambda x, tau, j, i: H("gate", H("link key", x.disk.pair(i, j)), tau, j, i)
total = lambda xs: functools.reduce(xor, xs, bytes(32))
seal = lambda raw, tau, i, key: xor(raw, flow(len(raw), "seal", tau, i, key))


def each(x, name, who=None, **m):
    """One round. The coordinator keeps the sums of gates for the next request, and the opened replies in x.seen."""
    ms, sealed, gates, outside = {i: {k: v(i) if callable(v) else v for k, v in m.items()} for i in who or x.S}, {}, {}, x.net.rng
    root = H("root", {i: H("part", pickle.dumps(y)) for i, y in ms.items()})
    for i, y in ms.items():
        p, g = x.p[i], log[i]
        if name == "start":
            g["count"] += 1
            p.num, p.v, p.step, p.tau = g["count"], H("root", own(x, i), i, g["count"], bytes(64)), 0, None
        elif x.gates[i] != total(gate(x, p.tau, j, i) for j in x.S if j != i):
            continue
        elif g["open"][p.num] != (p.step, p.tau):
            dead.append(i)
            continue
        p.step, p.tau = p.step + 1, H("node", p.tau, p.step, name, root)
        g["open"][p.num] = p.step, p.tau
        x.net.rng = np.random.default_rng(list(H("coins", p.v, p.tau)))
        out, x.net.rng = getattr(p, name)(**y), outside
        if out is not None:
            sealed[i] = seal(pickle.dumps(out), p.tau, i, total(gate(x, p.tau, j, i) for j in x.S if j != i))
            gates[i] = {h: gate(x, p.tau, i, h) for h in x.S if h != i}
    if len(sealed) < len(ms):
        return None
    x.gates = {i: total(gates[j][i] for j in x.S if j != i) for i in x.S}
    x.seen = {**getattr(x, "seen", {}), name: {i: pickle.loads(seal(s, x.p[i].tau, i, x.gates[i])) for i, s in sealed.items()}}
    return x.seen[name]


def restored(copies, who):
    """A run on these copies, after the logs of the named signers have gone back to them."""
    y = copies.branch({})
    dead.clear()
    for i in who:
        log[i]["open"][y.p[i].num] = y.p[i].step, y.p[i].tau
    return y


def score(y, msg):
    """Score on the second block. It gives the attempts in the window, or None."""
    mu, at = _mldsa.message_hash(y.grp.pk, b"", msg), range(19, 38)
    y.picks = {k: y.f.once(lambda: _steer.steer(y.grp.steer, mu, (y.cells[k] * 4092 + T * 2046) % q), "steer", y.cells[k], msg) for k in at}
    out = y.each("score", b=1, msg=msg, ctilde={k: y.picks[k][2] for k in at})
    y.o.update({k: {j: out[j][k] for j in y.S} for k in at} if out else {})
    return out and y.passing(1)


def project_again(y, x):
    """A cheater lists another piece for toss 1. It gives None, or how many of the 48 equations hold on the engine key and on this key with one coefficient moved. Only the judge in the last two lines reads the key."""
    f, good, bad = y.f, y.S[0], y.p[y.S[-1]]
    bad.rnd = [bytes(64)] + bad.rnd[1:]
    bad.cms = [flow(128, "cm", bad.sid, bad.i, 0, bad.rnd[0])] + bad.cms[1:]
    up = {**y.up, bad.i: {**y.up[bad.i], "cm": bad.cms}}
    got = y.each("toss1", ct=sum(m["ct"] for m in up.values()), cm={j: m["cm"] for j, m in up.items()}, hand=y.handed({j: m["hand"] for j, m in up.items()}), more={j: m["more"] for j, m in up.items()})
    got = got and y.each("project", got=y.echo(got))
    if not got:
        return None
    G = (x.p[bad.i].gm - bad.gm).astype(object)
    known = (up[good]["ct"] << f.t) + (1 << f.t - 1) + sum(y.p[j].pad + y.p[j].ax for j in y.S[1:])
    right = G.dot(known) - (x.seen["project"][good] - got[good])
    hold = lambda sk: int(sum((G.dot(f.ring.back(f.ring.add(f.ring.mul(bad.a, f.ring.to(f.cut(sk))[:, None]), 2), f.Q).reshape(-1)) - right) % f.Q == 0))
    return hold(y.disk.sk), hold(bump(0, 1)(y.disk.sk))


def solve(one, two):
    """one and two hold a challenge and the sum of all responses. It gives the difference of the sums over the difference of the challenges."""
    ntt = lambda v: np.array([_mldsa.ntt(a % q, ZETAS) for a in v.reshape(-1, 256)])
    inverse = np.array([pow(int(a), -1, q) for a in ntt(one[0] - two[0])[0]])
    return _mldsa.centred(np.concatenate([_mldsa.intt(a * inverse % q, ZETAS) for a in ntt(one[1] - two[1])]))


def forge(pk, ahat, t1, s1, msg):
    """Signs from the public key and a guess of s1, in up to 50 tries. The stock verifier judges."""
    rng, mu = np.random.default_rng(1), _mldsa.message_hash(pk, b"", msg)
    for _ in range(50):
        y = rng.integers(-2**18, 2**18, ps.n1)
        w1 = _mldsa.decompose(ps, _mldsa.mat_vec(ahat, y, ZETAS))[0]
        ctilde = hashlib.shake_256(mu + _mldsa.w1_encode(ps, w1)).digest(ps.ctilde)
        c = _mldsa.sample_in_ball(ps, ctilde)
        sig = _steer.combine(ps, ahat, t1, w1, ctilde, c, (y + _mldsa.times(c, s1)) % q)
        if sig and _mldsa.stock_verify(ps, pk, b"", msg, sig):
            return True
    return False


def line(good, text):
    global ok
    ok &= bool(good)
    print("ok  " if good else "FAIL", text, flush=True)


whole.Run.each = each
w, tally, ok, window = world("late 256", 7), Counter(), True, None
while not window:  # a session that signs on its first block, and whose second block has an attempt in the window
    x = honest(w, ("late", 19, 2, 2), tally)
    if x.called is not None and x.called < 19:
        steps, first, got = x.p[x.S[0]].step, (x.picks[x.called][3], sum(x.seen["answer"].values())), x.each("commit_block", b=1)
        x.cells.update({k: sum(m[k] for m in got.values()) for k in got[x.S[0]]})
        copies = x.branch({})
        window = score(x, b"one")
print("sessions of random sets of 17 among 25: " + ", ".join("%s %d" % y for y in tally.items()))
line(tally["verified"] == tally["signed"] > 0 and not tally["forged"] and tally["true coins"] == tally["coins"] and not dead, "a stock verifier accepts each signature, the last after %d steps of each signer" % steps)
k, grp, cheats = window[0], w[2], x.S[1:]
one = x.picks[k][3], sum(x.call(k, 1).values())
line(restored(x.ready, []).call(x.called, 1) is None and dead == x.S, "copies from before a call are refused at the take, at all %d signers" % T)

line(project_again(restored(x.uploaded, cheats), x) is None and dead == x.S[:1], "control, the log of the honest signer stands: its copy from after Upload is refused at the take")
count = project_again(restored(x.uploaded, x.S), x)
line(count == (48, 0), "limit, this log goes back: two projections on one mask give 48 equations, of which %d hold on the engine key and %d on a key with one coefficient moved" % count)

line(score(restored(copies, cheats), b"two") is None and dead == x.S[:1], "control, the log of the honest signer stands: its copy from after Commit is refused at the take")
for tries in range(1, 20):
    y = restored(copies, x.S)
    if k in score(y, b"two %d" % tries):
        break
s1 = solve(one, (y.picks[k][3], sum(y.call(k, 1).values())))
line((s1 % q == small_lag(range(1, T + 1), 0) @ grp.share[:T] % q).all(), "limit, this log goes back: the attempt is in the window again on message %d, and two answers on one nonce give s1" % tries)
line(forge(grp.pk, grp.ahat, grp.t1, s1, b"never scored"), "a stock verifier accepts a signature from this s1 on a message that no signer scored")
line(not forge(grp.pk, grp.ahat, grp.t1, solve(one, first), b"never scored"), "control: the answers on two nonces give no such signature")
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
