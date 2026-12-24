"""Unaided Moulin in three rounds: copies of a ready batch (security/randomness-other.md).

Run: python3 randomness-moulin-unaided-three-rounds.py   (about six minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py), in batches of kind 4 for three signers of 3 of 3. The coordinator is corrupt.
Case A: two signers are corrupt and the third is copied. Case B: nobody is corrupt and all are copied. Case C: one is corrupt, one is copied, and one is good and runs once.
Real: all messages, the gate, seeds, pads, locks and the test. Ideal: the engine. No play here turns on the gate, and late approval is played in case A alone.
In case C a copy gets the replies of the true run where no sum can be formed, and the good signer's recorded messages enter the sums.
"The key" means that the adversary signs a message that nobody approved, for the stock verifier. An approval is one consent of each honest signer to one request, on all attempts of the batch.
"""
import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

LATE = K.Rule("no rule: the option of late approval, which tests and spends the consent in the act that sends round 3 and keeps the other tests of C12 before round 1",
              ("three", "willing(place, sid, b.share, Mp) and which", 'willing(type("Told", (), dict(told=[("sign", sid, Mp)])), sid, b.share, Mp) and which'),
              ("three", '        place.spend(("sign", sid, Mp))\n', "        b.place = place\n"),
              ("three", "    # round 3\n", '    if run.computes:\n        run.need(willing(b.place, sid, b.share, Mp), "C12")\n        b.place.spend(("sign", sid, Mp))\n'))
C15 = K.Rule("C15", ("three", 'run.need(com == wc, "C15")', "pass"))
PAD = K.Rule("the pad on the response reads the digest of the request (4, round 3); here it reads that of the batch", ("three", "bytes([4]), run.dg)", "bytes([4]), b.dg)"))
BARE = K.Rule("cheaters add no dither", ("three", "sg.dither(ps, dither_streams(run, a, dg))", "np.zeros_like(x[k])"))
CASES = {"A": ({2, 3}, ()), "B": ((), ()), "C": ({3}, (2,)), "one": ({3}, ())}      # corrupt, good
S, ROWS = [1, 2, 3], 8
MP, OTHER = K.framed(b"pay one coin"), K.framed(b"pay two coins")
sg, three, fips, Y = WHOLE.signing, WHOLE.three, WHOLE.fips204, np.array([0, 1, 0])


def ready(case, b=WHOLE):
    g = K.Group(b, "three " + case, 3, 3, CASES[case][0])
    g.keygen()
    return (g, [g[i] for i in CASES[case][1]], *g.batch(S, 8, three=True))


def solve(M, right, m=P):
    """The solution modulo a prime of the first independent rows of a system with full column rank."""
    n, M, times = M.shape[1], np.concatenate([M % m, right % m], axis=1), K.mul if m == P else lambda a, b: a * b % m
    for c in range(n):
        r = c + int(np.flatnonzero(M[c:, c])[0])
        M[[c, r]] = M[[r, c]]
        M[c] = times(M[c], pow(int(M[c, c]), -1, m))
        f = M[:, c].copy()
        f[c] = 0
        M[:, c:] = (M[:, c:] - times(f[:, None], M[c, c:][None])) % m
    return M[:n, n:]


def last(s, old):
    """The sums of the two fields of round 3 by attempt, with the digest of the hiding streams."""
    for i, (locks, z) in old.items():
        s.put(3, i, "locks", locks)
        s.put(3, i, "z", z)
    att = list(s.memory(0)["att"])
    return (dict(zip(att, sum(s.values(3, i, "locks") for i in S).reshape(-1, 2, 6, 3) % P)), dict(zip(att, sum(s.values(3, i, "z", q) for i in S).reshape(-1, 1280) % q)),
            s.memory(0)["hide_dg"])


def unhide(sid, a, z, dg, seeds):
    return (z - sum(three.hide_stream(sid, i, a, dg, seeds[2 * p:2 * p + 2]) for p, i in enumerate(S))) % q


def recorded(s, good):
    return {p.i: (s.message(3, p.i, "locks"), s.message(3, p.i, "z")) for p in good}


# ---- Two challenges on one nonce

def two_challenges(case, b, move):
    """A pass in the first run shows all lock seeds of an attempt. The copy gets another challenge, by a second approved message or by a false seed of a cheater.
    It also gets a false v, so that its locks stay shut, and the seeds open its response."""
    g, _, sid, live = ready(case, b)

    def second(_):
        for at in g[3].batches[sid].att.values() if move == "seed" else ():
            at["ws"] = bytes(64)
        s = g.open_sign(S, sid, live, OTHER if move == "message" else MP, approve=None if move == "message" else (), three=True).run(until=2)
        if 1 in s.aborts:
            return "refused by " + s.aborts[1]
        s.step(lambda rno, to, reply: {"online-2": K.shifted(reply["online-2"], np.tile([2**42, 0, 0, 0], len(s.memory(0)["att"])))})
        return s.memory(0)["pick"], last(s, {})
    g[1].told.append(("sign", sid, MP))
    if move == "seed":
        g[2].build = g[3].build = g.coord.build = K.build(C15)
    with K.Copy((), second) as copy:
        s = g.open_sign(S, sid, live, MP, approve={2, 3}, three=True).run(until=3)
        pick, (locks, z, dg), out, then = s.memory(0)["pick"], last(s, {}), s.run().out[0], copy.resume()
    if isinstance(then, str):
        return False, then
    pick2, (locks2, z2, dg2) = then
    a = next(a for a in z2 if out[a]["lock"])
    seeds = locks[a][out[a]["lock"] - 1]
    assert (locks2[a] != seeds).all()
    return K.judge_key(g.pk, K.stock.divide((unhide(sid, a, z[a], dg, seeds) - unhide(sid, a, z2[a], dg2, seeds)).reshape(5, 256), pick[a][3] - pick2[a][3]))


def piece(b):
    """Case C. The two messages of party 1, less its hiding streams and the pad that the cheater knows, would differ by (c - c') times its batch share."""
    g, good, sid, live = ready("C", b)
    truth, keys, batch = judge_batch(g, 1, sid).s1.copy(), {3: g[3].batches[sid].run.keys[1]}, g.coord.batches[sid].dg

    def second(replies):
        s = g.open_sign(S, sid, live, OTHER, three=True)
        for rno in (1, 2):
            for i in list(s.wait):
                s.give(i, replies[rno])
        return s.memory(0)["pick"], s.values(3, 1, "z", q), s.memory(0)["hide_dg"]
    with K.Copy(good, second) as copy:
        s = g.open_sign(S, sid, live, MP, three=True).run(until=3)
        pick, (locks, _, dg), z = s.memory(0)["pick"], last(s, {}), s.values(3, 1, "z", q)
        out, (pick2, z2, dg2) = s.run().out[0], copy.resume({rno: s.got[rno][0] for rno in (1, 2)})
    k, a = next((k, a) for k, a in enumerate(live) if out[a]["lock"])
    bare = lambda z, dg, on: (z - K.pad(1, S, keys, len(z), q, "online", bytes([4]), on)).reshape(-1, 1280)[k] - three.hide_stream(sid, 1, a, dg, locks[a][out[a]["lock"] - 1][:2])
    tries = [K.stock.divide((bare(z, dg, x) - bare(z2, dg2, y)).reshape(5, 256), pick[a][3] - pick2[a][3]) for x, y in ((dg, dg2), (batch, batch))]
    return any(bool((x % q == truth).all()) for x in tries)


def judge_batch(g, i, sid):
    return g[i].batches[sid]


# ---- A copy after the request

def times(a):
    """The matrix of the product by a in F."""
    return np.stack([K.fmul(a, e) for e in np.eye(3, dtype=np.int64)], axis=1)


POWERS = np.array([[pow(j, k, P) for j in range(1, ROWS + 1)] for k in range(6)])


def keys_from(difference, roots):
    """A reply that is shifted by e moves row j by Ext_j(e). If e vanishes at two rows, the difference of the locks gives the keys of the six others."""
    rows = [j for j in range(1, ROWS + 1) if j not in roots]
    M = K.mul(POWERS[:, [j - 1 for j in rows]], np.array([(j - roots[0]) * (j - roots[1]) % P for j in rows]))
    return [dict(zip(rows, solve(M, difference[l]))) for l in (0, 1)]


def seeds_from(locks, first, second=None, cheater=None):
    """On true replies lock l is Y F_l times the sum of j^i Delta_j, plus the seeds. first is the difference to a message whose shift vanishes at the rows 1 and 2.
    The difference of both locks gives F_1. The two missing keys come from a further message, whose shift vanishes at the rows 3 and 4, or from the seed of one cheater at the last place."""
    keys = [k | ({j: more[j] for j in (1, 2)} if second is not None else {}) for k, more in zip(keys_from(first, (1, 2)), keys_from(second, (3, 4)) if second is not None else (0, 0))]
    part = np.array([[K.fmul(Y, sum(K.mul(v, POWERS[k, j - 1]) for j, v in keys[l].items()) % P) for k in range(6)] for l in (0, 1)])
    missing = np.array([np.concatenate([times(Y), K.mul(times(Y), POWERS[k, 1])], axis=1) for k in range(6)])[..., :6 * (second is None)]
    F = solve(np.concatenate([part[0].reshape(18, 1), -part[1].reshape(18, 1), missing.reshape(18, -1)], axis=1), (locks[0] - locks[1]).reshape(18, 1))[0, 0]
    rest = (locks[0] - K.mul(part[0], F)) % P
    if second is None:
        rest = (rest - K.mul(missing, solve(missing[4:].reshape(6, 6), (rest[4:] - cheater).reshape(6, 1))[:, 0]).sum(axis=2)) % P
    return rest


def responses(g, good, sid, live, messages):
    """One approval, and copies before the reply to round 2. Gives the session, and the responses that the seeds open."""
    s = g.open_sign(S, sid, live, MP, three=True).run(until=2)

    def again(data):
        roots, old = data
        e = np.tile([0] + [(x - roots[0]) * (x - roots[1]) % P for x in (1, 2, 3)], len(s.memory(0)["att"]))
        s.step(lambda rno, to, reply: {"online-2": K.shifted(reply["online-2"], e)})
        return last(s, old)[0]
    with K.Copy(good, again) as copy:
        locks, z, dg = last(s.run(until=3), {})
        more = [copy.resume((roots, recorded(s, good))) for roots in ((1, 2), (3, 4))[:messages - 1]]
    cheater = lambda a: s.memory(3)["att"][a]["ks"].reshape(2, 3) if messages == 2 else None
    return s, {a: unhide(sid, a, z[a], dg, seeds_from(locks[a], *[(m[a] - locks[a]) % P for m in more], cheater=cheater(a))) for a in z}


def rejected(case, messages):
    g, good, sid, live = ready(case)
    s, opened = responses(g, good, sid, live, messages)
    mem = [K.judge_memory(s, i) for i in S]
    truth = {a: sum(sg.response_share(m["att"][a]["y"], m["pick"][a][3], m["b"].s1).ravel() for m in mem) % q for a in opened}
    out = s.run().out[0]
    shut = [a for a in opened if "range" in out[a]["why"][-1:] and not out[a]["sig"]]
    right = sum(bool((opened[a] == truth[a]).all()) for a in shut)
    return right > 0, "%d of %d" % (right, len(shut))


# ---- Late approval

def late(b, cheat):
    """Case A, on a batch of 32. Each copy gets a request on another message that nobody has approved, and sends its shares of v under the same masks. This gives u for each attempt, and Gamma but for Gamma_0.
    Then one approval and two last messages open all responses. With Z = (z, w - A z + c t) each attempt gives u / 50 + c Gamma' = Z_1 s1* + 16 Z_2 s2* up to the honest dither.
    Least squares at each root, with a ridge, gives s2 at most places, and the surest rows of t = A s1 + s2 give s1."""
    g, ps = K.Group(b, "late one", 3, 3, {2, 3}, cheat=cheat), WHOLE.params.SMALL
    g.keygen()
    sid, live = g.batch(S, 32 if b is not WHOLE else 4, three=True)

    def again(k):
        s = g.open_sign(S, sid, live, K.framed(b"proposal %d" % k), approve=(), three=True).run(until=2)
        if 1 in s.aborts:
            return "refused by " + s.aborts[1]
        mem = s.memory(0)
        return {a: (mem["pick"][a][3], int(v)) for a, v in zip(mem["att"], (sum(s.values(2, i, "online-2") for i in S) % P)[::4])}
    seen = K.each([lambda: again(0)])
    if isinstance(seen[0], str):
        return (False, seen[0]), (False, seen[0])
    seen += K.each([lambda k=k: again(k) for k in range(1, 390)])
    first = lambda a: [x[a] for x in seen if a in x][:384]
    got = dict(zip(live, K.each([lambda a=a: solve(np.array([np.concatenate([-12 * c, -24 * sg.autocorr(c)[1:], [1]]) for c, _ in first(a)]), np.array([[v] for _, v in first(a)]))[:, 0] for a in live])))
    secret = K.judge_secret(g)
    right = sum(bool((got[a][:256] == judge_products(g, sid, a, secret)).all() and (got[a][256:383] == ps.g[0]**2 * secret[2817:2944] % P).all()) for a in live)
    s, opened = responses(g, (), sid, live, 2)
    mem, half = s.memory(0), K.centred(got[live[0]][256:383], P) // ps.g[0]**2
    A, gram, Z, U = mem["b"].A, np.concatenate([[round(20 / 3 * (1280 + 16 * 1536))], half, [0], -half[::-1]]), [], []
    for a, z in opened.items():
        at, c, k = mem["att"][a], mem["pick"][a][3], live.index(a)
        w = (at["dw"] + sg.rd(A.abar(at["y_pub"])).ravel() - sum(three.mask_stream(sid, j, a, e[64 * k:64 * k + 64])[1] for j, e in zip(S, s.got[1][0]["seeds"]))) % 2**14
        z = (z.reshape(5, 256) + at["y_pub"][:5]) % q
        Z.append(np.concatenate([K.centred(z, q), 16 * K.centred(w.reshape(6, 256) * q // 2**14 - fips.matvec(A.hat, z) + fips.polymul(c, g.public.t), q)]))
        U.append(K.centred(got[a][:256], P) / (2 * ps.g[0]**2) + K.stock.zmul(c, gram))
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    Z, U, ridge = np.fft.fft(np.array(Z) * twist), np.fft.fft(np.array(U) * twist), 11432**2 * 1280 + 256 * (1810**2 + 4 * 148**2) * 1536
    fit = np.stack([np.linalg.solve(Z[..., k].conj().T @ Z[..., k] + ridge * np.eye(11), Z[..., k].conj().T @ U[:, k]).conj() for k in range(256)], axis=1)
    s2 = (np.fft.ifft(fit) / twist).real[5:].ravel()
    near = np.clip(np.rint(s2), -4, 4).astype(np.int64)
    sure = np.argsort(np.where(abs(s2) > 4, 0, abs(s2 - near)), kind="stable")[:1280]
    rows = np.block([[np.stack([np.concatenate([-x[256 - k:], x[:256 - k]]) for k in range(256)], axis=1) for x in row] for row in A.coef])
    s1 = solve(rows[sure], (g.public.t.ravel() - near)[sure, None], q)
    return (right == len(live), "for %d of %d attempts" % (right, len(live))), (K.judge_key(g.pk, s1), "from %d responses" % len(opened))


def judge_products(g, sid, a, secret):
    rows, ps = [judge_batch(g, i, sid).att[a]["test"] for i in S], WHOLE.params.SMALL
    x = K.centred(WHOLE.field.INTT_P(((sum(r.m[0] for r in rows) + rows[0].tie[0]) % P)[:2816].reshape(11, 256)), P)
    return (ps.by_poly(ps.g) * np.stack([K.stock.zmul(K.stock.conjugate(sk), xk) for sk, xk in zip(K.centred(secret[:2816], P).reshape(11, 256), x)])).sum(axis=0) % P


KEY, OPEN, PIECE = ("the key", "no key"), ("rejected responses open", "they stay hidden"), ("the batch share of party 1", "no share")
K.table([("event", "a copy before the request, two approved messages, case A", lambda: two_challenges("A", WHOLE, "message"), KEY),
         ("event", "case B", lambda: two_challenges("B", WHOLE, "message"), KEY),
         ("control", "case C", lambda: piece(WHOLE), PIECE),
         ("event", "case C, where the pad on the response does not read the request", lambda: piece(K.build(PAD)), PIECE),
         ("control", "one approved message and a false seed, case A", lambda: two_challenges("A", WHOLE, "seed"), KEY),
         ("event", "the same without C15", lambda: two_challenges("A", K.build(C15), "seed"), KEY),
         ("event", "a copy before the reply to round 2, one message, two last messages, case A", lambda: rejected("A", 2), OPEN),
         ("event", "the same with one cheater and both honest signers copied", lambda: rejected("one", 2), OPEN),
         ("event", "three last messages, case B", lambda: rejected("B", 3), OPEN),
         ("control", "two last messages, case C", lambda: rejected("C", 2), OPEN),
         ("control", "three last messages, case C", lambda: rejected("C", 3), OPEN)])
(products, key), (none, _) = late(K.build(LATE), K.build(LATE, BARE)), late(WHOLE, WHOLE)
K.table([("event", "late approval, 390 copies before the request and no approval, case A", lambda: products, ("products and autocorrelation show", "nothing shows")),
         ("event", "then one approval and two last messages", lambda: key, KEY),
         ("control", "approval before round 1", lambda: none, ("products and autocorrelation show", "nothing shows"))])
