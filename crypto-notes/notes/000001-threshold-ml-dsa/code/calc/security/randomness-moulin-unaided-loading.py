"""Unaided Moulin: copies of a process after the final check of a batch (security/randomness-moulin-unaided-graupel.md).

Run: python3 randomness-moulin-unaided-loading.py   (about six minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py), in batches of three signers of 3 of 3. The coordinator is corrupt.
Case A: two signers are corrupt and the third is copied. Case B: nobody is corrupt and all are copied. Case C: one is corrupt, one is copied, and one is good and runs once.
Real: all messages, pads, MACs, commitments, the test and the cover. Ideal: the engine.
1. Two false replies to the loading give the long-term MAC key. In case C the good signer answers one reply, so one of the two sums never forms.
2. With this key the coordinator alone loads a false autocorrelation in later batches, which have no event, or plants it in a move, and the test accepts whatever nonce and challenge are.
   The last lines of this part draw nonce, noise and mask in the clear.
3. One approval, and copies after the request: v under one mask and 384 challenges gives the products of nonce and key and the autocorrelation, with no pass.
"""
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

PADS = K.Rule("the online pads read the digest (8)", ("online", '"online", bytes([run.rno]), run.dg)', '"online", bytes([run.rno]))'))
CASES = {"A": ({2, 3}, ()), "B": ((), ()), "C": ({3}, (2,))}      # corrupt, good
S, TEXT = [1, 2, 3], b"pay one coin"
MP, UNIT = K.framed(TEXT), 6 * 472_433_829_120
sg, fips, ps = WHOLE.signing, WHOLE.fips204, WHOLE.params.SMALL


def group(case, b=WHOLE):
    g = K.Group(b, "case " + case, 3, 3, CASES[case][0])
    g.keygen()
    return g, [g[i] for i in CASES[case][1]]


def load_shift(places, values):
    """A lie that adds these values at these places of the loading's sum."""
    def lie(rno, to, reply):
        if "load" not in reply:
            return reply
        v = K.unpack(reply["load"], 8 * len(reply["load"]) // 44, P)
        v[places] = (v[places] + values) % P
        return reply | {"load": K.pack(v, P)}
    return lie


def opened(s):
    """The check shares that open in round 19, or None if a party has stopped."""
    if not all(i in s.sent.get(19, ()) for i in S):
        return None
    run = s.memory(0)["run"]
    return [K.unpack(run.uncommit(i, "load-open", s.message(18, i, "load-commit")[0], s.message(19, i, "load-open")[0]), 3, P) for i in S]


# ---- 1 and 2: the long-term MAC key

def mac_key(g, good):
    """The first run gets d''_0 + 1, so its check opens -Delta. The copy gets d_0 + 1, so its check opens Delta chi. Messages of a good signer come from the first run."""
    s = g.open_batch(S).run(until=17)

    def second(old):
        for rno in (17, 18):
            for p in good:
                s.put(rno + 1, p.i, *old[rno + 1, p.i])
            s.step(load_shift([0], 1))
        return opened(s), s.aborts
    with K.Copy(good, second) as copy:
        s.run(until=19, lie=load_shift([2949], 1))
        first = opened(s)
        then, aborts = copy.resume({(rno, p.i): (name, s.message(rno, p.i, name)) for p in good for rno, name in ((18, "load-commit"), (19, "load-open"))})
    if then is None:
        return None, "the copy is refused by %s" % aborts[1]
    return K.fmul(sum(then) % P, K.finv(-sum(first) % P)), ""


def takes_key(case):
    g, good = group(case)
    chi, remark = mac_key(g, good)
    return chi is not None and bool((chi == K.judge_secret(g)[2946:2949]).all()), remark


SHIFT = ps.W_lo + UNIT // 4         # what the false value adds to v


def false_gram(chi):
    """Gamma'_0 is value 2 of element 938. The shift eta there moves v by SHIFT, and chi eta Y^2 on its tag keeps the check."""
    eta = SHIFT * pow(-12 * ps.g[0]**2 * 49, -1, P) % P
    return load_shift([2816, *range(2949 + 3 * 938, 2949 + 3 * 939)], np.concatenate([[eta], K.fmul(chi, np.array([0, 0, eta]))]))


def batches(g, lie, n, name):
    """New sessions on fresh sources. Gives counts, and the deviation of w - A z + c t on accepted attempts, which is the noise over c s2."""
    tries, passes, valid, seen = 0, 0, 0, []
    for p in g.places:
        p.rand = K.Source("%s/%d" % (name, p.i))
    for _ in range(n):
        s = g.open_batch(S, 8).run(lie=lie)
        if not s.passed():
            return "refused by %s" % s.aborts[1]
        b = g.coord.batches[s.out[0]]
        for a in sorted(b.att):
            r = g.open_sign(S, s.out[0], [a], MP).run(until=4)
            at, c = r.memory(0)["att"][a], r.memory(0)["pick"][a][3]
            out = r.run().out[0][a]
            z = K.centred(out["total"].reshape(5, 256) + at["y_pub"][:5], q)
            tries, valid = tries + 1, valid + bool(out["sig"] and K.judge_valid(g.pk, TEXT, out["sig"]))
            if np.abs(z).max() < q // 8:
                w = sg.Unpack(K.unpack(r.got[1][0]["online-1"], 768, P), b.A, at["y_pub"]).reshape(6, 256) * q // 2**14
                passes, seen = passes + 1, seen + [K.centred(w - fips.matvec(b.A.hat, z) + fips.polymul(c, g.public.t), q).std()]
        del g.coord.batches[s.out[0]]
    return tries, passes, valid, seen


def later(how, n):
    """n batches of 8 in each of four processes. After a move they run on a new committee of 3 of 3."""
    g, good = group("B")
    lie = None if how.startswith("true") else false_gram(np.array([1, 2, 3]) if how == "guessed" else mac_key(g, good)[0])
    if how in ("moved", "planted", "true move"):
        new = K.Group(WHOLE, "moved", 3, 3, order=1)
        s = g.open_reshare(S, new).run(lie=lie if how == "planted" else None)
        g, g.name, lie = new, s.out[0], lie if how == "moved" else None
    parts = K.each([lambda k=k: batches(g, lie, n, "later %d" % k) for k in range(1 if how == "guessed" else 4)])
    if isinstance(parts[0], str):
        return False, parts[0]
    tries, passes, valid = (sum(x[k] for x in parts) for k in range(3))
    return passes > 0.85 * tries, "%d of %d attempts pass, %d give valid signatures, and w - A z + c t has deviation %d" % (passes, tries, valid, round(np.mean(sum((x[3] for x in parts), [])), -2))


def drawn(shift, beta=0.0423, n=2**22):
    """E and r as in sections 5.1 and 5.2 of the signing layer, and theta = -beta x - beta^2 / 2 for the normal part x of the nonce along the shift.
    beta is the mean length of the shift over sigma_x, the root of 49 (20/3) (100 * 1,280 + 1,600 * 1,536) / sigma_x^2, and so the deviation of theta.
    Gives the chance to pass, and the share of c s that stays in the mean of an accepted response."""
    rng = np.random.default_rng(1)
    U, x, r = rng.integers(0, 2**46, (12, n)), rng.normal(size=n), rng.integers(0, P, n)
    E = sum((U[min(i, 11)] < ps.th[i]) * 2**min(31 + i, 42) for i in range(13)) + rng.integers(0, 2**31, (4, n)).sum(axis=0)
    v, lo = (np.rint(UNIT * (-beta * x - beta**2 / 2)).astype(np.int64) + shift + E + r) % P, r // 2**37 * 2**37
    up, dn = (v - lo) % P, (v - np.minimum(lo + 2**37, P) + 1) % P
    out = (ps.W_lo <= dn) & (dn <= up) & (up < ps.W_hi)
    assert all(sg.Admitted(ps, int(v[k]))[r[k] // 2**37] == out[k] for k in range(200))
    return out.mean(), 1 + (x[out].mean() - x.mean()) / beta


# ---- 3: many challenges under one mask

def solve(M, y):
    M = np.concatenate([M % P, y[:, None]], axis=1)
    for c in range(len(M)):
        r = c + int(np.flatnonzero(M[c:, c])[0])
        M[[c, r]] = M[[r, c]]
        M[c] = K.mul(M[c], pow(int(M[c, c]), -1, P))
        f = M[:, c].copy()
        f[c] = 0
        M[:, c:] = (M[:, c:] - K.mul(f[:, None], M[c, c:][None])) % P
    return M[:, -1]


def scalars(case, b=WHOLE):
    """Each copy gets another false W. The sum of round 2 is -12 (<c, u> + 49 Gamma_0 + 2 <c c*, Gamma>) + E + r, with 384 unknowns, and no copy goes past round 2.
    In case C no sum forms. There the message of party 1, less the public part and the pad that the cheater knows, is the same form on its own masks, under its pad with the good signer."""
    g, good = group(case, b)
    sid, live = g.batch(S)
    a, keys = live[0], {3: g[3].batches[sid].run.keys[1]} if good else None
    truth = judge_forms(g, sid, a, bool(good))
    s = g.open_sign(S, sid, [a], MP)

    def again(k):
        s.step(lambda rno, to, reply: {"online-1": K.shifted(reply["online-1"], np.full(768, 1024 * (k % 16) + (1024 * (k // 16 % 16) << 21)) * (np.arange(768) % 2 == k // 256))})
        mem = s.memory(0)
        if not good:
            return mem["pick"][a][3], [int(sum(s.values(2, i, "online-2")[0] for i in S) % P)]
        pads = [K.pad(1, [1, 3], keys, 1, P, "online", bytes([2]), *on) for on in ([mem["run"].dg], [])]
        return mem["pick"][a][3], [int((s.values(2, 1, "online-2")[0] - mem["att"][a]["v"].y0[0, 0] - x[0]) % P) for x in pads]
    with K.Copy(good, again) as copy:
        seen = [copy.resume(k) for k in range(1, 385)]
    M = np.array([np.concatenate([-12 * c, -24 * sg.autocorr(c)[1:], [1]]) for c, _ in seen])
    right = max(int((solve(M, np.array(v))[383 - len(truth):383] == truth).sum()) for v in zip(*[v for _, v in seen]))
    return right == len(truth), "%d of %d values" % (right, len(truth))


def judge_forms(g, sid, a, own):
    """The 256 products and 127 coefficients of the autocorrelation, or the masks of party 1 on the latter."""
    rows = [g[i].batches[sid].att[a]["test"] for i in S]
    if own:
        return ps.g[0]**2 * rows[0].m[0][3073:3200] % P
    secret = K.judge_secret(g)
    x = K.centred(WHOLE.field.INTT_P(((sum(r.m[0] for r in rows) + rows[0].tie[0]) % P)[:2816].reshape(11, 256)), P)
    u = (ps.by_poly(ps.g) * np.stack([K.stock.zmul(K.stock.conjugate(sk), xk) for sk, xk in zip(K.centred(secret[:2816], P).reshape(11, 256), x)])).sum(axis=0) % P
    return np.concatenate([u, ps.g[0]**2 * secret[2817:2944] % P])


def main():
    MAC, VOID, BOTH = ("the MAC key", "no MAC key"), ("the test is void", "the test stands"), ("products and autocorrelation show", "nothing shows")
    OWN = ("masks of party 1 show", "nothing shows")
    K.table([("event", "1. a copy after the final check, case A", lambda: takes_key("A"), MAC),
             ("event", "1. case B", lambda: takes_key("B"), MAC),
             ("control", "1. case C", lambda: takes_key("C"), MAC)])
    for kind, text, *how in (("event", "2. later batches, a false load under the key of case B", "stolen", 4), ("control", "2. a true load", "true", 4), ("control", "2. a false load under a guessed key", "guessed", 1),
                             ("event", "2. a false load after an honest move", "moved", 1), ("event", "2. a false load in the move, and then true loads under an honest coordinator", "planted", 1),
                             ("control", "2. an honest move and true loads", "true move", 1)):
        result = later(*how)
        K.table([(kind, text, lambda: result, VOID)])
    for text, shift in (("a true load", 0), ("the false load", SHIFT), ("a false load that starts E a tenth of a unit under the top of the window", ps.W_hi - UNIT // 10)):
        rate, share = drawn(shift)
        count = ", so 2^%.1f attempts give s2 by least squares" % math.log2((17500 / (7 * share * 0.143))**2 / rate) if share > 0.1 else ""
        print("2. drawn in the clear, %s: %.3f pass, and the mean of a response holds %.2f times c s%s" % (text, rate, share, count))
    print("2. rule: n accepted attempts leave the error 17,500 / (7 share root n), which must reach 0.143; randomness-moulin-unaided-builds.py tests this form on narrower noise")
    K.table([("event", "3. 384 copies after one request, case A", lambda: scalars("A"), BOTH),
             ("event", "3. case B", lambda: scalars("B"), BOTH),
             ("control", "3. case C", lambda: scalars("C"), OWN),
             ("event", "3. case C, where the online pads read no digest", lambda: scalars("C", K.build(PADS)), OWN)])


main()
