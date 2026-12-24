"""Unaided Moulin: key generation and resharing with one rule of specs/moulin-unaided.md dropped, and moves that this file or the notes state as limits.

Run: python3 attacks-moulin-unaided-keys.py   (about three minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Real: all messages, ML-KEM, pads, tags, MACs, checks C1 to C12 as that program holds them, and the verifier.
Ideal: the engine. No move here lies about a value that the engine opens.
The coordinator is the adversary's in each move, and parties are honest unless a line says otherwise. Where a judge asks whether honest parties can still sign, it relays truly.
"The key" means that the adversary signs a message that nobody approved, for the stock verifier.
Applications are lists of consents, and a machine with two places, each on keys of its own, keeps one list for both. Order numbers and erasure are not played here.
"""
import dataclasses
import itertools
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

DIRECTION = K.Rule("the stream of Encrypt names its direction (3.2)",
                   ("channel", '"encrypt", self.sid, i, j)', '"encrypt", self.sid, min(i, j), max(i, j))'))
DISTINCT = K.Rule("a committee lists no key twice (1, C1)",
                  ("party", " and len(set(self.eks)) == self.N", ""))
QUORUM = K.Rule("an old party tests that S lists T indices (9, C1)",
                ("reshare", "len(S) >= old.T", "(not new or len(S) >= old.T)"))
NAMES = K.Rule("the consent of an old party names its own committee (1); here it names the share and the target alone",
               ("reshare", '(("reshare", old, newc, name) in place.told and', '(any(w[0] == "reshare" and w[2:] == (newc, name) and (w[1] == old or not new) for w in place.told) and'),
               ("reshare", 'place.spend(("reshare", old, newc, name))', 'place.spend(next(w for w in place.told if w[0] == "reshare" and w[2:] == (newc, name)))'))
QUOTIENT = K.Rule("the quotient mask (signing layer, 3.3); with no mask the opened vector is read as signed integers, and C10 has no range to test",
                  ("program", "s[1280:] + number(kappa_bits).scale(q)", "s[1280:]"),
                  ("signing", " or (t_tilde >= 2**20 * q).any()", ""),
                  ("signing", "return t_tilde % q", "return centred(t_tilde, P) % q"))
C9 = K.Rule("C9", ("deal", 'self.run.need(degree_below([got["c9/open"]] + got["c9/points"], self.T, P), "C9")', "pass"))
C11 = K.Rule("C11", ("deal", 'self.run.need(degree_below([at0] + points, self.T, q), "C11")', "pass"))
ANY_SIZE = K.build(K.Rule("corrupt parties take a set S of any size", ("reshare", " and len(S) >= old.T", "")))
NK, DEALT = 5895, 5901
TEXT = b"pay one coin"


def why(s):
    return "refused by " + ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if not s.places[i].corrupt) if any(s.aborts) else ""


def from_shares(held):
    """s1 from the shares modulo q that the adversary holds, as pairs of point and share."""
    return sum(w * s.sq % q for w, (_, s) in zip(K.lagrange([i for i, _ in held], q), held)) % q


def judge_signs(g, S, batches=2):
    """True if these signers get a signature that the stock verifier takes."""
    for _ in range(batches):
        s = g.open_batch(S).run(lie=K.onward)
        if not s.passed():
            return False, "its batch is " + why(s)
        for a in sorted(g.coord.batches[s.out[0]].att):
            if any(K.judge_valid(g.pk, TEXT, sig) for sig in g.sign(S, s.out[0], [a], K.framed(TEXT)).values()):
                return True, ""
    return False, "no attempt of %d batches signs" % batches


# ---- Two dealings under one pad

def weights(T, N, corrupt):
    """Weights on what shows, if a combination gives the sum of the honest dealers' values at 0. The unknowns are their coefficients."""
    honest = [i for i in range(1, N + 1) if i not in corrupt]
    at = lambda h, x, sign=1: {(h, k): sign * x**k % P for k in range(T)}
    shown = [("point", h, c, at(h, c)) for h in honest for c in corrupt] + [("difference", h, j, at(h, j) | at(j, h, -1)) for h, j in itertools.combinations(honest, 2)]
    rows = [[form.get((h, k), 0) for *_, form in shown] + [int(k == 0)] for h in honest for k in range(T)]
    pivots = []
    for col in range(len(shown)):
        r = next((r for r in range(len(pivots), len(rows)) if rows[r][col]), None)
        if r is not None:
            n = len(pivots)
            rows[n], rows[r] = rows[r], rows[n]
            rows[n] = [x * pow(rows[n][col], -1, P) % P for x in rows[n]]
            rows = [row if k == n else [(x - row[col] * y) % P for x, y in zip(row, rows[n])] for k, row in enumerate(rows)]
            pivots.append(col)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    return [(shown[col][:3], rows[n][-1]) for n, col in enumerate(pivots)]


def one_pad(b, T, N, corrupt):
    """Corrupt receivers open their own points. The difference of the two ciphertexts of an honest pair is free of the pad. The sum of the masks R follows, and K - R is public."""
    g, w = K.Group(b, "one pad", T, N, corrupt), weights(T, N, corrupt)
    while True:
        s = g.open_keygen().run(until=17)
        mem = {c: s.memory(c) for c in corrupt}
        if s.run().passed():
            break
    g.name = s.out[0]
    if w is None:
        return False, "no combination gives the masks"
    sealed = lambda i, j: K.unpack(s.message(2, i, "dealt")[j][:(44 * DEALT + 7) // 8], DEALT, P)
    R = sum(m["mpc"].at(m["mpc"].B.plain_at["R"]) for m in mem.values())
    for (kind, h, j), x in w:
        seen = sealed(h, j) - (mem[j]["run"]._pad(h, j, DEALT, 1301)[0] if kind == "point" else sealed(j, h))
        R = R + K.mul(seen[:NK] % P, x)
    return K.judge_key(g.pk, K.centred(K.unpack(s.got[17][0]["open"], NK + 2, P)[:1280] + R[:1280], P))


# ---- Resharing

def made(b, name, T, N, corrupt=(), cheat=None):
    g = K.Group(b, name, T, N, corrupt, cheat=cheat)
    g.keygen()
    return g


def listed_twice(b, keys=1):
    """All old parties are honest and move the key to 2 of 3. One corrupt host holds the places 1 and 2, on one key or on two.
    The test bars the first case alone. In the second the applications have confirmed two keys of one host, which then counts twice toward the bound."""
    old, host = made(b, "twice", 2, 3), K.place(b, 1, "twice/host", True, False)
    again = dataclasses.replace(host, i=2, told=[], shares={}, batches={}) if keys == 1 else K.place(b, 2, "twice/second key", True, False)
    again.build, again.corrupt, again.rand = b, True, K.Source("twice/again")
    new = K.Group(b, "twice/new", 2, 3, order=1, places=[host, again, K.place(b, 3, "twice/new/3", False, False)])
    s = old.open_reshare([1, 2], new).run()
    if not s.passed():
        return False, why(s)
    return K.judge_key(old.pk, from_shares([(p.i, p.shares[s.out[0]]) for p in (host, again)]))


def ghost(g, i, like):
    """A process of the adversary at the index of an honest party that takes no part. It has the public values, and guesses share and pairwise keys."""
    have = g[like].shares[g.name]
    p = dataclasses.replace(g[like], i=i, ek=g[i].ek, told=[], batches={},
                            shares={g.name: dataclasses.replace(have, i=i, keys={j: have.keys[i] if j == like else bytes(32) for j in range(1, g.com.N + 1) if j != i})})
    p.build, p.corrupt, p.rand = g[like].build, True, K.Source("ghost")
    return p


def short_set(b, g, h, S):
    """Party h alone consents to a move to a wholly corrupt target. Its new parties hold the masks, so the loading shows the weighted sum of the shares in S."""
    target, real = K.Group(b, "target of %d" % h, 2, 2, {1, 2}, order=h, cheat=ANY_SIZE), list(g.places)
    g.places = [p if p.corrupt or p.i == h else ghost(g, p.i, 4) for p in real]
    s = g.open_reshare(S, target, approve={h}).run(until=12, lie=K.onward)
    g.places = real
    if h in s.aborts:
        return None, "refused by %s at party %d" % (s.aborts[h], h)
    masks = sum(K.mul(s.memory(128 + j)["deal"].f, w) for j, w in zip((1, 2), K.lagrange([1, 2], P)))
    total, L = K.unpack(s.got[11][0]["load"], NK + 1301, P)[:NK] + masks, dict(zip(S, K.lagrange(S, P)))
    return K.mul((total - K.mul(g[4].shares[g.name].sh, L[4])) % P, pow(L[h], -1, P)), ""


def one_consent(b, S):
    g = made(b, "short", 3, 4, {4}, ANY_SIZE)
    got, remark = short_set(b, g, 1, S)
    return got is not None and judge_share(g, 1, got), remark


def judge_share(g, i, got):
    return bool((got == g[i].shares[g.name].sh).all())


def two_consents(b):
    g = made(b, "short", 3, 4, {4}, ANY_SIZE)
    (one, remark), (two, _) = short_set(b, g, 1, [1, 4]), short_set(b, g, 2, [2, 4])
    if one is None:
        return False, remark
    key = sum(K.mul(x, w) for x, w in zip((one, two, g[4].shares[g.name].sh), K.lagrange([1, 2, 4], P)))
    return K.judge_key(g.pk, K.centred(key[:1280], P))


def name_alone(b, lie, as_second=False):
    """A machine has place 1 in a committee of 2 of 3 with one cheater, and place 1 in a second committee with two. These two report the name of their sharing,
    and the application consents to move the sharing of this name from the second committee to a target of the cheaters. The cheater of the first committee is the other dealer.
    With as_second the place that holds the first key is started on the committee of the consent."""
    first, second = made(b, "first", 2, 3, {3}), made(b, "second", 2, 3, {2, 3})
    target = K.Group(b, "cheaters", 2, 2, {1, 2}, order=1)
    first[1].told = second[1].told
    second[1].told.append(("reshare", second.com, target.com, first.name if lie else second.name))
    s = first.open_reshare([1, 3], target, approve=())
    if as_second:
        s.start(1, first[1], lambda: b.reshare.reshare(first[1], "old", first.task, second.com, *first.told[2:]))
    if not s.run().passed():
        return False, why(s)
    target.name = s.out[0]
    sid, live = target.batch([1, 2])
    good = [a for a in live if any(K.judge_valid(first.pk, TEXT, sig) for sig in target.sign([1, 2], sid, [a], K.framed(TEXT)).values())]
    return bool(good), "%d of %d attempts of the target sign under the first key" % (len(good), len(live))


def one_approval(move, approve):
    """2 of 3 with party 2 corrupt. At most party 1 approves, and party 3 is never asked."""
    g = made(WHOLE, "approval", 2, 3, {2})
    if move:
        target = K.Group(WHOLE, "approval/target", 2, 2, {1, 2}, order=1)
        s = g.open_reshare([1, 2], target, approve).run()
        return (K.judge_key(g.pk, from_shares([(p.i, p.shares[s.out[0]]) for p in target.places])), "") if s.passed() else (False, why(s))
    sid, live = g.batch([1, 2])
    s = g.open_sign([1, 2], sid, live, K.framed(TEXT), approve).run()
    return s.passed() and any(K.judge_valid(g.pk, TEXT, o["sig"]) for o in s.out[0].values() if o["sig"]), why(s)


def standing(state):
    """Party 1 of 2 of 3 consents to a move, and the target is given up. Later the places of the target and party 2 fall.
    By then the session of party 1 waits in round 0, or its consent is unspent, or the application has ended the session."""
    g, target = made(WHOLE, "standing", 2, 3), K.Group(WHOLE, "standing/target", 2, 2, order=1)
    if state == "unspent":
        g[1].told.append(("reshare", g.com, target.com, g.name))
    else:
        s = g.open_reshare([1, 2], target, approve={1})
        assert s.aborts == {2: "C1"}
    for p in [g[2]] + target.places:
        p.corrupt = True
    if state == "waits":
        g[2].told.append(("reshare", g.com, target.com, g.name))
        s.start(2, g[2], lambda: WHOLE.reshare.reshare(g[2], "old", *g.told))
    else:
        s = g.open_reshare([1, 2], target, approve=())
    if not s.run().passed():
        return False, why(s)
    return K.judge_key(g.pk, from_shares([(p.i, p.shares[s.out[0]]) for p in target.places]))


# ---- False shares

def posing(g):
    """A wholly corrupt committee with a key of its own, which it files under the public key of g."""
    x = made(WHOLE, "impostor", 2, 2, {1, 2})
    for p in [x.coord] + x.places:
        p.shares[x.name] = dataclasses.replace(p.shares[x.name], rho=g.public.rho, t=g.public.t, img=g.public.img)
    return x


def key_file(g, S):
    """A valid key file of g from these signers, who all consent to it, or None, with the refusal."""
    Mp, (sid, live) = WHOLE.party.key_file(g.com, g.name, g.public.rho, g.public.t), g.batch(S, 8)
    s = g.open_sign(S, sid, live, Mp).run()
    return next((o["sig"] for o in s.out.get(0, {}).values() if o["sig"] and K.judge_file(g.pk, Mp, o["sig"])), None), why(s)


def impostor(ask, misled=0):
    """The impostor deals to honest new parties. If misled names a size N, it deals to the places of the true committee of 2 of N, where party 2 cheats and party 1 alone among the honest ones takes part.
    These two then deal the false sharing on. With ask, the application of a new party first wants a valid key file on the old committee and share."""
    g = made(WHOLE, "true", 2, 3)
    old, S = posing(g), [1, 2]
    if misled:
        held = K.Group(WHOLE, "held", 2, misled, {2}, order=1)
        g.reshare([1, 2], held)
        real = list(held.places)
        held.places = real[:2] + [K.place(WHOLE, i, "stand-in", True, False) for i in range(3, misled + 1)]
        for p, o in zip(held.places[2:], real[2:]):
            p.ek = o.ek
        s = old.open_reshare([1, 2], held).run()
        if not s.passed():
            return False, "the false dealing is " + why(s)
        old, held.name = held, s.out[0]
    if ask and not key_file(old, S)[0]:
        return False, "the old committee has no valid key file"
    new = K.Group(WHOLE, "new", 2, 3, order=2)
    old.reshare(S, new)
    good, remark = judge_signs(new, [1, 2])
    return judge_holders(new, True) == 3 and not good, remark


def judge_holders(g, marked=False):
    return sum(g.name in p.shares and (p.shares[g.name].mark or not marked) for p in g.places if not p.corrupt)


def planted(write):
    """A move to 2 of 3 with party 3 corrupt. The coordinator lets party 1 store and keeps the reply of step 6 from party 2. A write to the store of party 1 sets the mark, and its application then consents to the file."""
    old, new = made(WHOLE, "mark", 2, 3), K.Group(WHOLE, "mark/new", 2, 3, {3}, order=1)
    old.open_reshare([1, 2], new).run(until=19, lie=lambda rno, to, reply: None if (rno, to) == (18, 130) else reply)
    new.name = next(iter(new[3].shares))
    new[3].shares[new.name].mark, new[1].shares[new.name].mark = True, write
    file, remark = key_file(new, [1, 3])
    return bool(file) and judge_holders(new) < new.com.T, remark or "honest holders: %d" % judge_holders(new)


def false_points(b, modulus, to):
    """Party 3 of 2 of 3 adds 1 to the points that it deals, modulo P or modulo q. Toward one receiver they leave the polynomial. Toward all, itself included, they lie on one with another value at 0.
    Gives whether a key is stored on which the honest parties cannot sign, and whether their move then makes a committee that signs."""
    g, cut, one = K.Group(b, "points", 2, 3, {3}), (44 * DEALT + 7) // 8, np.ones(DEALT if modulus == P else 1301, dtype=np.int64)
    while True:
        s = g.open_keygen().run(until=2)
        data, deal = dict(s.message(2, 3, "dealt")), s.memory(3)["deal"]
        for j in to - {3}:
            data[j] = K.shifted(data[j][:cut], one) + data[j][cut:] if modulus == P else data[j][:cut] + K.shifted(data[j][cut:], one, q)
        if 3 in to:
            deal.own = ((deal.own[0] + 1) % P, deal.own[1]) if modulus == P else (deal.own[0], (deal.own[1] + 1) % q)
        s.put(2, 3, "dealt", data)
        if "C10" not in s.run(lie=K.onward).aborts.values():
            break
    if not s.passed():
        return False, why(s)
    g.name = s.out[0]
    good, remark = judge_signs(g, [1, 2])
    new = K.Group(b, "points/new", 2, 3, order=1)
    move = g.open_reshare([1, 2], new).run(lie=K.onward)
    new.name = move.out.get(0)
    mended = move.passed() and judge_signs(new, [1, 2])[0]
    return not good and mended == (modulus == q), remark + ("" if move.passed() else "; their move is " + why(move))


# ---- The public key

def quotient(b):
    """Nobody is corrupt. The coordinator reads the opened vector as integers and fits s1 by least squares at each complex root of X^256 + 1."""
    g = K.Group(b, "quotient", 2, 3)
    s = g.keygen()
    opened = K.unpack(s.got[27][0]["key/y"], 3 * 520, P)[24:]
    t = K.centred(WHOLE.field.INTT_P(opened.reshape(256, 6).T), P)
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    A, t = (np.fft.fft(x * twist) for x in (K.centred(WHOLE.signing.matrix(g.public.rho).coef, q), t))
    fit = np.stack([np.linalg.lstsq(A[:, :, k], t[:, k], rcond=None)[0] for k in range(256)], axis=1)
    return K.judge_key(g.pk, np.rint((np.fft.ifft(fit) / twist).real).astype(np.int64))


def restarts(name, bits, choose=True):
    """The coordinator sees the seed of the matrix in round 24, and ends the run unless the low bits of rho are zero. Each run takes a consent. Gives the key and the runs until 1, 2 and 3 bits were zero."""
    g, runs, first = K.Group(WHOLE, name, 2, 3), 0, {}
    while True:
        s, runs = g.open_keygen().run(until=24), runs + 1
        rho = WHOLE.signing.rho_from(K.unpack(s.reply(0)["seed/y"], 12, P))
        first = {k: runs for k in (1, 2, 3) if rho[0] % 2**k == 0} | first
        if (not choose or rho[0] % 2**bits == 0) and s.run().passed():
            g.name = s.out[0]
            return g.pk, first


def chosen_bits(choose, groups=12):
    keys = K.each([lambda k=k: restarts("restarts %d" % k, 3, choose) for k in range(groups)], 2)
    zero = sum(pk[0] % 8 == 0 for pk, _ in keys)
    return zero == groups, "%d of %d keys" % (zero, groups) + (", after %.1f, %.1f and %.1f runs on average for 1, 2 and 3 bits" % tuple(np.mean([f[k] for _, f in keys]) for k in (1, 2, 3)) if choose else "")


def last_echo(ask, helps=False):
    """Party 3 of 2 of 3 gives a true tag in the last echo to party 1 alone, and reports the key beside it. A key file needs two marks, so party 3 decides whether one exists.
    With ask, the verifier wants to see this file. An application approves no move before it has seen one."""
    g = K.Group(WHOLE, "echo", 2, 3, {3})
    while True:
        s = g.open_keygen().run(until=30)
        if not s.aborts:
            break
    value, tags = s.message(30, 3, "stored")
    s.put(30, 3, "stored", (value, tags | {2: bytes(32)}))
    g.name = s.run().out[0]
    reports, (file, remark) = [i for i in (1, 2, 3) if i in s.out], key_file(g, [1, 3] if helps else [1, 2])
    if len(reports) < g.com.T or ask and not file:
        return False, "the verifier takes no key"
    return judge_signs(g, [1, 2])[0] and not file, "reports from %s; parties 1 and 2 sign messages; %s" % (reports, "their key file is " + remark if remark else "a key file exists")


def main():
    whole = lambda *r: K.build(*r)
    KEY, SHARE = ("the key", "no key"), ("the share of party 1", "no share")
    LOST, SPOILED = ("the honest parties can neither sign nor move the key", "no false share"), ("the honest parties cannot sign, and a move mends this", "no false share")
    FALSE, NO_FILE = ("marked shares that sign nothing", "no share"), ("a key in use with no key file", "no such key")
    direction, distinct, quorum, names = whole(DIRECTION), whole(DISTINCT), whole(QUORUM), whole(NAMES)
    rows = [("event", "no direction in the stream, 2 of 3, party 2 corrupt", lambda: one_pad(direction, 2, 3, {2}), KEY),
            ("event", "the same, 3 of 5, parties 1 and 4 corrupt", lambda: one_pad(direction, 3, 5, {1, 4}), KEY),
            ("control", "the same, 2 of 3, party 3 corrupt", lambda: one_pad(direction, 2, 3, {3}), KEY),
            ("control", "all rules, 2 of 3, party 2 corrupt", lambda: one_pad(WHOLE, 2, 3, {2}), KEY),
            ("control", "all rules, 3 of 5, parties 1 and 4 corrupt", lambda: one_pad(WHOLE, 3, 5, {1, 4}), KEY),
            ("event", "no test on distinct keys, one host at two places of 2 of 3", lambda: listed_twice(distinct), KEY),
            ("control", "all rules", lambda: listed_twice(WHOLE), KEY),
            ("event", "limit: the same host on two confirmed keys, which counts twice", lambda: listed_twice(WHOLE, 2), KEY),
            ("event", "no test on the size of S at old parties, 3 of 4 with one cheater, one consent", lambda: one_consent(quorum, [1, 4]), SHARE),
            ("event", "the same, two consents to two targets", lambda: two_consents(quorum), KEY),
            ("control", "all rules, one consent", lambda: one_consent(WHOLE, [1, 4]), SHARE),
            ("control", "all rules, one consent, the adversary plays an absent third dealer", lambda: one_consent(WHOLE, [1, 2, 4]), SHARE),
            ("event", "a consent names share and target alone, two liars report the name of the first key", lambda: name_alone(names, True), ("signatures", "none")),
            ("control", "the same, they report their own name", lambda: name_alone(names, False), ("signatures", "none")),
            ("control", "all rules, they report the name of the first key", lambda: name_alone(WHOLE, True), ("signatures", "none")),
            ("control", "the same, and the place is started on the second committee, which does not list its key", lambda: name_alone(WHOLE, True, True), ("signatures", "none")),
            ("event", "no quotient mask, nobody corrupt", lambda: quotient(whole(QUOTIENT)), KEY),
            ("control", "all rules", lambda: quotient(WHOLE), KEY),
            ("event", "no C9, false points modulo P to one receiver", lambda: false_points(whole(C9), P, {1}), LOST),
            ("event", "no C9, another mask modulo P to all", lambda: false_points(whole(C9), P, {1, 2, 3}), LOST),
            ("control", "all rules, one receiver", lambda: false_points(WHOLE, P, {1}), LOST),
            ("control", "all rules, all receivers", lambda: false_points(WHOLE, P, {1, 2, 3}), LOST),
            ("event", "no C11, false points modulo q to one receiver", lambda: false_points(whole(C11), q, {1}), SPOILED),
            ("event", "no C11, another mask modulo q to all", lambda: false_points(whole(C11), q, {1, 2, 3}), SPOILED),
            ("control", "all rules, one receiver", lambda: false_points(WHOLE, q, {1}), SPOILED),
            ("control", "all rules, all receivers", lambda: false_points(WHOLE, q, {1, 2, 3}), SPOILED),
            ("event", "limit: one honest approval of a message beside T - 1 cheaters", lambda: one_approval(False, {1}), ("a signature", "none")),
            ("control", "no honest approval", lambda: one_approval(False, ()), ("a signature", "none")),
            ("event", "limit: one honest approval of a move to cheaters", lambda: one_approval(True, {1}), KEY),
            ("control", "no honest approval", lambda: one_approval(True, ()), KEY),
            ("event", "limit: a session that waits is a standing consent", lambda: standing("waits"), KEY),
            ("event", "limit: so is an unspent consent", lambda: standing("unspent"), KEY),
            ("control", "the application has ended the session, and the adversary opens another", lambda: standing("ended"), KEY),
            ("event", "limit: a corrupt committee deals under another's key", lambda: impostor(False), FALSE),
            ("event", "the same through one misled party of the true committee of 2 of 2", lambda: impostor(False, 2), FALSE),
            ("control", "2 of 3, where a second honest place takes no part", lambda: impostor(False, 3), FALSE),
            ("control", "the application asks for a key file", lambda: impostor(True), FALSE),
            ("control", "the same, misled party", lambda: impostor(True, 2), FALSE),
            ("event", "outside the model: a mark is written to the store of the one honest holder", lambda: planted(True), ("a valid key file", "no key file")),
            ("control", "no write", lambda: planted(False), ("a valid key file", "no key file")),
            ("event", "limit: the coordinator restarts key generation until three bits of the key are zero", lambda: chosen_bits(True), ("all are zero", "not all are zero")),
            ("control", "no restart", lambda: chosen_bits(False), ("all are zero", "not all are zero")),
            ("event", "the verifier asks for no key file, one true tag in the last echo, and the cheater leaves", lambda: last_echo(False), NO_FILE),
            ("control", "it asks, and the cheater leaves", lambda: last_echo(True), NO_FILE),
            ("control", "it asks, and the cheater helps to sign the file", lambda: last_echo(True, True), NO_FILE)]
    K.table(rows)
    for T, N in ((2, 3), (3, 5), (4, 7), (7, 10)):
        sets = list(itertools.combinations(range(1, N + 1), T - 1))
        good = [C for C in sets if weights(T, N, C) is not None]
        assert good == [C for C in sets if sum(math.prod(h - c for c in C) for h in range(1, N + 1)) % P == 0]
        print("corrupt sets of T - 1 parties for which one pad on two dealings gives the masks, %d of %d: %d of %d" % (T, N, len(good), len(sets)))


main()
