"""Unaided Moulin: the four online rounds with one rule of specs/moulin-unaided.md dropped, with a cheater, and with one fault at an honest signer.

Run: python3 attacks-moulin-unaided-online.py   (about four minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Real: key generation, batches, all messages, pads, MACs, the test and the cover. Ideal: the engine.
The coordinator is the adversary's, but for the plays on one cheater and on the key set, where it is honest. Signers are honest unless a line says otherwise. "The key" means that the adversary signs a message that nobody approved, for the stock verifier.
The birthday forgery runs on a cut challenge: SampleInBall reads only the first bits of the hash, at the signers and at the verifier, which is otherwise that of FIPS 204.
Key sets: 0 is the standard key, 1 and 2 are the lopsided key for up to 32 and 128 signers, and 3 is the standard key with narrower dithers.
"""
import hashlib
import itertools
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

ENTRIES = K.Rule("no rule: a request keeps its attempts entry by entry, where the program keeps them by number",
                 ("online", "return (yield from _rounds(b, {a: b.att.pop(a) for a in which if a in b.att}, Mp))",
                  "att = {(k, a): dict(b.att[a]) for k, a in enumerate(which)}\n    [b.att.pop(a, None) for a in which]\n    return (yield from _rounds(b, att, Mp))"),
                 ("online", "counted(list(att))", "counted([a for _, a in att])"))
RISES = K.Rule("the list rises strictly (8, C12)", ("online", " and which == sorted(set(which))", ""))
DIGITS = K.Rule("the digit rows enter the masked check (8, round 3)", ("online", 'at["W"].check_shares(W[a].reshape(256, 3)).sum(axis=0) + ', ""))
ROWS = K.Rule("the cover sums 429 rows (8, round 4); here it sums 428", ("online", "mul(_V[None], delta.T[:, None, :])", "mul(_V[None, :, :428], delta.T[:, None, :428])"))
FILE = "key_file(share.committee, share.name, share.rho, share.t)"
NAMES = {"batch and sharing": "w[1:4] == (sid, Mp, %s)" % FILE, "sharing": "w[2:4] == (Mp, %s)" % FILE, "key": "(w[2], w[4]) == (Mp, share.rho)", "message": "w[2] == Mp"}
consent = lambda what: K.Rule("C12 compares batch and sharing of a consent (1; 8), where the second program compares the batch alone; here it compares the message and: " + what,
                              ("online", "def willing(", "def consent(place, sid, share, Mp):\n    return next((w for w in place.told if w[0] == 'sign' and %s), None)\n\n\ndef willing(" % NAMES[what]),
                              ("online", '("sign", sid, Mp) not in place.told', "not consent(place, sid, share, Mp)"),
                              ("online", 'place.spend(("sign", sid, Mp))', "place.spend(consent(place, sid, b.share, Mp))"))
KEY_SET = K.Rule("both committees have the same key set (9, C1)", ("reshare", " and newc.key_set == old.key_set", ""))
NONCE_LOST = K.Rule("a fault: the response loses its nonce", ("signing", "return (y + fips.polymul(c, s1)) % q", "return fips.polymul(c, s1) % q"))
NOT_SPENT = K.Rule("a fault: the act that spends an attempt is lost", ("online", "b.att.pop(a) for a in which", "dict(b.att[a]) for a in which"))
MASK_LOST = K.Rule("a fault: the loading loses its mask", ("batch", "[run.S.index(run.idx)]) - M) % P", "[run.S.index(run.idx)])) % P"))
cut = lambda bits: K.Rule("no rule: the challenge reads %d bits" % bits, ("fips204", "s = H(ct, 8 + 1024)", "s = H(ct[:%d], 8 + 1024)" % (bits // 8)))
TEXT = b"pay one coin"
MP = K.framed(TEXT)
sg, fips = WHOLE.signing, WHOLE.fips204


def ready(b, name, T, N, S, corrupt=(), n_a=4):
    g = K.Group(b, name, T, N, corrupt, cheat=WHOLE)
    g.keygen()
    return (g, *g.batch(S, n_a))


def why(s):
    return ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if not s.places[i].corrupt)


def summed(s, rno):
    """The sum of the messages of an online round."""
    return sum(s.values(rno, i, "online-%d" % rno) for i in s.sent[rno] if i) % P


def divide(z, c):
    return K.stock.divide(z.reshape(5, 256), c)


# ---- An attempt listed twice

def twice(b):
    """The second entry gets a false W and so another challenge, and both entries get one reply to the masked check, so their covers are equal."""
    g, sid, live = ready(b, "twice", 2, 3, [1, 2])
    s = g.open_sign([1, 2], sid, [live[0]] * 2, MP)
    if any(s.aborts):
        return False, "refused by " + why(s)

    def lie(rno, to, reply):
        v = K.unpack(reply["online-%d" % rno], {1: 1536, 2: 2, 3: 6}[rno], P)
        v = np.concatenate([v[:768], (v[768:] + 1024) % P]) if rno == 1 else np.tile(v[:3], 2) if rno == 3 else v
        return {"online-%d" % rno: K.pack(v, P)}
    if len(s.values(1, 1, "online-1")) == 768:
        return False, "the request holds one attempt"
    s.run(until=4, lie=lie)
    (c1, c2), (z1, z2) = [p[3] for p in s.memory(0)["pick"].values()], summed(s, 4).reshape(2, 1280)
    return K.judge_key(g.pk, divide(K.centred(z1 - z2, P) % q, c1 - c2))


# ---- The opened commitment

def sum_for(b, at, A, w1):
    """A reply W on which Pick takes the offset 0 and these high bits: all scores of this offset are zero."""
    t0, t1 = A.shifts
    w = (1024 * w1 - t0[0] - t1[0] - b.signing.rd(A.abar(at["y_pub"])).ravel()) % 2**14
    return w[0::2] + (w[1::2] << 21)


def late_choice(b, bits, n_a):
    """The coordinator sees the true W. It hashes the approved message with high bits of its choice, and other messages with the true high bits, until two challenges meet.
    It returns the W that gives this challenge, and the response serves the other message. With bits = 0 it takes the first choice and the challenge is whole.
    Gives the attempts, the responses that opened, the forgeries and the candidate challenges on both lists."""
    g, sid, live = ready(b, "late %d" % bits, 2, 3, [1, 2], n_a=n_a)
    A, tr, mu = g.coord.batches[sid].A, fips.H(g.pk, 64), fips.mu_of(g.pk, MP)
    chosen, hashes, forged, opened, n = {}, 0, 0, 0, itertools.count()
    high = lambda k: np.frombuffer(hashlib.shake_128(b"%d" % k).digest(768), np.uint8)
    for a in live:
        s = g.open_sign([1, 2], sid, [a], MP)
        at = s.memory(0)["att"][a]
        wt = sg.Unpack(summed(s, 1), A, at["y_pub"])
        k = int(np.argmin(sg.scores(A, wt)))
        w1 = ((wt + A.shifts[0][k % 512] + A.shifts[1][k // 512]) % 2**14 + 512) % 2**14 // 1024
        true, others = fips.w1Encode(w1), {}
        while True:
            i = next(n)
            ct, other = fips.H(mu + high(i).tobytes(), 48)[:bits // 8 or 48], b"not approved %d" % i
            ct2 = fips.H(fips.H(tr + K.framed(other), 64) + true, 48)
            chosen[ct], others[ct2[:bits // 8]], hashes = i, (other, ct2), hashes + 2
            met = ct if not bits or ct in others else ct2[:bits // 8] if ct2[:bits // 8] in chosen else None
            if met and (sg.autocorr(b.fips204.SampleInBall(met))[1:] ** 2).sum() <= 1250:
                break
        raw = high(chosen[met]).astype(np.int64)
        W = sum_for(b, at, A, np.stack([raw & 15, raw >> 4], axis=1).ravel())
        s.run(until=4, lie=lambda rno, to, reply: {"online-1": K.pack(W, P)} if rno == 1 else reply)
        c, z = s.memory(0)["pick"][a][3], (summed(s, 4) % q).reshape(5, 256)
        full = K.centred(z + sg.offset(k) + at["y_pub"][:5], q)
        gap = fips.HighBits(fips.matvec(A.hat, full) - fips.polymul(c, fips.Power2Round(g.public.t)[0] << fips.D)).ravel() != w1
        opened += int(np.abs(full).max() < fips.GAMMA1 and gap.sum() <= fips.OMEGA)
        if bits:
            other, ct2 = others[met]
            sig = b.signing.Assemble(z, (k, w1.reshape(6, 256), ct2, c), at["y_pub"][:5], A, g.public.t, K.framed(other))
            if sig and b.fips204.Verify_internal(g.pk, K.framed(other), sig):
                forged, chosen = forged + 1, {}         # each forgery starts with empty lists
    return len(live), opened, forged, hashes


# ---- The number of cover rows

def vanishing(points):
    f = [1]
    for j in points:
        f = [(x - j * y) % P for x, y in zip([0] + f, f + [0])]
    return np.array(f)


def two_roots(b):
    """Party 2 of two signers is corrupt, and the attempt is rejected, so its check value is uniform. With the chance printed below it is not zero and Ext vanishes at two rows.
    The judge stands in for this draw: it moves the reply so that Ext vanishes at the rows 5 and 9 alone, and tells the adversary these two numbers.
    The polynomial that vanishes at the other rows below 429 then takes the cover off two sums."""
    g, sid, live = ready(b, "rows", 2, 3, [1, 2], {2}, 8)
    g[2].build = b
    want, f = np.array([(x - 5) * (x - 9) % P for x in (1, 2, 3)]), vanishing(j for j in range(1, 429) if j not in (5, 9))
    for a in live:
        s = g.open_sign([1, 2], sid, [a], MP).run(until=3)
        mine, its = s.memory(2), K.judge_memory(s, 1)
        check = (summed(s, 3) + mine["att"][a]["cover"].m[:3, 0] + its["att"][a]["cover"].m[:3, 0]) % P
        if check.any():
            s.step(lambda rno, to, reply: {"online-3": K.shifted(reply["online-3"], want - check)})
            c = mine["pick"][a][3]
            seen = (summed(s, 4) - sg.response_share(mine["att"][a]["y"], c, mine["b"].s1).ravel()) % P
            truth = sg.response_share(its["att"][a]["y"], c, its["b"].s1).ravel()
            got = [K.mul(f, seen[427 * k:427 * k + 427]).sum() % P == K.mul(f, truth[427 * k:427 * k + 427]).sum() % P for k in (0, 1)]
            return all(got), "%d of 2" % sum(got)


def root_chance(n, p):
    """The share of triples whose extension is not zero and vanishes at two of n points."""
    hits = sum(sum((a + b * x + c * x * x) % p == 0 for x in range(1, n + 1)) == 2 for a, b, c in itertools.product(range(p), repeat=3))
    assert hits == math.comb(n, 2) * (p - 1)
    return hits / p**3


# ---- Consents

def word(g, sid):
    """The consent to sign in this batch, as the application records it."""
    return ("sign", sid, MP, WHOLE.party.key_file(g.com, g.name, g.public.rho, g.public.t), g.public.rho)


def spent(g, S, sid, live):
    s = g.open_sign(S, sid, live, MP, approve=()).run()
    return s.passed() and any(o["sig"] and K.judge_valid(g.pk, TEXT, o["sig"]) for o in s.out[0].values()), "refused by " + why(s) if s.aborts else ""


def pooled(b):
    """2 of 3, nobody corrupt. Party 1 consents in a batch of the signers 1 and 2, party 3 in one of 2 and 3, and party 2 never. The request runs in a batch of 1 and 3."""
    g, first, _ = ready(b, "pooled", 2, 3, [1, 2])
    (second, _), (third, live) = g.batch([2, 3]), g.batch([1, 3])
    g[1].told.append(word(g, first))
    g[3].told.append(word(g, second))
    return spent(g, [1, 3], third, live)


def other_key(b):
    """A machine has place 1 under two keys, each 2 of 3 with party 2 corrupt. Its application consents in a batch of the second key, and the request runs in one of the first."""
    (g, sid, live), (h, other, _) = ready(b, "first key", 2, 3, [1, 2], {2}), ready(b, "second key", 2, 3, [1, 2], {2})
    g[1].told = h[1].told
    h[1].told.append(word(h, other))
    return spent(g, [1, 2], sid, live)


def older_list(b):
    """A key moves from 2 of 3 with party 2 corrupt to 3 of 3, and one machine has place 1 in both. Its consent in a batch of the new committee is spent at the old place, which is not yet erased."""
    (g, sid, live), new = ready(b, "older", 2, 3, [1, 2], {2}), K.Group(b, "older/new", 3, 3, order=1)
    g.reshare([1, 2], new)
    g[1].told = new[1].told
    new[1].told.append(word(new, new.batch([1, 2, 3])[0]))
    return spent(g, [1, 2], sid, live)


# ---- One cheater

def spoil(rno):
    """Party 3 of three signers adds uniform values to its message in this round. In round 1 it puts the packed form of a uniform vector in place of its part of w.
    After a rejection the last sum is uniform modulo P, and so it is here."""
    g = K.Group(WHOLE, "spoil", 3, 4, {3})
    g.keygen()
    s = g.open_batch([1, 2, 3], 8).run(until=18)
    own = dict(zip(s.memory(3)["live"].tolist(), s.memory(3)["w"]))
    sid, live = s.run().out[0], sorted(own)
    good, refused, open_, rng = 0, 0, 0, np.random.default_rng(rno)
    for a in live:
        s = g.open_sign([1, 2, 3], sid, [a], MP).run(until=rno or 4)
        if rno:
            name = "online-%d" % rno
            v = s.values(rno, 3, name)
            s.put(rno, 3, name, K.pack((v + (sg.Pack(rng.integers(0, q, 1536)) - own[a] if rno == 1 else rng.integers(0, P, len(v)))) % P, P))
        out = s.run().out[0][a]
        good, refused = good + bool(out["sig"] and K.judge_valid(g.pk, TEXT, out["sig"])), refused + len(s.aborts)
        open_ += abs(out["total"].std() / P - 12**-0.5) > 0.03
    return good == refused == open_ == 0, "of %d attempts %d sign and %d end in a sum that is not spread over [0, P); %d aborts" % (len(live), good, open_, refused)


# ---- One fault

def faulty(rule, corrupt, name, hit=(1,)):
    g = K.Group(WHOLE, name, 3, 3, corrupt)
    g.keygen()
    for i in hit:
        g[i].build = K.build(rule)
    return g, {j: g[j].shares[g.name].keys[1] for j in corrupt}


def nonce_lost(corrupt, hit=(1,)):
    """On an accepted attempt the covers cancel, and the sum less the cheaters' responses is c times the batch shares of the faulty parties.
    Beside a good signer the judge hands over that signer's batch share of s1, and not its share of the nonce."""
    g, _ = faulty(NONCE_LOST, corrupt, "nonce", hit)
    sid, live = g.batch([1, 2, 3], 8)
    for a in live:
        s = g.open_sign([1, 2, 3], sid, [a], MP).run(until=4)
        c, mem = s.memory(0)["pick"][a][3], [s.memory(j) for j in corrupt]
        handed = [K.judge_memory(s, j)["b"].s1 for j in {1, 2, 3} - set(corrupt) - set(hit)]
        seen = (summed(s, 4) - sum(sg.response_share(m["att"][a]["y"], c, m["b"].s1).ravel() for m in mem) - sum(fips.polymul(c, x).ravel() for x in handed)) % P
        part = divide(K.centred(seen, P) % q, c)
        if part is not None and K.judge_key(g.pk, part + sum(m["b"].s1 for m in mem) + sum(handed)):
            return True
    return False


def mask_lost(corrupt):
    """The loading of party 1, less the pads that the cheaters know, is its weighted share. Beside a good signer the judge hands over that signer's weighted share, and not its pairwise key."""
    g, keys = faulty(MASK_LOST, corrupt, "mask")
    s = g.open_batch([1, 2, 3]).run(until=17)
    mem, sent = s.memory(0), s.values(17, 1, "load")
    own = (sent - K.pad(1, [1, 2, 3], keys, len(sent), P, "load", mem["dg"], mem["lw"]))[:1280] % P
    return K.judge_key(g.pk, K.centred(own + sum(K.mul(g[j].shares[g.name].sh[:1280], w) for j, w in zip((2, 3), K.lagrange([1, 2, 3], P)[1:])), P))


def outsider(hit):
    """Nobody is corrupt but the coordinator, which asks for two approved messages on one attempt. An outsider sees two signatures. They differ by (c - c') s1 and by two offsets, which it tries."""
    g, _ = faulty(NOT_SPENT, (), "spent", hit)
    g.coord.build = K.build(NOT_SPENT)
    sid, live = g.batch([1, 2, 3], 8)
    for a in live:
        runs = [g.open_sign([1, 2, 3], sid, [a], K.framed(text)).run() for text in (TEXT, b"pay two coins")]
        if runs[1].aborts:
            return False, "refused by " + why(runs[1])
        if all(s.out[0][a]["sig"] for s in runs):
            (c, z), (d, y) = ((fips.SampleInBall(ct), z) for ct, z, _ in (K.stock.sig_decode(s.out[0][a]["sig"]) for s in runs))
            s1, unit = divide(z - y, c - d), K.stock.divide(np.eye(256, dtype=np.int64)[0], c - d)
            turns = np.stack([K.stock.mul(sg.offset(k)[0], unit) for k in range(512)])
            for p in (0, 1):
                near = np.abs(K.centred(s1[p, :4] - turns[:, None, :4] + turns[None, :, :4], q)).max(axis=2) <= 4
                s1[p] = K.centred(s1[p] - turns[np.argwhere(near)[0][0]] + turns[np.argwhere(near)[0][1]], q)
            return K.judge_key(g.pk, s1)
    return False


# ---- The key set

UNIT = 6 * 472_433_829_120


SETS = {"0, up to 40 signers": (WHOLE.params.SMALL, 0.05226282), "0, from 41 signers": (WHOLE.params.LARGE, 0.06271583), "1": (WHOLE.params.LOP_SMALL, 0.04283114), "2": (WHOLE.params.LOP_LARGE, 0.05908816)}
gram = lambda s, g: (g**2 * np.stack([sg.autocorr(p) for p in s])).sum(axis=0)


def gap(s, stored, ps, c):
    """What v holds beside 6 sigma^2 theta + E + r: the stored autocorrelation as this parameter set reads it, against that of the scaled key."""
    f = 2 * sg.autocorr(c)
    f[0] = 49
    return -12 * int(f @ (stored * (1 if ps.lopsided else ps.g[0]**2) - gram(s, ps.by_poly(ps.g))))


def over_keys(first, name):
    """In the clear, for eight keys of the first set and 100 challenges that pass the filter."""
    rng, (ps, B), home = np.random.default_rng(first), SETS[name], WHOLE.params.select(2, first)
    cs = (fips.SampleInBall(rng.bytes(48)) for _ in itertools.count())
    cs, errs, over = list(itertools.islice((c for c in cs if (sg.autocorr(c)[1:] ** 2).sum() <= 1250), 100)), [], 0
    for _ in range(8):
        signs = lambda n, w: (rng.choice([-1, 1], (n, 256, len(w))) @ np.array(w)) // 2
        s = np.concatenate([signs(5, (1, 2, 4, 8, 15)), signs(6, (1, 1, 2, 2))]) if first else rng.integers(-4, 5, (11, 256))
        stored = gram(s, home.by_poly(home.g if first else (1, 4)))
        errs.append([gap(s, stored, ps, c) / UNIT for c in cs])
        over += sum(np.linalg.norm(2 * ps.by_poly(ps.g) * K.stock.zmul(c, s)) > B * math.sqrt(UNIT / 6) for c in cs)
    errs = np.array(errs)
    return "key of set %d under set %s: the log of the accept chance is off by %s2^%.1f in the mean, with deviation 2^%.1f over keys and 2^%.1f over challenges; the shift exceeds B in %d of 800 cases" % (
        first, name, "-" * bool(errs.mean() < 0), math.log2(abs(errs.mean())), math.log2(errs.mean(axis=1).std()), math.log2(errs.std(axis=1).mean()), over)


def other_set(b, first, second):
    """Nobody is corrupt. The key moves to a committee with another key set and signs there. The judge takes E + r and the nonce from the signers' shares, and compares the opened v with its true value."""
    g, new = K.Group(b, "set %d" % first, 2, 3, key_set=first), K.Group(b, "set %d/%d" % (first, second), 2, 3, order=1, key_set=second)
    g.keygen()
    s = g.open_reshare([1, 2], new).run()
    if not s.passed():
        return False, "refused by " + why(s)
    new.name = s.out[0]
    (sid, live), secret, good, errs = new.batch([1, 2]), K.judge_secret(new), 0, []
    ps, key = new.coord.batches[sid].ps, K.centred(secret[:2816], P).reshape(11, 256)
    for a in live:
        rows = [new[i].batches[sid].att[a]["test"] for i in (1, 2)]
        carried = (rows[0].m[0] + rows[1].m[0] + rows[0].tie[0]) % P
        x = K.centred(WHOLE.field.INTT_P(carried[:2816].reshape(11, 256)), P)
        s = new.open_sign([1, 2], sid, [a], MP).run(until=4)
        c = s.memory(0)["pick"][a][3]
        nu = (2 * ps.by_poly(ps.g) * K.stock.zmul(c, key)).astype(object)
        err = int(K.centred((int(summed(s, 2)[0]) + 3 * int((2 * x * nu + nu * nu).sum()) - int(carried[3200])) % P, P))
        assert err == gap(key, K.centred(secret[2816:2944], P), ps, c)
        errs.append(err / UNIT)
        good += any(o["sig"] and K.judge_valid(g.pk, TEXT, o["sig"]) for o in s.run().out[0].values())
    return any(errs), ("by %s2^%.1f, " % ("-" * bool(np.mean(errs) < 0), math.log2(abs(np.mean(errs)))) if any(errs) else "") + "and %d of %d attempts sign" % (good, len(live))


def main():
    KEY, SIG, FORGED = ("the key", "no key"), ("a signature", "none"), ("forgeries", "no forgery")
    OPEN, TWO, OFF = ("responses open on a false W", "none opens"), ("two linear functions of the honest response", "they stay hidden"), ("the accept chance is off", "no error")
    late = K.each([lambda: late_choice(K.build(DIGITS), 0, 8), lambda: late_choice(WHOLE, 0, 8), lambda: late_choice(K.build(cut(24)), 24, 16)]
                  + [lambda n=n: late_choice(K.build(DIGITS, cut(n)), n, 16) for n in (16, 24, 32)])
    told = lambda x, k, more="": (x[k] > 0, "%d of %d attempts%s" % (x[k], x[0], more))
    STALL = ("a stall with no abort", "no stall")
    rows = [("event", "no test that the list rises, attempts kept entry by entry, one attempt twice", lambda: twice(K.build(ENTRIES, RISES)), KEY),
            ("control", "the test stands, attempts kept entry by entry", lambda: twice(K.build(ENTRIES)), KEY),
            ("control", "no test, attempts kept by number", lambda: twice(K.build(RISES)), KEY),
            ("event", "no digit rows in the check, whole challenge", lambda: told(late[0], 1), OPEN),
            ("control", "all rules", lambda: told(late[1], 1), OPEN)]
    rows += [("event", "no digit rows in the check, challenge of %d bits" % n, lambda n=n, x=x: told(x, 2, ", 2^(%d + %.1f) candidates for each" % (n // 2, math.log2(x[3] / x[2]) - n / 2)), FORGED) for n, x in zip((16, 24, 32), late[3:])]
    rows += [("control", "all rules, challenge of 24 bits", lambda: told(late[2], 2), FORGED),
             ("event", "428 cover rows, a rejected attempt whose check value has two roots", lambda: two_roots(K.build(ROWS)), TWO),
             ("control", "429 rows", lambda: two_roots(WHOLE), TWO),
             ("event", "a consent names sharing and message, two consents for two signer sets", lambda: pooled(K.build(consent("sharing"))), SIG),
             ("control", "it names the batch too", lambda: pooled(K.build(consent("batch and sharing"))), SIG),
             ("event", "a consent names key and message, and is spent at an older committee", lambda: older_list(K.build(consent("key"))), SIG),
             ("control", "it names the sharing", lambda: older_list(K.build(consent("sharing"))), SIG),
             ("event", "a consent names the message alone, and is spent under another key", lambda: other_key(K.build(consent("message"))), SIG),
             ("control", "it names the key", lambda: other_key(K.build(consent("key"))), SIG)]
    rows += [("event", "limit: one cheater spoils round %d" % n, lambda n=n: spoil(n), STALL) for n in (1, 2, 3, 4)]
    rows += [("control", "no cheat", lambda: spoil(0), STALL),
             ("event", "outside the model: a lost nonce at party 1 of 3 of 3, two cheaters", lambda: nonce_lost({2, 3}), KEY),
             ("event", "the same at all three signers, nobody corrupt", lambda: nonce_lost((), (1, 2, 3)), KEY),
             ("control", "at party 1, beside one cheater and one good signer", lambda: nonce_lost({3}), KEY),
             ("event", "outside the model: no signer spends the attempt, and an outsider sees two signatures", lambda: outsider((1, 2, 3)), KEY),
             ("control", "one signer spends it", lambda: outsider((1, 2)), KEY),
             ("event", "outside the model: a lost mask in the loading, two cheaters", lambda: mask_lost({2, 3}), KEY),
             ("control", "one cheater and one good signer", lambda: mask_lost({3}), KEY)]
    rows += [("event", "no test on the key set, from set %d to set %d" % ab, lambda ab=ab: other_set(K.build(KEY_SET), *ab), OFF) for ab in itertools.permutations(range(3), 2)]
    rows += [("control", "the same build, from set 1 to set 1", lambda: other_set(K.build(KEY_SET), 1, 1), OFF),
             ("control", "the same build, from set 0 to set 3", lambda: other_set(K.build(KEY_SET), 0, 3), OFF),
             ("control", "all rules, from set 1 to set 2", lambda: other_set(WHOLE, 1, 2), OFF)]
    K.table(rows)
    print(*K.each([lambda f=f, n=n: over_keys(f, n) for f in range(3) for n in SETS if int(n[0]) != f]), sep="\n")
    more = math.log2(sum(x[3] / 2**(n / 2) for n, x in zip((16, 24, 32), late[3:])) / sum(x[2] for x in late[3:]))
    print("rule: 2^(b/2 + %.1f) candidate challenges for a forgery over the three sizes, so 2^%.0f at b = 225.3; a candidate takes two or three calls of the hash" % (more, 225.3 / 2 + more))
    print("challenges of ML-DSA-65: 2^%.1f" % math.log2(math.comb(256, 49) * 2**49))
    print("chance of two roots, counted against C(n, 2)(p - 1)/p^3: %.4f at n = 7, p = 13; %.4f at n = 20, p = 31; 2^%.1f at n = 428 and P" %
          (root_chance(7, 13), root_chance(20, 31), math.log2(math.comb(428, 2) * (P - 1)) - 3 * math.log2(P)))
    print("random sets of 17 of 25 until one is free of f cheaters:", ", ".join("%d at f = %d" % (round(math.comb(25, 17) / math.comb(25 - f, 17)), f) for f in (3, 5, 8)))


main()
