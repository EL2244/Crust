"""Unaided Moulin: what each part of the cover holds back (ideas/test-hidden/cover.md, one-scalar-test.md, nonce-from-signs.md).

Run: python3 attacks-moulin-unaided-cover.py   (about five minutes on four cores)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Real: key generation, batches, all messages, pads, MACs, the test and the cover. Ideal: the engine.
An event drops one part of section 8 of specs/moulin-unaided.md at all parties, or none if it is a limit.
A control makes the same move with this part in place, keeps the part out and changes the move, or makes no move beside a limit.
An attempt is refused if the accept bit on the true v is 0. The judge reads this bit from the signers' shares.
A response opens if the last sum gives a signature that the stock verifier takes, or in the lines on a false dither if it equals the sum of the signers' responses.
attacks-moulin-rejected-responses.py counts the refused responses that give the key.
Two plays need a check value with a zero, which no party can steer. The judge stands in for this draw, and the last lines give its chance.
With no spread the adversary is also told which coordinate is zero, and it has no test of its own that tells such an attempt from others.
Two requests show the commitment with no common consent. The play stops there, and two replies to one round are not played.
The false dither is one fixed vector. These lines judge the stall, and that the cheater learns nothing rests on the proof.
"""
import itertools
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

OPEN = K.Rule("the check value opens under a mask and turns into a cover (rounds 3 and 4); here it opens whole, and a party sends its response if the sum is zero",
              ("online", 'masked[a] = (delta - at["cover"].m[:3, 0]) % P', "masked[a] = delta % P"),
              ("online", ".ravel() + cov) % P", ".ravel() * int(not dt[a].any())) % P"))
TEST = K.Rule("the test row enters the check value (round 3)", ("online", 'at["v"].check_shares(embed(v[a]))[0] + ', ""))
CELLS = K.Rule("the cell row enters the check value (round 3)", ("online", " + accept.check_shares(0)[0]", ""))
SPREAD = K.Rule("row j of the cover reads Ext_j (sections 7.1 and 8); here it reads one of the three coordinates in turn",
                ("batch", "return mul(_EXT, phi[..., None, :]).sum(axis=-1) % P", "return phi[..., (_j - 1) % 3]"),
                ("program", "return [((j - 2) * (j - 3) // 2) % P, (-(j - 1) * (j - 3)) % P, ((j - 1) * (j - 2) // 2) % P]", "return [int((j - 1) % 3 == b) for b in range(3)]"))
FOLD = K.Rule("a matrix folds 429 rows onto 427 values (round 4); here the first 427 rows serve as they are",
              ("online", "(mul(_V[None], delta.T[:, None, :]).sum(axis=2) % P).ravel()", "delta[:427].T.ravel()"))
VIEW = K.Rule("the pad of an online message reads the hash of request and replies; here it reads batch and attempts",
              ("online", "bytes([run.rno]), run.dg)", "bytes([run.rno]), b.dg, counted(list(vals)))"))
dither = lambda part: K.Rule("a cheater adds a vector of its own to its dither",
                             ("signing", "ybar = lift_round(ps, x, dither(ps, streams))",
                              "ybar = lift_round(ps, x, dither(ps, streams))\n    ybar[%s] = (ybar[%s] + 2**19) %% q" % (part, part)))
TEXT = b"pay one coin"
MP = K.framed(TEXT)
sg = WHOLE.signing


def ready(b, name, S, corrupt=(), n_a=16, cheat=None):
    g = K.Group(b, name, len(S), len(S) + 1, corrupt, cheat=cheat)
    g.keygen()
    return (g, *g.batch(S, n_a))


def summed(s, rno, parties=None):
    return sum(s.values(rno, i, "online-%d" % rno) for i in parties or s.sent[rno] if i) % P


def judge_bit(s, S, a):
    """The accept bit on the true v."""
    rows = [K.judge_memory(s, i)["att"][a]["cell"] for i in S]
    cells = (sum(r.m[0] for r in rows) + rows[0].tie[0]) % P
    return int(cells[sg.Admitted(K.judge_memory(s, S[0])["b"].ps, int(summed(s, 2)[0]))].sum())


def judge_response(s, i, a):
    mem = K.judge_memory(s, i)
    return sg.response_share(mem["att"][a]["y"], mem["pick"][a][3], mem["b"].s1).ravel()


def refused_open(b, name, corrupt, move):
    """Three signers. move(session, parameters) acts once the messages of round 2 are out, and leads the session to its end."""
    S = [1, 2, 3]
    g, sid, live = ready(b, name, S, corrupt)
    refused = opened = 0
    for a in live:
        s = g.open_sign(S, sid, [a], MP).run(until=2)
        bit = judge_bit(s, S, a)
        move(s, g.coord.batches[sid].ps)
        sig = s.out[0][a]["sig"]
        refused, opened = refused + 1 - bit, opened + bool(not bit and sig and K.judge_valid(g.pk, TEXT, sig))
    return opened > 0, "%d of %d refused attempts" % (opened, refused)


def speaks(last):
    """Party 3 is corrupt, and the coordinator adds truly. In round 3 the party sends what cancels the honest messages, or a guess of it if it must speak first."""
    def move(s, ps):
        s.run(until=3)
        honest = summed(s, 3, (1, 2)) if last else np.random.default_rng(3).integers(0, P, 3)
        s.put(3, 3, "online-3", K.pack(-honest % P, P))
        s.run()
    return move


def returns_zero(s, ps):
    """Nobody is corrupt but the coordinator, which returns zero for the sum of round 3."""
    s.run(lie=lambda rno, to, reply: {"online-3": K.pack(np.zeros(3, np.int64), P)} if rno == 3 else reply)


def false_v(s, ps):
    """The coordinator adds the lower end of the window and half a cell to v, so that the window starts where the noise starts."""
    s.run(lie=lambda rno, to, reply: {"online-2": K.shifted(reply["online-2"], np.array([ps.W_lo + 2**36]))} if rno == 2 else reply)


def goes_on(s, ps):
    s.run()


# ---- A check value with a zero

def vanishing(points):
    f = [1]
    for j in points:
        f = [(x - j * y) % P for x, y in zip([0] + f, f + [0])]
    return np.array(f)


def with_zero(b, name, want, read):
    """Party 2 of two signers is corrupt. On the first refused attempt the judge moves the reply to round 3 so that the check value is want.
    read gets the last sum less the cheater's response, and the honest response to judge by."""
    g, sid, live = ready(b, name, [1, 2], {2}, 8)
    for a in live:
        s = g.open_sign([1, 2], sid, [a], MP).run(until=3)
        if not judge_bit(s, [1, 2], a):
            mine = s.memory(2)
            check = (summed(s, 3) + mine["att"][a]["cover"].m[:3, 0] + K.judge_memory(s, 1)["att"][a]["cover"].m[:3, 0]) % P
            truth = judge_response(s, 1, a)
            s.step(lambda rno, to, reply: {"online-3": K.shifted(reply["online-3"], want - check)})
            return read((summed(s, 4) - sg.response_share(mine["att"][a]["y"], mine["pick"][a][3], mine["b"].s1).ravel()) % P, truth)


def sums_show(seen, truth):
    """The first coordinate is zero, so with no spread the rows 1, 4, 7, ... give no cover. Multiples of the polynomial that vanishes at all other rows take the cover off."""
    f, got, tried = vanishing(j for j in range(1, 430) if j % 3 != 1), 0, 0
    for k in range(3):
        part, true = seen[427 * k:427 * k + 427], truth[427 * k:427 * k + 427]
        for e in range(len(part) - len(f) + 1):
            got += K.mul(f, part[e:e + len(f)]).sum() % P == K.mul(f, true[e:e + len(f)]).sum() % P
            tried += 1
    return got == tried, "%d of %d" % (got, tried)


def values_show(seen, truth):
    """The adversary looks for a row whose three values lie under q, and is not told the row."""
    rows = [j for j in range(426) if (seen[j::427] < q).all()]
    got = sum(int((seen[j::427] == truth[j::427]).sum()) for j in rows)
    return got > 0, "%d rows stand out, %d values right" % (len(rows), got)


def chance(p, n):
    """For a uniform triple modulo p that is not zero: the chance of a zero coordinate, and that its extension vanishes at one of n points."""
    all_ = [t for t in itertools.product(range(p), repeat=3) if any(t)]
    zero, root = sum(0 in t for t in all_), sum(any((a + b * x + c * x * x) % p == 0 for x in range(1, n + 1)) for a, b, c in all_)
    assert zero == 3 * p * (p - 1) and root == n * (p * p - 1) - math.comb(n, 2) * (p - 1)
    return zero / p**3, root / p**3


# ---- Two stories

def two_requests(b):
    """Two honest signers, each with a consent to a message of its own. The coordinator asks each for its message on one attempt, and adds the messages of round 1."""
    g, sid, live = ready(b, "stories", [1, 2], n_a=4)
    shown = 0
    for a in live:
        texts = {0: MP, 1: MP, 2: K.framed(b"pay two coins")}
        for i in (1, 2):
            g[i].told.append(("sign", sid, texts[i]))
        s = K.Session({i: (g[i], lambda i=i: g[i].build.online.online(g[i], sid, [a], texts[i])) for i in texts})
        true = sum(K.judge_memory(s, i)["att"][a]["W"].share(i == 1).ravel() for i in (1, 2)) % P
        shown += bool((summed(s, 1) == true).all())
    return shown > 0, "%d of %d attempts" % (shown, len(live))


# ---- A false dither

def false_dither(part):
    """Party 3 of three signers adds 2^19 to each coefficient of one part of its nonce share, and follows all other steps. The coordinator is honest."""
    S = [1, 2, 3]
    g, sid, live = ready(WHOLE, "dither", S, {3}, cheat=K.build(dither(part)) if part else None)
    signed = aborts = passed = opened = leaked = 0
    for a in live:
        s = g.open_sign(S, sid, [a], MP).run(until=3)
        bit, z = judge_bit(s, S, a), sum(judge_response(s, i, a) for i in S)
        out = s.run().out[0][a]
        shown = bool((out["total"] == z).all())
        signed, aborts, passed = signed + bool(out["sig"] and K.judge_valid(g.pk, TEXT, out["sig"])), aborts + len(s.aborts), passed + bit
        opened, leaked = opened + (shown and bit), leaked + (shown and not bit)
    assert not leaked
    return not signed and not aborts, "%d of %d attempts sign, %d aborts; responses open on %d of %d passes and on no refused attempt" % (signed, len(live), aborts, opened, passed)


def main():
    SHOW, SUMS, VALUES = ("refused responses open", "none opens"), ("sums on the honest response show", "they stay hidden"), ("values of the honest response show", "they stay hidden")
    W, STALL = ("the commitment shows", "it stays hidden"), ("a stall with no abort", "no stall")
    zero, root = np.array([0, 5, 11]), np.array([(x - 5) * (x - 1000) % P for x in (1, 2, 3)])
    K.table([("event", "the check opens whole, one cheater speaks last, and the coordinator adds truly", lambda: refused_open(K.build(OPEN), "open", {3}, speaks(True)), SHOW),
             ("control", "it must speak first, and the coordinator adds truly", lambda: refused_open(K.build(OPEN), "open", {3}, speaks(False)), SHOW),
             ("control", "the cover, and it speaks last", lambda: refused_open(WHOLE, "open", {3}, speaks(True)), SHOW),
             ("event", "the check opens whole, and the coordinator returns zero", lambda: refused_open(K.build(OPEN), "zero", (), returns_zero), SHOW),
             ("control", "the cover", lambda: refused_open(WHOLE, "zero", (), returns_zero), SHOW),
             ("event", "no test row, a false v", lambda: refused_open(K.build(TEST), "test", (), false_v), SHOW),
             ("control", "no test row, the true v", lambda: refused_open(K.build(TEST), "test", (), goes_on), SHOW),
             ("control", "all rules, a false v", lambda: refused_open(WHOLE, "test", (), false_v), SHOW),
             ("event", "no cell row, the coordinator goes on to round 4", lambda: refused_open(K.build(CELLS), "cells", (), goes_on), SHOW),
             ("control", "all rules", lambda: refused_open(WHOLE, "cells", (), goes_on), SHOW),
             ("event", "no spread, a check value with a zero coordinate", lambda: with_zero(K.build(SPREAD), "spread", zero, sums_show), SUMS),
             ("control", "all rules", lambda: with_zero(WHOLE, "spread", zero, sums_show), SUMS),
             ("event", "no fold, a check value whose extension vanishes at one row", lambda: with_zero(K.build(FOLD), "fold", root, values_show), VALUES),
             ("control", "all rules", lambda: with_zero(WHOLE, "fold", root, values_show), VALUES),
             ("event", "pads that read no view, two requests on one attempt", lambda: two_requests(K.build(VIEW)), W),
             ("control", "all rules", lambda: two_requests(WHOLE), W),
             ("event", "limit: a false dither on the first part of the nonce", lambda: false_dither(":5"), STALL),
             ("event", "limit: a false dither on the second part", lambda: false_dither("5:"), STALL),
             ("control", "no cheat", lambda: false_dither(""), STALL)])
    print("chance of a zero coordinate, counted against 3p(p - 1)/p^3: %.4f at p = 13, %.4f at p = 31; 2^%.1f at P" % (chance(13, 7)[0], chance(31, 20)[0], math.log2(3 * P * (P - 1)) - 3 * math.log2(P)))
    print("chance of a root among n rows, counted against (n(p^2 - 1) - C(n, 2)(p - 1))/p^3: %.4f at n = 7, p = 13; %.4f at n = 20, p = 31; 2^%.1f at n = 427 and P"
          % (chance(13, 7)[1], chance(31, 20)[1], math.log2(427 * (P * P - 1) - math.comb(427, 2) * (P - 1)) - 3 * math.log2(P)))


if __name__ == "__main__":
    main()
