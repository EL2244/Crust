"""Unaided Moulin: what copies, restored disks and a weak seed do to stores and consents, and what the pads on the program and on the loading hide from a copy.

Run: python3 randomness-moulin-unaided-stores.py   (about two minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). Ideal: the engine, a disk that holds the keys, the coin secret and the shares of a place,
and the host. The program has no rule on old shares, so the play erases them itself, a restored disk holds no key file of the next committee, and applications consent anew.
False openings go to copies alone, which never reach the final check. The coordinator is corrupt. "The key" means that the adversary signs a message that nobody approved, for the stock verifier.
"""
import hashlib
import itertools

import numpy as np

import _moulin_unaided_plays as K
import _moulin_unaided_replay as R
from _moulin_unaided_plays import P, q, WHOLE
from _moulin_unaided_replay import NK

unpadded = lambda *labels: K.Rule("the pads %s on sums modulo P (4; 7.2)" % " and ".join(labels),
                                  ("channel", "for _, v, _ in named), P, purpose, *inp)", "for _, v, _ in named), P, purpose, *inp) * (purpose not in %r)" % (labels,)))
TEXT = b"pay one coin"
MP = K.framed(TEXT)


def made(b, name, T, N, corrupt=()):
    g = K.Group(b, name, T, N, corrupt)
    g.keygen()
    return g


def why(s):
    return ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if not s.places[i].corrupt)


def signs(g, S):
    """True if these signers get a signature that the stock verifier takes, in two batches."""
    for _ in range(2):
        s = g.open_batch(S).run(lie=K.onward)
        if not s.passed():
            return False, "a batch is refused by " + why(s)
        for a in sorted(g.coord.batches[s.out[0]].att):
            if any(K.judge_valid(g.pk, TEXT, sig) for sig in g.sign(S, s.out[0], [a], MP).values()):
                return True, ""
    return False, "no attempt of two batches signs"


# ---- A hit receiver

def moved(reply, m, weights):
    """Adds 1 to each value modulo m that the first dealer sends, and takes the weighted sum of this shift off the blinds."""
    cut, n = (44 * (NK + 6) + 7) // 8, NK if m == P else 1280
    shift = np.concatenate([np.ones(n, dtype=np.int64), -(weights % m).astype(object).sum(axis=1) % m]).astype(np.int64)
    data = reply["dealt"][1]
    return reply | {"dealt": reply["dealt"] | {1: K.shifted(data[:cut], shift) + data[cut:] if m == P else data[:cut] + K.shifted(data[cut:], shift, q)}}


def version(m, copied):
    """A move from 2 of 3 to 2 of 3, nobody corrupt. New party 1 is copied before the reply to round 2. The true run shows the weights of C9 and C11, and the copy gets points that are shifted to fit them.
    The disk that the copy has written then serves. With no copy the shift must go into the one run, on the weights of another."""
    old = made(WHOLE, "version", 2, 3)

    run = lambda new: old.open_reshare([1, 2], new).run(until=2)

    def weights(s):
        deal = s.run(until=16).memory(0)["deal"]
        return deal.cv if m == P else deal.cw
    new = K.Group(WHOLE, "version/new", 2, 3, order=2)
    s = run(new)
    if not copied:
        w = weights(run(K.Group(WHOLE, "version/other", 2, 3, order=1)))
        s.run(lie=lambda rno, to, reply: moved(reply, m, w) if (rno, to) == (2, 129) else reply)
        return s.passed(), "refused by " + why(s)

    def branch(data):
        w, messages = data
        R.leave(s, *messages)
        for i in messages:
            R.replay(s, i, messages[i])
        s.run(lie=lambda rno, to, reply: moved(reply, m, w) if (rno, to) == (2, 129) else reply)
        return s.aborts, new[1].shares
    others = [1, 2, 130, 131]
    with K.Copy([s.places[i] for i in others], branch) as copy:
        w = weights(s)
        new.name = s.run().out[0]
        aborts, disk = copy.resume((w, {i: R.recorded(s, i, range(3, 20)) for i in others}))
    true, false = new[1].shares[new.name], disk[new.name]
    shift = ((false.sh - true.sh) % P == (m == P)).all() and ((false.sq - true.sq) % q == (m == q)).all()
    before = signs(new, [1, 2])[0]
    new[1].shares = disk
    after, remark = signs(new, [1, 2])
    return bool(not aborts and false.mark and shift and before and not after), remark


# ---- Restored disks

def image(p):
    return p.dk, p.hk, dict(p.shares)


def old_shares(restored):
    """The key moves on, and all old places erase. Then the disks of some come back from an image."""
    old = made(WHOLE, "old", 2, 3)
    images = {p.i: image(p) for p in old.places}
    old.reshare([1, 2], K.Group(WHOLE, "old/new", 2, 3, order=1))
    for p in old.places:
        p.dk, p.hk, p.shares = None, None, {}
    assert not signs(old, [1, 2])[0]
    for i in restored:
        old[i].dk, old[i].hk, old[i].shares = images[i]
    return signs(old, [1, 2])


def second_key(restored):
    """All disks come back from an image that was taken before the share was stored, and the applications consent again."""
    g = K.Group(WHOLE, "second", 2, 3)
    images = {p.i: image(p) for p in g.places}
    g.keygen()
    first = g.pk
    for p in g.places if restored else ():
        p.dk, p.hk, p.shares = images[p.i]
    s = g.open_keygen().run()
    while s.aborts == {0: "C10"}:
        s = g.open_keygen().run()
    if not s.passed():
        return False, "refused by " + why(s)
    g.name = s.out[0]
    return g.pk != first and signs(g, [1, 2])[0]


# ---- One consent

def spent_twice(copied):
    """Party 1 of 2 of 3 consents once, beside a cheater. Its process is copied after the consent, and each copy gets a request for other attempts."""
    g = made(WHOLE, "consent", 2, 3, {2})
    sid, live = g.batch([1, 2], 12)
    g[1].told.append(("sign", sid, MP))

    def ask(which):
        s = g.open_sign([1, 2], sid, which, MP, approve=()).run()
        return sum(bool(o["sig"]) and K.judge_valid(g.pk, TEXT, o["sig"]) for o in s.out.get(0, {}).values()), why(s)
    if copied:
        with K.Copy([], ask) as copy:
            first, second = ask(live[:6]), copy.resume(live[6:])
    else:
        first, second = ask(live[:6]), ask(live[6:])
    return bool(first[0] and second[0]), "%d and %d signatures" % (first[0], second[0]) + ("; the second is refused by " + second[1] if second[1] else "")


# ---- A weak seed

def weak(bits):
    """The seed of party 1 of 2 of 3 has so many bits. The adversary tries 4,096 seeds against the listed key, and takes part at index 1 beside corrupt party 2. Honest party 3 outputs the key."""
    seed = lambda n: hashlib.shake_256(n.to_bytes(64, "little")).digest(64)
    listed = WHOLE.party.identity(1, seed(int.from_bytes(hashlib.shake_256(b"draw").digest(64), "little") % 2**bits)).ek
    found = next((p for p in (WHOLE.party.identity(1, seed(n)) for n in range(4096)) if p.ek == listed), None)
    if not found:
        return False, "the seed is not found"
    found.build, found.corrupt, found.rand = WHOLE, True, K.Source("found")
    g = K.Group(WHOLE, "weak", 2, 3, places=[found, K.place(WHOLE, 2, "weak/2", True), K.place(WHOLE, 3, "weak/3")])
    assert 3 in g.keygen().out
    return K.judge_key(g.pk, sum(w * g[i].shares[g.name].sq % q for i, w in zip((1, 2), K.lagrange([1, 2], q))) % q)


# ---- The pads

def side_branch(g, hit, good):
    """A batch of three signers, of which party 3 is corrupt. The hit party is copied before the reply to round 4, and the differences of keys in the product row move by 1.
    Its messages, less the pads that party 3 knows, give a guess of its masks on the key, and of its weighted share, from value 3 on."""
    S, B, keys = [1, 2, 3], R.layout("batch", 4, False, 0), {3: g[3].shares[g.name].keys[hit]}
    s = g.open_batch(S).run(until=4)
    later = sorted((p, row.name) for row in B.row_list for p in row.places[1:])
    shift = np.zeros(len(s.values(4, hit, "open")), dtype=np.int64)
    shift[[3 * k for k, (_, name) in enumerate(later) if name == ("prod",)]] = 1

    def bare(rno, name, label, *more):
        """Both readings of a message: as it stands, and less the known pad."""
        x = s.values(rno, hit, name)
        return x, (x - K.pad(hit, S, keys, len(x), P, label, *more)) % P
    opening = lambda rno: bare(rno, "open", "prep", rno, s.memory(0)["run"].dg)

    def branch(_):
        s.step(lambda rno, to, reply: {"open": K.shifted(reply["open"], shift)})
        return opening(5)
    with K.Copy([g[good]], branch) as copy:
        fourth, false = opening(4), copy.resume()
        true = (s.run(until=5), opening(5))[1]
    mem, at = s.run(until=17).memory(0), 3 * len(later) + 2946
    load = bare(17, "load", "load", mem["dg"], mem["lw"])
    masks = [(fourth[k][at:at + 2946] + false[k][:2946] - true[k][:2946])[3:] % P for k in (0, 1)]
    return s, masks, [(x + y[3:2946]) % P for x in masks for y in load]


def judge_shown(b, share):
    """The number of values of the masks, or of the weighted share, of hit party 1 that the best guess holds."""
    s, *guesses = side_branch(made(b, "pads", 3, 3, {3}), 1, 2)
    mem = K.judge_memory(s, 1)
    real = K.mul(mem["share"].sh, K.lagrange([1, 2, 3], P)[0]) if share else mem["M"]
    count = max(int((x == real[3:2946]).sum()) for x in guesses[share])
    return count == 2943, "%d of 2943 values" % count


def added(b):
    """Party 1 is hit in one batch and party 2 in another, each beside the other as a good signer. The first three values of the key are guessed and tested on the public vector t."""
    g = made(b, "pads", 3, 3, {3})
    own, A = K.mul(g[3].shares[g.name].sh[3:1280], K.lagrange([1, 2, 3], P)[2]), WHOLE.signing.matrix(g.public.rho)
    for x, y in itertools.product(side_branch(g, 1, 2)[2], side_branch(g, 2, 1)[2]):
        rest = K.centred(x[:1277] + y[:1277] + own, P)
        for head in itertools.product(range(-4, 5), repeat=3) if np.abs(rest).max() <= 4 else ():
            s1 = np.concatenate([head, rest])
            if np.abs(K.centred(g.public.t - WHOLE.fips204.matvec(A.hat, s1.reshape(5, 256)), q)).max() <= 4:
                return K.judge_key(g.pk, s1)
    return False


def main():
    KEY, SPOILT, SIGN = ("the key", "no key"), ("a marked share with the chosen shift, which spoils signing", "no such share"), ("they sign", "no signature")
    MASKS, SHARE = ("its masks on the key show", "they stay hidden"), ("its share shows", "it stays hidden")
    prep, both, load = K.build(unpadded("prep")), K.build(unpadded("prep", "load")), K.build(unpadded("load"))
    K.table([("event", "a copied receiver beside good dealers, a shift modulo q", lambda: version(q, True), SPOILT),
             ("event", "the same, a shift modulo P", lambda: version(P, True), SPOILT),
             ("control", "no copy, a shift modulo q", lambda: version(q, False), SPOILT),
             ("control", "no copy, a shift modulo P", lambda: version(P, False), SPOILT),
             ("event", "two disks of a retired committee of 2 of 3 are restored", lambda: old_shares({1, 2}), SIGN),
             ("control", "one disk", lambda: old_shares({1}), SIGN),
             ("event", "all disks are restored from before the share was stored", lambda: second_key(True), ("a second key for the committee", "no second key")),
             ("control", "no restore", lambda: second_key(False), ("a second key for the committee", "no second key")),
             ("event", "a process is copied after one consent", lambda: spent_twice(True), ("two requests sign", "one request signs")),
             ("control", "no copy", lambda: spent_twice(False), ("two requests sign", "one request signs")),
             ("event", "the seed of one party has 12 bits, beside one cheater at 2 of 3", lambda: weak(12), KEY),
             ("control", "512 bits", lambda: weak(512), KEY),
             ("event", "no pads on the program, a copy beside a good signer", lambda: judge_shown(prep, 0), MASKS),
             ("control", "all rules", lambda: judge_shown(WHOLE, 0), MASKS),
             ("control", "no pads on the program, the share of the hit party", lambda: judge_shown(prep, 1), SHARE),
             ("event", "no pads on the program and on the loading", lambda: judge_shown(both, 1), SHARE),
             ("control", "no pad on the loading alone", lambda: judge_shown(load, 1), SHARE),
             ("event", "no pads on both, two hits in two batches, each beside a good signer", lambda: added(both), KEY),
             ("control", "no pads on the program alone", lambda: added(prep), KEY)])


main()
