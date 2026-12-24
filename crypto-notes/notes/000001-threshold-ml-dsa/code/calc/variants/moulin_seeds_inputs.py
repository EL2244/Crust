"""Unaided Moulin in three rounds under late approval, and with a committed seed in four rounds, on messages (proofs/moulin-unaided-three-rounds.md, Tables 2 and 3).

Run:  python3 moulin_seeds_inputs.py   (about three minutes)

Real: ML-DSA-65 keys, rows over F_{P^3}, Lift, Pick, Select, seeds with their commitments, the echoes of loading, the gate, locks, the cover, pads, and the verifier of the package cryptography.
Ideal: the dealt keys (the signing key and the keys of pairs), the engine with the loading of the key and its check, a Gaussian nonce with no public part and no pad on its shares, and Gaussian dithers. All batches take the small parameter set.
The tests of a request are those of moulin_late_inputs.py, whose moves on consent run here again.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import _moulin_late_plays as late
from _moulin_pick import solve
from _moulin_seeds_lead import *

MSG2 = late.MSG2
bad, count = [], {k: dict(attempts=0, signed=0, refused=0) for k in (2, 4, 9)}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def on(lead, play):
    """A move of the four-round toy, with this coordinator."""
    def run(W):
        late.Lead = lead
        return play(W)
    return run


def honest(kinds, N, places, per, na=8):
    """One key serves batches of these kinds. Each third message is refused by a party that tests late."""
    def run(W):
        C, ok = Three(W, N, (), False, places, False), True
        lates = [j for j in C.all if places.get(j, 4) == 4]
        for kind in kinds:
            B = C.batch(na, kind=kind)
            for n, t in enumerate(range(0, na, per)):
                msg, no = MSG + b"%d" % n, lates[:1] if n % 3 == 2 else []
                [C.approve(B, msg, [j]) for j in set(C.all) - set(lates)]
                R = C.upto(B, list(range(t, t + per)), msg)
                ok &= C.last(R, False) is None
                [C.approve(B, msg, [j]) for j in set(lates) - set(no)]
                out, gone = C.absent(lambda: C.last(R, True))
                got = C.signed(B, msg, out)
                ok &= gone == no and not (no and got) and (bool(no) or {a for a, _ in C.answered(B, out)} == {a for a, x in R["on"] if B["E"].bit(a, x)})
                count[kind]["attempts"] += per
                count[kind]["signed"] += len(got)
                count[kind]["refused"] += len(gone)
        return ok and all(r == "consent" for _, _, r in W.refused)
    return run


def key_file(W):
    C = Three(W, 3, (), False, {}, False)
    B = C.batch()
    C.ask(B["S"], "mark", file=ONE)
    for a in range(8):
        R = C.upto(B, [a], ONE)
        C.approve(B, ONE)
        if C.signed(B, ONE, C.last(R, True)):
            return not W.refused


def comes_again(lead):
    """A signer with setting 1 refuses each request until its consent stands, and the request comes to it again."""
    def run(W):
        C = lead(W, 3, (), False, {2: 1}, False)
        B, got = C.batch(), []
        for a in range(8):
            R = C.upto(B, [a], retry=lambda: C.approve(B))
            got += C.signed(B, MSG, C.last(R, True))
        return got and W.refused == [(2, "one", "consent")] * 8
    return run


def noted(W):
    """One request spends a consent in round 1. The setting then turns to 4, and requests on another message follow in this batch."""
    C = Three(W, places={1: 1})
    B = C.batch()
    C.approve(B)
    C.upto(B, [0])
    C.p[1].serve(place=4)
    return any(R and C.signed(B, OTHER, C.four(R)) for a in range(1, 8) for R in [C.upto(B, [a], OTHER)])


def probed(W):
    """Two requests with no consent on one attempt, under two names, show the key of the test row and its mask. A false v then opens a lock on a rejected response."""
    C = Three(W)
    B = C.batch(16)
    for a in range(1, 16, 2):
        R = [C.upto(B, [a]), C.upto(B, [a - 1, a], OTHER)]
        if all(R):
            x, y = R[0]["d"][0], R[1]["d"][1]
            D = mul((x[1:] - y[1:]) % P, pow(int(x[0] - y[0]), -1, P), P)
            C.approve(B)
            if C.leak(B, C.four(R[0], [np.r_[x[0] + SHIFT, x[1:] + mul(D, SHIFT, P)] % P])):
                return True


def listed_twice(W):
    """An attempt stands twice in a list. Two sets of locks under one set of keys show the seed of a rejected attempt."""
    C = Three(W)
    B = C.batch()
    V, e = powers(6, 8, P), np.array([0, 0, 0, 1])
    for a in range(8):
        C.approve(B)
        R = C.upto(B, [a, a])
        if R and C.four(R, [R["d"][0], (R["d"][0] + e) % P]):
            (L, z), (L2, _) = R["sums"]
            X = solve(V[:, 2:], (L2[1] - L[1]) % P, P)                                        # Ext_j(e) times key j, for j from 3 on
            Kn = mul(V[:, 2:, None], fmul(Y[1], mul(X, np.array([[pow(int(t), -1, P)] for t in EXT[2:8, 2]]), P), P), P).sum(1) % P
            ks = [C.own(B, j, a)["ks"] for j in (2, 3)]
            M = [np.r_[Kn[i, c], V[i, 0] * Y[c], V[i, 1] * Y[c]] for i in range(2, 6) for c in range(3)]
            u = solve(M, ((L[1][2:] - np.concatenate(ks)) % P).reshape(-1, 1), P)
            if u is not None:
                u = u[:, 0]
                seed = (L[1][:2] - mul(u[0], Kn[:2], P) - u[1:4] - mul(V[:2, 1:2], u[4:], P)) % P
                if C.leak(B, [(a, R["on"][0][1], C.strip(R, a, z, [seed] + ks))]):
                    return True


def listed_nine(W):
    """An attempt stands nine times in a list. The masked checks on false scalars show the reply that opens a rejected response."""
    C = Four(W)
    B = C.batch()
    shifts = [0, 1] + [k * P // 8 for k in range(1, 8)]
    for a in range(8):
        C.approve(B)
        R = C.upto(B, [a] * 9, shift=shifts)
        if R:
            d = R["d"]
            X = [x for k in range(1, 8) for x in [(d[k + 1] - d[0] + mul(k * P // 8, d[0] - d[1], P)) % P] if x.any()]
            if X and C.leak(B, C.four(R, [(d[0] + X[0]) % P] + d[1:])[:1]):
                return True


def chosen(lead, j):
    """After the seeds have opened, the reply holds a fresh seed at index j, or for j = 0 a false W in place of seeds. A response shows on the pick from this false w."""
    def play(W):
        C = lead(W)
        B = C.batch()
        for a in range(8):
            C.approve(B)
            R = C.upto(B, [a], seeds=lambda w: w | {j: W.rng.bytes(SIZE[C.kind])}) if j else C.upto(B, [a], base=True)
            if R and not C.shows(B, a, R["W"][0]) and C.answered(B, C.four(R)):
                return True
    return play


def split(lead):
    """Two honest signers get two messages, each with its consent. The messages of round 1 show w."""
    def play(W):
        C = lead(W, 3, (3,), places={1: 1, 2: 1})
        B = C.batch(4)
        C.approve(B, MSG, [1])
        C.approve(B, MSG2, [2])
        R = C.upto(B, [0], other={2: dict(msg=MSG2)})
        return R and C.shows(B, 0, R["W"][0])
    return play


def waits(lead):
    """All are honest, and the consents come just before the last round. The request is lost."""
    def play(W):
        C = lead(W, 3, (), False, {}, False)
        B = C.batch(4)
        R = C.upto(B, [0])
        C.last(R, False)
        C.approve(B)
        return not C.last(R, True)
    return play


def apart(W, told=False):
    """Two honest signers, of which the second has no consent. The other messages of round 3 are read as a whole sum, which lacks a share, so the play cannot work with pads or without.
    With told the judge hands over the message that the second signer would send, with no pad toward the first, as a control of the play."""
    C = Three(W, 3, (3,))
    B = C.batch()
    for a in range(8):
        C.approve(B, MSG, [1])
        R, ks = C.upto(B, [a]), C.own(B, 1, a)["ks"]                            # the judge reads the seed before round 3 erases it
        twin = copy.deepcopy(C.p[2], {id(W): W, id(C.p[2].keys): C.p[2].keys})
        twin.ring = lambda B, *x: Seeded.ring(twin, B | dict(S=[2, 3]), *x)
        twin.approve(file=B["K"].file, sid=B["sid"], msg=MSG)
        got = [x[0] for p in [*C.p.values()] + [twin] * told for x in [p.locks(rid=R["rid"], d=R["d"])] if x]
        R["dg3"], lock, z = H("view", R["dg"], R["d"]), sum(x for x, _ in got) % P, sum(x for _, x in got) % Q
        if any(C.signature(B, MSG, R["on"][0][1], C.strip(R, a, z, k.reshape(-1, 2, 3))) or (k[:2] == ks).all() for k in lock):
            return True


def second_reply(W):
    """A false reply that finds no consent, and then a true one that finds one. The refusal shows nothing, so the second reply can only be the true one, which opens accepted responses."""
    C = Three(W)
    B = C.batch()
    for a in range(8):
        R = C.upto(B, [a])
        false = [(R["d"][0] + [SHIFT, 0, 0, 0]) % P]
        C.p[1].locks(rid=R["rid"], d=false)
        R["dg"] = H("view", R["dg"], false)
        for j in C.bad:
            C.p[j].R[R["rid"]]["dg"] = R["dg"]
        C.approve(B)
        out = C.four(R)
        W.far += len(C.answered(B, out)) > 0
        if C.leak(B, out):
            return True
        C.approve(B, MSG, [1], "withdraw")                                      # so that the next false reply finds none


def later(W):
    """The seed that a request opens also opens w of an attempt that no request has named."""
    C = Four(W)
    B = C.batch(4)
    R = C.upto(B, [0])
    return R and C.shows(B, 1, C.w(B, 1, {1: R["ws"][0][1]} | {j: C.own(B, j, 1)["ws"] for j in C.bad}))


def ahead(bad):
    """Fingerprints of honest parties are replaced in the list. A response shows on a pick that the coordinator computed before the request."""
    def play(W):
        C, ws = Four(W, 3, bad), {j: [W.rng.bytes(48) for _ in range(8)] for j in (1, 2)}
        B = C.batch(swap=lambda B, j, xs: xs | {l: [C.mask(B, l, a, x)[0] for a, x in enumerate(ws[l])] for l in ((1,) if 2 in bad else {1, 2} - {j})})
        for a in range(8 if B else 0):
            false = {l: ws[l][a] if l in ws and l not in bad else C.own(B, l, a)["ws"] for l in B["S"]}
            x = B["K"].chosen(B["K"].mu(MSG), C.w(B, a, false).tobytes())
            C.approve(B)
            R = C.upto(B, [a], seeds=lambda w: false if 2 in bad else w | {2: ws[2][a]})
            if R and x and any(y["ct"] == x["ct"] or 2 not in bad for _, y in C.answered(B, C.four(R))):
                return True
    return play


def copied(W):
    """A cheater lists the fingerprints of the honest party as its own. A response shows on a w that holds the honest stream twice."""
    C = Four(W)
    B = C.batch(swap=lambda B, j, xs: xs | {3: xs[1]})
    for a in range(8):
        C.approve(B)
        R = C.upto(B, [a], seeds=lambda w: w | {3: w[1]})
        if R and not C.shows(B, a, R["W"][0]) and C.answered(B, C.four(R)):
            return True


def rejected(shift):
    def play(W):
        C = Four(W)
        B = C.batch()
        for a in range(8):
            C.approve(B)
            R = C.upto(B, [a], shift=shift)
            if R and C.leak(B, C.four(R)):
                return True
    return play


two = lambda f: [f, f]
old = lambda lead, f, *how: two(on(lead, f(*how) if how else f))
T = (("place from the application", "the setting comes from the application: a message that was withdrawn before round 3 is signed", old(Three, late.forge, "place")),
     ("the note is formed", "the note of round 1 is formed: a forgery", old(Three, late.forge, "note")),
     ("last round of the form", "the late setting means round 3: a forgery", old(Three, late.forge, "none")),
     ("memory only", "a restart drops batch and requests: the key", old(Three, late.twice, "restart")),
     ("not spent, erased in the last round", "attempts are not spent, and round 3 erases them: the key", old(Three, late.twice, "plain")),
     ("list rises", "the list rises: a rejected response shows", two(listed_twice)), ("not spent", "attempts are not spent: the same", two(probed)), ("spent before round 1", "they are spent before round 1: the same", two(probed)),
     ("framed", "the message is framed: a string that begins with 255 is signed", old(Three, late.forge, "file")), ("mark", "a key file needs the mark: it is signed with none", old(Three, late.forge, "mark")),
     ("mu", "mu is formed: a forgery", old(Three, late.forge, "mu")), ("the request's own note", "the note of round 1 decides: a forgery", old(Three, late.forge, "setting")),
     ("note kept by the request", "the note is the request's own: a forgery", two(noted)),
     ("gate", "the gate: w shows under split requests", two(split(Three))), ("C15", "C15: a response on a w that was chosen after the seeds opened", two(chosen(Three, 3))),
     ("consent", "consent: a forgery", old(Three, late.forge, "none")), ("kept message", "it is tested on the kept message: a forgery", old(Three, late.forge, "kept")),
     ("consent names the message", "it names the message: a forgery", old(Three, late.forge, "message")), ("consent names the batch", "the batch: a signature with another signer set", old(Three, late.forge, "batch")),
     ("consent names the sharing", "the sharing: a signature under another key", old(Three, late.forge, "sharing")), ("consent is spent", "it is spent: two requests sign on one consent", old(Three, late.again)),
     ("test in the act that sends", "it is tested in the act that sends: a withdrawn message is signed", old(Three, late.forge, "withdrawn")),
     ("key file ends requests", "a key file ends open requests: a retired committee signs", old(Three, late.forge, "retired")),
     ("the reply waits for the word", "the reply to round 2 waits for the word: an honest request is lost", two(waits(Three))))
T_IDLE = (("pads", "the pads of loading and of rounds 2 and 3, with two honest signers", two(apart)), ("refusal ends the request", "the end of a request that finds no consent", two(second_reply)),
          ("erased in the last round", "the erasure in round 3 alone", old(Three, late.twice, "plain")), ("not spent", "the test on spent attempts alone, for two responses on one nonce (moulin_seeds_scalars.py gets the key by another move)", [on(Three, late.twice("plain")), on(Three, late.both)]))
V = (("a seed for each attempt", "a seed for each attempt: w of another attempt shows", two(later)), ("index in the stream", "the index in the stream: a response on a w with the honest stream twice", two(copied)),
     ("own fingerprints", "the own fingerprints stand: a response on a pick known before the request", two(ahead((2, 3)))), ("pad of round 1", "the pad of round 1: w shows under split requests", two(split(Four))),
     ("own seed", "the own seed is tested: a response on a w that was chosen after the seeds opened", two(chosen(Four, 1))), ("other seeds", "the other seeds: the same", two(chosen(Four, 3))),
     ("read by the kind", "a reply is read by the kind: the same", two(chosen(Four, 0))),
     ("test row", "round 3 keeps the test row: a rejected response shows", two(rejected(SHIFT))), ("cell row", "and the cell row: the same", two(rejected(0))),
     ("list rises", "the list rises: the same", two(listed_nine)), ("not spent", "attempts are not spent: the same", old(Four, late.probed)),
     ("not spent, erased in the last round", "attempts are not spent, and round 4 erases them: the key", old(Four, late.twice, "plain")),
     ("memory only", "a restart drops the batch: the key", old(Four, late.twice, "restart")), ("consent", "consent: a forgery", old(Four, late.forge, "none")),
     ("consent names the batch", "it names the batch: a signature with another signer set", old(Four, late.forge, "batch")),
     ("key file ends requests", "a key file ends open requests: a retired committee signs", old(Four, late.forge, "retired")),
     ("the reply waits for the word", "the reply to round 3 waits for the word: an honest request is lost", two(waits(Four))))
V_IDLE = (("echo", "the tags of the echoes, with two honest signers", two(ahead((3,)))), ("erased in the last round", "the erasure in round 4 alone", old(Four, late.twice, "plain")),
          ("not spent", "the test on spent attempts alone, for two responses on one nonce (moulin_seeds_scalars.py gets the key by another move)", [on(Four, late.twice("plain")), on(Four, late.both)]))

if __name__ == "__main__":
    controls(check, T + V, T_IDLE + V_IDLE, [honest((4,), 3, {}, 1, 12), honest((4, 2, 9), 3, {2: 1}, 2), honest((4, 9), 3, {1: 1, 2: 1, 3: 1}, 4), honest((4, 9), 4, {}, 2), honest((4, 9), 17, {j: 1 for j in range(9, 18)}, 2), key_file, comes_again(Three), comes_again(Four)], World)
    check("an incomplete round 3 opens the seed of the first signer once the judge hands over the missing message with no pad, and not under pads",
          all(bool(apart(World(i, d), True)) == bool(d) for i in range(2) for d in ([], ["pads"])))
    far = [W.far for d in ([], ["refusal ends the request"]) for i in range(2) for W in [World(i, d)] if not second_reply(W)]
    check("second replies opened %d and %d accepted responses under all rules, and %d and %d where a refusal does not end the request" % tuple(far), not any(far[:2]) and all(far[2:]))
    for k, c in count.items():
        check("kind %d: the stock verifier took %d signatures from %d attempts, and %d messages met a refusal in the last round" % (k, c["signed"], c["attempts"], c["refused"]), c["signed"] > 0 and c["refused"] > 0)
    print("     rows %d and %d, plays %d and %d, idle rows %d and %d" % (len(T), len(V), sum(len(x[2]) for x in T), sum(len(x[2]) for x in V), len(T_IDLE), len(V_IDLE)))
    sys.exit(bool(bad))
