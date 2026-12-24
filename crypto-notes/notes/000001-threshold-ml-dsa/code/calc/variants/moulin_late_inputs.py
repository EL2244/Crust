"""Unaided Moulin under late approval, alone and under the layer for identifiable abort, on messages (proofs/moulin-unaided.md, Tables A and C; ideas/test-hidden/moulin-unaided-identify.md, Rules of an audit, where a call is named an audit).

Run:  python3 moulin_late_inputs.py   (about two minutes)

Real: ML-DSA-65 keys, rows over F_{P^3}, Lift, Pick, the four rounds with pads and the cover, steps 1, 2 and 5 of a call with the entries modulo P, and the verifier of the package cryptography.
Ideal: the dealt keys, the engine with the loading of the key, a Gaussian nonce and the signatures of the layer.
The call on the loading runs on rounds 11 to 17 of a resharing, among old parties. There digests, pads, echoes, entries and disputes are real, and the values under the pads are random.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _moulin_late_plays import *

bad, count = [], dict(attempts=0, signed=0, refused=0, waited=0, cleared=0)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(N, places, per, layer=False, na=16):
    """Each party tests consent at its own place. Each third message is refused by a party that tests late."""
    def run(W):
        C, ok = Lead(W, N, (), layer, places, False), True
        late = [j for j in C.all if places.get(j, 4) == 4]
        B = C.batch(na, setting=4 if late else 1)
        for n, t in enumerate(range(0, na, per)):
            msg, no = MSG + b"%d" % n, late[:1] if n % 3 == 2 else []
            give = lambda who: [C.approve(B, msg, [j]) for j in who]
            give(set(C.all) - set(late))
            if layer:
                C.notices(B, msg)
            R = C.first(B, list(range(t, t + per)), msg, 4 if late else 1)[0] if layer else C.upto(B, list(range(t, t + per)), msg)
            give(set(late) - set(no))
            if layer:
                C.notices(B, msg)
                out, gone = C.last(R)
                ok &= not gone and bool(out) != bool(no)
            else:
                out, gone = C.absent(lambda: C.four(R))
                ok &= gone == no
            got = C.signed(B, msg, out)
            ok &= not (no and got) and all((z == C.true(B, a, x)).all() == B["E"].bit(a, x) for a, x, z in out)
            if layer and out:
                shown = C.call([R], [a for a, _, _ in out])
                ok &= [a for a, _, _ in shown] == [a for a, x, _ in out if B["E"].bit(a, x)]
                en = C.entries(B, out[0][0])
                ok &= all(en[i][0][j] == en[j][0][i] for i in en for j in en if i != j)
                count["cleared"] += len(shown)
            count["attempts"] += per
            count["signed"] += len(got)
            count["waited" if layer else "refused"] += not out if layer else len(gone)
        return ok and all(r == "consent" for _, _, r in W.refused)
    return run


def key_file(W):
    """Under the layer at setting 4, parties that hold the mark sign the key file."""
    C = Lead(W, 3, (), True, {}, False)
    B = C.batch()
    C.ask(B["S"], "mark", file=ONE)
    for a in range(8):
        C.approve(B, ONE)
        C.notices(B, ONE)
        if C.signed(B, ONE, C.last(C.first(B, [a], ONE, 4)[0])[0]):
            return not W.refused


two = lambda f: [f, f]
A = (("place from the application", "the place of the test comes from the application: a message that was withdrawn before round 4 is signed", two(forge("place"))),
     ("the note is formed", "the note of round 1 is formed: a forgery", two(forge("note"))),
     ("memory only", "a restart drops batch and requests: the key", two(twice("restart"))),
     ("list rises", "the list rises: the key", two(twice("list"))), ("not spent, erased in the last round", "attempts are not spent, and round 4 erases them: the key", two(twice("plain"))),
     ("not spent", "attempts are not spent: a rejected response shows", two(probed)), ("spent before round 1", "they are spent before round 1: the same", two(probed)),
     ("framed", "the message is framed: a string that begins with 255 is signed", two(forge("file"))), ("mark", "a key file needs the mark: it is signed with none", two(forge("mark"))),
     ("mu", "mu is formed: a forgery", two(forge("mu"))),
     ("the request's own note", "the note of round 1 decides, when the setting has changed: a forgery", two(forge("setting"))),
     ("consent", "consent: a forgery", two(forge("none"))), ("kept message", "it is tested on the kept message: a forgery", two(forge("kept"))),
     ("consent names the message", "it names the message: a forgery", two(forge("message"))), ("consent names the batch", "the batch: a signature with another signer set", two(forge("batch"))),
     ("consent names the sharing", "the sharing: a signature under another key", two(forge("sharing"))),
     ("consent is spent", "it is spent: two requests sign on one consent", two(again)),
     ("test in the act that sends", "it is tested in the act that sends: a withdrawn message is signed", two(forge("withdrawn"))),
     ("key file ends requests", "a key file ends open requests: a retired committee signs", two(forge("retired"))))
A_IDLE = (("pads", "pads, with two honest signers", [apart("none"), apart("message")]), ("refusal ends the request", "the end of a request that finds no consent", two(second_reply)),
          ("erased in the last round", "the erasure in round 4 alone", two(twice("plain"))),
          ("not spent", "the test on spent attempts alone, for two responses on one nonce (moulin_late_scalars.py gets the key by another move)", [twice("plain"), both]))
L = (("zero check in round 4", "the check on b = 0 leaves with round 4: eight accept bits show", two(bits)),
     ("sent round 4", "a call lists attempts whose round 4 was sent, against a call on an attempt that waits: a forgery", two(called("waiting"))),
     ("sent round 4", "the same beside an attempt that was sent: a forgery", two(called("beside"))),
     ("sent round 4, refusal ends the request", "both that test and the erasure, after a reply that found no consent: a forgery", two(called("refused"))),
     ("sent round 4, refusal ends the request", "the same after a reply that failed C3: a forgery", two(called("short"))),
     ("listed once", "an attempt is listed once: a rejected response shows", two(missed("again"))), ("own entry", "the own entries stand: the same", two(missed("own"))),
     ("check in the call", "values show after C6: the same", two(missed("plain"))),
     ("equal digests", "listed digests equal the own one: the key of an honest pair", two(paired("split"))), ("places are formed", "places are formed: the same", two(paired("places"))),
     ("signature in a dispute", "a dispute tests the signature: the same", two(paired("false"))), ("own digest in a dispute", "on the own digest: the same", two(paired("old"))),
     ("entry is false", "and that the entry is false: the same", two(paired("true"))),
     ("the mark ends the run, digests again", "the end of the run at a call on the loading and the second test of digests: the same", two(loading(3, "after"))),
     ("at an echo of openings, the mark ends the run, digests again", "these two and the round of the call, after a commitment: the same", [loading(2, "after"), loading(5, "after")]),
     ("at an echo of openings, equal digests", "the round of the call and equal digests: the same", two(loading(3, "before"))),
     ("a failed check leaves the call open", "a failed C6 leaves the call open: an honest party is absent", two(blamed("check"))),
     ("setting in the task", "the task names the setting: the same", two(blamed("mixed"))), ("the batch keeps the setting", "the batch keeps it: the same", two(blamed("changed"))),
     ("setting of the coordinator", "the coordinator follows it: the same", two(blamed("setting"))),
     ("coordinator tests the message", "it tests that the message is framed: the same", two(blamed("unframed"))), ("key file on notices", "it asks for a key file on notices: the same", two(blamed("file"))),
     ("full set of notices", "the reply to round 3 waits for all notices: the same", two(blamed("none"))), ("notices are spent", "it spends them: the same", two(blamed("twice"))))
L_IDLE = (("refusal ends the request", "the erasure at a refusal alone", [called("refused"), called("short")]), ("echo", "signatures of echoes, with two honest signers", two(unsigned())),
          ("at an echo of openings", "the round of the call alone", [loading(n, w) for n in (2, 3) for w in ("before", "after", "never")]),
          ("the mark ends the run", "the end of the run alone", [loading(2, "after"), loading(3, "after")]), ("digests again", "the second test of digests alone", [loading(2, "after"), loading(3, "after")]))

if __name__ == "__main__":
    controls(check, A + L, A_IDLE + L_IDLE, [honest(3, {}, 1), honest(3, {2: 1}, 2), honest(3, {1: 1, 2: 1, 3: 1}, 4), honest(17, {j: 1 for j in range(9, 18)}, 2, na=8),
                                             honest(3, {}, 1, True), honest(3, {}, 4, True), honest(5, {}, 2, True, 8), honest(3, {1: 1, 2: 1, 3: 1}, 2, True, 8), key_file, honest_tail(3), honest_tail(6), honest_tail(7)], World)
    joint = [(r.split(", "), plays) for r, _, plays in A + L if ", " in r]
    check("the moves of the %d rows that join rules fail with any one of these rules kept" % len(joint), not any(p(World(i, set(r) - {k})) for r, plays in joint for k in r for i, p in enumerate(plays)))
    check("the stock verifier took %(signed)d signatures from %(attempts)d attempts; %(refused)d messages met a refusal in round 4 and %(waited)d got no reply to round 3; calls showed %(cleared)d accepted responses" % count, count["signed"] > 0 and count["refused"] > 0)
    far = lambda play, rule: [W.far for i in range(2) for W in [World(i, [rule])] if not play(W)]
    check("with their rules dropped, the second replies got %d and %d responses, and %d and %d calls with false entries passed both echoes and met C6" % (*(x := far(second_reply, "refusal ends the request")), *(y := far(unsigned(), "echo"))), all(x + y))
    check("the false entries show a response once the judge hands over the hidden shares, and not under the test of echoes", all(bool(unsigned(True)(World(i, d))) == bool(d) for i in range(2) for d in ([], ["echo"])))
    check("a second reply opens a rejected response once the judge hands over the sum of the check shares, and not where a refusal ends the request",
          all(bool(second_reply(World(i, d), True)) == bool(d) for i in range(2) for d in ([], ["refusal ends the request"])))
    check("an incomplete round 4 gives a signature once the judge hands over the missing message with no pad, and not under pads",
          all(bool(apart("none", True)(World(i, d))) == bool(d) for i in range(2) for d in ([], ["pads"])))
    print("     rows %d and %d, plays %d and %d, idle rows %d and %d" % (len(A), len(L), sum(len(x[2]) for x in A), sum(len(x[2]) for x in L), len(A_IDLE), len(L_IDLE)))
    sys.exit(bool(bad))
