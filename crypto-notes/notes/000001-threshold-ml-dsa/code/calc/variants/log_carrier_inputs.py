"""Gyre on a log, links and messages (proofs/gyre-async.md, section 11.1): carriers that take bytes, and one play for each tested rule of Tables A and B.

Run:  python3 log_carrier_inputs.py   (under one minute)

Four parties stand in the order of their keys, a dealing has degree 1, and one party cheats. The network reads, changes and delivers all bytes.
Hashes, signatures and the KEM are ideal, and counts end at 64. The library is small: it has no hello (R4), no catch-up (W3), and no pace of joins or field of open sessions (W4), and a DEAL is valid if it stands in a list.
Value: the adversary reads f + 1 points of a dealt value, or fixes its bits. Late: it reads one honest memory or medium after the close. Stall: an honest message has not counted when the play ends.
The last lines play the limits of that section under all rules, each with the same move past its bound.
"""
import sys

from _log_carrier_more import *

R, A = dict(renew="ratchet"), dict(admit=True)
TABLE = [
    ("form fixed", "the form from the operators: value, under a form with a broken classical exchange and no KEM", [weak_form]),
    ("form fixed", "the same rule: a stranger passed with no admission", [skip_admission]),
    ("secret hidden", "the signature behind the lasting secret stays: value, if the dealer's source is known", [known_source]),
    ("memory only", "memory only: value, from a medium of the dealer or of a receiver", [medium(0), medium(1)]),
    ("admit context, challenge length, own bytes last", "the context of admission, 32 bytes and the own bytes after them: a false frame", [admit_as_capsule]),
    ("kind context, role signed", "a context for each kind of link and the role under the signatures: value, late, from a voter", [led_to_voter("side")]),
    ("dial kind, process signs", "a voter takes no dial for frames and signs for no frame link: value, late", [led_to_voter("frame")]),
    ("lower dials, peer lower", "the lower key dials, at both ends: stall", [both_dial]),
    ("own life at E", "an own life at E: value, late, from a process that started again and misses the close", [after("restart", 1, 0, True)]),
    ("own life at H", "an own life at H: the same", [after("restart", 0, 1, True)]),
    ("erased at E", "no erased session at E: value, late, after a lapse and a lost close", [after("lapse", 1, 0, True)]),
    ("erased at H", "no erased session at H: the same", [after("lapse", 0, 1, True)]),
    ("open at E", "an open session at E: value, late, after a restart and the close, in a committee that is its own target", [after("both", 1, 0, own=True)]),
    ("open at H", "an open session at H: the same", [after("both", 0, 1, own=True)]),
    ("side key", "the key of a side link from ns: a false entry", [fake_sequencer]),
    ("second signature", "the second signature on a side link: a stranger spent the answer of a party", [spend_by_stranger]),
    ("role", "a link for each role: stall of a fetch", [one_key_two_roles]),
    ("role signed", "the role under the signatures: stall, after one changed byte, while empty records keep the link", [changed_role]),
    ("side by end", "a side link for each end: stall of two voters that fetch from each other", [mutual]),
    ("ratchet confirms", "a ratchet comes with confirmations: stall, beside a cheating log", [forced_steps]),
    ("silence ends", "a silent link ends: a lost frame", [dropped(False), dropped(True)]),
    ("erase ends dials", "an erasure ends dials: value, late", [pending("H"), pending("E"), pending_key]),
    ("counts go on", "counts go on across a step: a lost frame", [lost_over_step]),
    ("confirm first", "a confirmation goes ahead: stall, beside a cheating log", [backlog]),
    ("empty passes", "an empty record passes: an idle link ended, and a new key was signed", [kept_idle(False)]),
    ("marked counted", "marked records raise the count: a lost frame, on a link that old records keep", [kept_idle(True)]),
    ("one listener", "one carrier listens under a key: a note never reached the voter, while empty records keep the link", [two_listeners]),
    ("dial kind", "a process takes no side dial: the same", [side_to_process]),
    ("gathered", "steps for sessions that it did not join are gathered: stall, beside a cheating log", [unjoined_steps]),
    ("slow growth", "the wait grows slowly: a frame had not counted after 100 waits", [idle_links(3)]),
    ("close read", "each close counts as an erasure: value, late, at a process that started again and did not join, or at a target", [after("restart", 0, 1, own=True), after("restart", 1, 0, own=True), silent_target]),
    ("resend closes", "closes go again while the field is empty: the first of two closes was lost", [two_closes]),
    ("output stays", "the fetch of an output stays open until its CERT passes: stall", [junk_cert]),
    ("key signed", "the first signature: value", [key_of_network]),
    ("capsule signed", "the second signature on a frame link: a false frame", [capsule_of_network()]),
    ("open ends", "only open ends an older link: a stranger ended a live link", [end_by_stranger]),
    ("open erases", "the draws go at open: value, late, under a ratchet", [late(0, **R), late(1, **R)]),
    ("ratchet erases", "a step of the ratchet erases: value, late", [late(0, **R), late(1, **R)]),
    ("pass no proof", "a pass proves nothing: a false frame", [capsule_of_network(**A)]),
    ("failure free", "a failure counts against no key: stall", [bar]),
    ("admit signed", "the signature of admission: a stranger passed", [pass_by("junk"), pass_by("other")]),
    ("challenge fresh", "a draw for the connection: a stranger passed on recorded bytes", [pass_by("replay")]),
    ("dialed signed", "the dialed key in admission: a cheater passed in the name of its dialer", [pass_by("relay")]),
    ("admit ns", "ns in admission: a pass across two launches", [two_launches(True)]),
    ("ns signed", "ns in the texts of a link: a link across two launches", [two_launches(False)]),
    ("no frames on side", "frames go on no side link: value, late, from a voter", [frames_on_side]),
    ("ping first", "a ping goes ahead: an answer came after its span", [late_ping]),
    ("only ping", "the order of hand-over (shortest first in its place): stall, if a turn carries only the short messages", [behind_give, behind_ping]),
    ("bundle sealed", "bundles under the scheme of item 2 (a tag of one byte in its place): a false echo", [short_tag(3)]),
    ("side sealed", "class 2 under it (the same): a false entry", [short_tag(2)]),
    ("class tagged, class by kind", "the class under the tag and by the kind of link: a fetched committee read as a false frame", [committee_as_frame]),
    ("class tagged", "the class under the tag: a lost frame was confirmed", [changed_class]),
    ("one record, begun unchanged", "one record and its bytes unchanged: a false frame with a tail of zeros, beside a cheating log", [zero_tail]),
    ("one record", "one record alone: a false frame under the inner pad of another step, beside a cheating log", [over_step]),
    ("tag", "the tag: a false frame", [flipped]),
    ("own count", "the own count: a lost frame was confirmed", [lose("skip")]),
    ("count wrap", "the end of the count: the same", [lose("wrap")]),
    ("tag first", "no part before the tag: a cut used the name", [cut_frame(True)]),
    ("no end at verdict", "no end at a verdict: stall on repeats", [repeats]),
    ("confirm tagged", "a confirmation under the tag: a lost frame", [lose("ack")]),
    ("confirm handed", "only what was handed on is confirmed: a lost frame", [lose("part")]),
    ("resend frames", "frames go again: stall", [cut_frame(False)]),
    ("resend entries", "entries of open sessions go again: a lost entry", [lost_entry]),
    ("resend newest", "the newest message goes again: a lost close, beside an open session", [lost_close]),
    ("end erases", "an end erases: value, late", [late(0, True), late(1, True)]),
    ("erase drops", "an erasure drops the queue: value, late, from deal frames or gives", [late(0, sent=False), late(0), late_gives]),
    ("erase acts", "an erasure ends the link or moves the ratchet: value, late", [late(1), late(1, **R)]),
    ("no small cap", "no smaller cap: stall", [long_frame]),
    ("sender frame", "the sender of a frame from the link: a false frame", [cheat(lambda w: message(1, w.lie(2, 1)), gain="false")]),
    ("sender bundle", "the sender of a bundle: a false echo", [cheat(lambda w: message(3, bundle([w.lie(2, 1, ECHO, 1, bytes(32))])), gain="false")]),
    ("sender class 2", "the sender of class 2: a cheater spent the answer of a party", [cheat(lambda w: junk_answer(w, 2, 1), "S", "side", "spent")]),
    ("bundle wait", "one wait for a bundle: no hold", [lone_echo]),
    ("reply role", "the sequencer sends by role: stall, beside a client under the key of the party, while empty records keep the links", [client_under_party_key]),
    ("all voters", "all voters after each wait: stall", [fetch_beside("silent", "stall")]),
    ("served store", "no other store is served: value, two bits from vectors of M1", [other_store]),
    ("open fetch", "an object only for an open fetch (a pushed one counts as an entry in its place): no hold, on two DEALs", [pushed_deal]),
    ("fetch digest", "the digest of an object, at the carrier and in the library: false bytes were taken", [fetch_beside("false", "false")]),
    ("fetch stays", "a failure leaves the fetch open: stall", [fetch_beside("false", "stall")]),
]
IDLE = [
    ("admit context", "the context of admission alone", [admit_as_capsule]),
    ("challenge length", "32 bytes alone", [admit_as_capsule]),
    ("own bytes last", "the order of the own bytes alone", [admit_as_capsule]),
    ("admit context, challenge length", "context and length of admission", [admit_as_capsule]),
    ("own bytes signed", "the dialer's bytes in admission", [pass_by("replay"), pass_by("relay")]),
    ("dialer signed", "the dialer's key in admission", [pass_by("other"), pass_by("relay")]),
    ("secret context", "the context of the lasting secret", [ask_for_secret]),
    ("secret context, challenge length", "that context and 32 bytes", [ask_for_secret]),
    ("kind context", "a context for each kind alone", [led_to_voter("side")]),
    ("process signs", "the role of the signer alone", [led_to_voter("frame")]),
    ("labels", "labels of steps", [reflect, long_nonce]),
    ("one length", "one length", [long_nonce]),
    ("labels, one length", "labels and lengths", [reflect, long_nonce]),
    ("lower dials", "the lower key at E alone", [both_dial]),
    ("peer lower", "the lower key at H alone", [both_dial]),
    ("peer picked", "a peer from an approved committee", [outsider]),
    ("one place", "one place for a repeat", [many_copies]),
    ("own length", "the wait of the start", [idle_links(0), idle_links(3)]),
    ("one name", "each name is owed once", [repeated_give]),
    ("class by kind", "the class by kind alone", [committee_as_frame, cheat(lambda w: message(2, entry(1, w.sid, MSG, b"x"))), cheat(lambda w: message(1, w.lie(2, 1)), "S", "side")]),
    ("one record", "one record alone, for a tail of zeros or a splice", [zero_tail, splice]),
    ("begun unchanged", "begun bytes alone", [zero_tail, over_step]),
    ("count at most", "a count at most the own one", [big_count]),
    ("length fills", "the length fills the record", [cheat(lambda w: message(1, w.lie(0, 1)) + b"over"), cheat(lambda w: message(1, w.lie(2, 1))[:-3])]),
    ("frame cap", "the cap on class 1", [cheat(lambda w: message(1, w.lie(0, 1, body=bytes(LARGEST))))]),
    ("type by role", "types by role", [cheat(lambda w: message(2, entry(1, w.sid, MSG, b"x")), "S", "side"), cheat(lambda w: message(2, b"\3\1" + bytes(32)), "S", "side")]),
    ("asked node", "a node that it asked", [fetch_beside("unasked")]),
]
HONEST = [whole_run(N, chain, renew=r, admit=a, confirm=c) for N in (4, 7) for chain in (False, True) for r in ("session", "ratchet") for a, c in ((False, False), (True, True))]
HONEST += [whole_run(4, False, renew=r, admit=a, confirm=not a) for r in ("session", "ratchet") for a in (False, True)] 
HONEST += [resharing(renew=r, low=x) for r in ("session", "ratchet") for x in (False, True)] + [staggered(renew=r, confirm=c) for r in ("session", "ratchet") for c in (False, True)]
LIMITS = [      # the limit, its plays, the bound, and plays past the bound
    ("value, late: under a ratchet a process that started again and misses the close has what is owed to its old life, as listener or dialer", [after("restart", 0, 1, True, **R), dialer_again(False)], "if it reads the close", [after("restart", 0, 1, **R), dialer_again(True)]),
    ("value, late: the same with new keys, in a committee that is its own target", [after("restart", 0, 1, True, own=True), after("restart", 1, 0, True, own=True)], "if it reads the close", [after("restart", 0, 1, own=True), after("restart", 1, 0, own=True)]),
    ("value, late: under a ratchet a frame comes after the close", [after("close", 0, 1, **R)], "with new keys", [after("close", 0, 1)]),
    ("value, late: under a ratchet a frame comes again after the close", [came_again(0)], "after the next step", [came_again(1)]),
    ("value, late: under a ratchet a target steps up to a span after the close", [late_step(0)], "in the next span", [late_step(1)]),
    ("value, late: the log holds the close back from a member or a target", [close_held(False), close_held(False, True)], "if it reads the close", [close_held(True), close_held(True, True)]),
    ("value, late: the dealer is two steps ahead, and the receiver has taken one or two", [peer_ahead(0), peer_ahead(1)], "after three steps", [peer_ahead(2)]),
    ("value, late: each of ten held records starts the wait of a link again, which stands after 22 waits", [held_records(10, 22)], "after 23, or after 5 with one record", [held_records(10, 23), held_records(1, 5)]),
    ("value, late: a read of memory or disk where the own fresh bytes are known", [own_source(True, d, **k) for d in (False, True) for k in ({}, R)], "where they are not known", [own_source(False, d, **k) for d in (False, True) for k in ({}, R)]),
    ("stall: a cheating log forces two steps in each span, each on a message on its way", [two_steps(2)], "with a third try in a span", [two_steps(3)]),
]


def main():
    bad = []

    def check(text, ok):
        print("pass" if ok else "FAIL", text)
        ok or bad.append(text)

    controls(check, TABLE, IDLE, HONEST, Wire)
    for text, plays, bound, past in LIMITS:
        a, b = (sum(bool(p(Wire(i))) for i, p in enumerate(x)) for x in (plays, past))
        check("works under all rules, %s: %d of %d, and %d of %d %s" % (text, a, len(plays), b, len(past), bound), a == len(plays) and b == 0)
    print("plays: %d on %d rows; tries with no outcome: %d on %d rows; limits: %d" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE), len(LIMITS)))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
