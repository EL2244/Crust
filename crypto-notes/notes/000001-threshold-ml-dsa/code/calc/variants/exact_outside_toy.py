"""Yedoma run by outside servers (proofs/exact-outside.md), for OpenSSL's ML-DSA-65 verifier, with plays on the rules of Tables A to C that the code names.

Run: python3 exact_outside_toy.py        (about three minutes)
Signers, servers, a publisher and the coordinator take messages only. Each play fails under all rules and works with the rule or rules of its row dropped.
Unless said, one of four servers and two of five signers are corrupt, and the threshold of the group is 3.
Channels, MACs and runs are real. Set-up, key generation, batches and the links for reports are ideal. Most plays read true nonces to pick attempts and messages that sign, in place of many more runs.
"""
import sys

from _exact_outside_plays import *

done, tally = [], {}
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

FORGED, STORED, TWO, OUT, SET = "a forgery", "a false key is stored", "two signatures on one approval", "a false key is published", "a signature without an honest member of the set"
KEY = "64 attempts on one ask give the key and a forgery"
V1, V2, V3 = (dict(variants=(v,)) for v in ("V1", "V2", "V3"))
TABLE = [
    ("a key once on the list", FORGED, [repeated]),
    ("a profile that it has taken", FORGED, [lambda n: repeated(n, True)]),
    ("threshold from 1", FORGED, [threshold(0)]),
    ("threshold within the list", "a key is stored that never signs", [threshold(6)]),
    ("r from 1", "a key is stored that never signs", [no_batch]),
    ("own place", "under (V3) a signer outside the list stores an entry", [no_place_signed]),
    ("own place, a member of the list", "a signer outside the list stores an entry", [no_place]),
    ("group in pf", STORED, [other_group("list"), other_group("Tp")]),
    ("servers in pf", STORED, [other_servers]),
    ("dealer in pf", STORED, [dealt(named=True)]),
    ("the secret toward the signer in the key", FORGED, [as_signer]),
    ("the secret toward the server in the key", STORED, [as_servers]),
    ("a channel is filed under its own key", STORED, [renamed]),
    ("the MAC at the end", "a channel is lost", [cut("false"), changed]),
    ("ends in joined", "a channel is lost", [cut("reflect")]),
    ("the profile in the name", FORGED, [split_profile]),
    ("origin of the key", STORED, [dealt()]),
    ("origin of each set up", KEY, [dealt(seeds_=True), later("owner")]),
    ("admission for a stored key, origin of each set up", KEY, [later("before")]),
    ("no later dealer", KEY, [later("after")]),
    ("the list of a set up", KEY, [stranger()]),
    ("admission for a stored key, the list of a set up", KEY, [stranger(early=True)]),
    ("the name of a dealt set up is formed", "an own set-up is refused, and no batch runs on it", [first]),
    ("a set up is not replaced, the name of a dealt set up is formed", "a key loses its set-up, and its batches are refused", [lost]),
    ("a set up is not replaced, the name of a dealt set up is formed, the digest of a set up", KEY, [later("copy")]),
    ("a set up is not replaced", "a key loses its set-up, if a named owner deals twice on one salt", [again("lost")]),
    ("a set up is not replaced, the digest of a set up", KEY + ", beside such an owner", [again("s1")]),
    ("an entry once", "an entry under a profile outside the game changes its key", [false_vouch("again")]),
    ("tests on the profile of a publisher", OUT, [published("zero")]),
    ("reports from positions of the list", OUT, [published("wrap")]),
    ("pf from the key", STORED, [other_group("list", told=True)]),
    ("pk from the key", STORED, [false_vouch("told")]),
    ("pf from its own profile", STORED, [other_group("list", mine=True)]),
    ("all servers vouch", STORED, [false_vouch("one"), false_vouch("one", **V3)]),
    ("a vouch, all servers vouch", STORED, [false_vouch("none")]),
    ("pk in a vouch", STORED, [false_vouch("swap"), false_vouch("swap", **V3)]),
    ("kid in a vouch", "an entry is stored that never signs", [false_vouch("kid")]),
    ("lengths of an entry", "an entry is stored that never signs", [false_vouch("moved")]),
    ("a position reports once", OUT, [published("twice")]),
    ("enough reports", OUT, [published("few")]),
    ("pf in a report", OUT, [published("pf")]),
    ("pk in a report", OUT, [published("pk")]),
    ("a word", FORGED, [borrowed("no word")]),
    ("a word names the entry", FORGED, [borrowed("entry")]),
    ("a word names the context", FORGED, [borrowed("context")]),
    ("a word serves one ask", TWO, [two("word")]),
    ("the binding is on disk", TWO, [two("unbound")]),
    ("first byte", "a signature in the form with a pre-hash", [prehash]),
    ("mu is formed", FORGED, [borrowed("told mu")]),
    ("mu in the ask", FORGED, [borrowed("mu"), borrowed("mu", **V3)]),
    ("pf in the ask", FORGED, [borrowed("pf")]),
    ("G in the ask", TWO, [two("moved")]),
    ("ticket in the ask", "a lie bars the message from its batches", [no_ticket]),
    ("I in the ask", SET, [named_set("sets")]),
    ("variants from the entry, variants from the key", "a signature under (V1) on an ask that names no set", [named_set("plain")]),
    ("all members of I", SET, [named_set("others", ("V1", "V2")), named_set("others", ("V1", "V3"))]),
    ("a ledger opens at a pass only", FORGED, [cheaters("early")]),
    ("all ledgers are held", TWO, [two("late"), two("process")]),
    ("an ask is taken once", TWO, [two("replay"), two("replay", **V1), two("replay", **V2), two("replay", **V3)]),
    ("one kid", FORGED, [cheaters("mixed")]),
    ("one O", TWO, [two("O", 5, T=3, named=True)]),
    ("kid from the ledgers", FORGED, [cheaters("kid")]),
    ("the list from the key", FORGED, [cheaters("list")]),
    ("the threshold from the key", FORGED, [cheaters("Tp")]),
    ("count of G, lengths at a take", FORGED, [borrowed("shift")]),
    ("lengths at a signer, lengths at a take", FORGED, [borrowed("long G")]),
    ("I once", FORGED, [cheaters("twice")]),
    ("positions of the list", FORGED, [cheaters("wrap")]),
    ("size of I", FORGED, [cheaters("size")]),
    ("a channel with each", FORGED, [cheaters("no channel")]),
    ("the sum holds", FORGED, [cheaters("false")]),
    ("each proof holds", FORGED, [cheaters("false", **V2), cheaters("false", **V3)]),
    ("each position once", FORGED, [cheaters("repeat", **V2), cheaters("repeat", **V3)]),
    ("enough hold", FORGED, [cheaters("size", **V2), cheaters("size", **V3)]),
    ("keys from the list", FORGED, [cheaters("keys", **V2), cheaters("keys", **V3)]),
    ("a full ledger drops nothing", TWO, [two("full")]),
    ("an ask enters each ledger", "the second batch refuses a true ask", [first_only]),
    ("T approvers, S is O", TWO, [two("helpers", approvers=2)]),
    ("mu from the ledger, the ask is in a ledger, open at the last check", "a forgery with no ask at all", [no_ask("sign")]),
    ("the ledger of the attempt at the start", "Low opens on the ask of another key", [cheaters("low")]),
    ("the ledger of the attempt at the start, the ledger of the attempt at the last check", FORGED, [cheaters("any")]),
    ("mu from the ledger", FORGED, [borrowed("run")]),
    ("no request of the main file", FORGED, [no_ask("caller")]),
    ("senders of Top are formed", "Top opens on one message, and the attempt signs another that was chosen after it", [steered]),
    ("open at the last check", TWO, [two("overlap")]),
    ("check 3 may be last", TWO, [two("band", omega=38)]),
    ("a mark in each ledger", TWO, [two("books")]),
    ("the mark goes with the Verdict", TWO, [two("held", T=3, one=True)]),
    ("a used ask stays used", TWO, [two("spoilt", T=3, one=True)]),
    ("a restart drops batches", "a spent gate serves again, and Low of an attempt with too many hints shows bare", [spent_gate]),
    ("a restart drops batches, a ledger opens at a pass only", TWO, [two("restart")]),
    ("the ask in the name of a run", "three signatures on two approvals", [mixed_asks]),
    ("Verify", "a false signature goes out with no hints", [false_z]),
]
IDLE = [
    ("keys of servers apart", "keys of servers apart", [shared_key(x) for x in ("list", "channel", "signer")]),
    ("a member of the list", "a vouch for members only", [no_place]),
    ("a peer from a profile", "peers from a profile", [peers("stranger")]), ("not its own key, keys of servers apart", "the refusal of the own key, also with no test on keys apart", [peers("self")]), ("roles in the name", "roles in the name", [peers("two")]),
    ("own salt", "the own salt", [replayed("salts")]), ("steps of a channel once", "each step once", [replayed("steps")]), ("the name in the key", "the name in the key", [copied]),
    ("admission for a stored key", "admission for a stored key only", [later("before"), stranger(early=True)]), ("the digest of a set up", "the digest of a set-up", [later("copy"), again("s1")]), ("lengths of salts", "lengths of salts", [short_salt]), ("not V2 with V3", "the refusal of (V2) with (V3)", [cheaters("size", variants=("V2", "V3"))]), ("ends in a vouch", "ends in a vouch", [false_vouch("carried")]),
    ("a link for each position", "a link for each position", [published("cheaters"), published("honest")]),
    ("length of the context", "the length of the context", [short]), ("lengths at a signer", "lengths at a signer", [borrowed("long G")]),
    ("count of G", "the count of G", [borrowed("shift")]), ("lengths at a take", "lengths at a take", [borrowed("shift"), borrowed("long G")]),
    ("kid in the ask", "kid in the ask", [borrowed("other key")]), ("md in the ask", "md in the ask", [borrowed("md")]), ("ends in an approval", "ends in an approval", [borrowed("other server")]),
    ("I at a signer", "tests on I at a signer", [named_set("short")]), ("own position", "the own position", [named_set("without")]),
    ("variants from the entry", "variants from the entry", [named_set("plain")]), ("variants from the key", "variants from the key", [named_set("plain")]),
    ("one list of preparers", "one list of preparers", [two("prep", 5, M=4, T=3)]), ("a ledger outlasts its attempts", "a ledger that outlasts its attempts", [two("early drop")]),
    ("T approvers", "T approvers", [two("helpers", approvers=2)]), ("S is O", "S = O", [two("helpers")]),
    ("the ask is in a ledger", "the test that a ledger holds the ask", [no_ask("sign")]),
    ("open at the start", "open at the start", [two("start")]), ("the ledger of the attempt at the last check", "the ledger of the attempt at the last check", [cheaters("any")]),
]
FORMS = (("three servers", 3, {}), ("four servers, no folds", 4, dict(flat=True)), ("any three of four", 4, dict(T=3, O=(1, 2, 4))), ("three of five, named in the batch", 5, dict(T=3, named=True, O=(1, 3, 5))),
         ("three of four preparers among five", 5, dict(M=4, T=3, O=(2, 3, 4))), ("a named set", 4, dict(flat=True, **V1)), ("MACs apart, one of them false", 4, dict(flat=True, false=True, **V2)),
         ("signatures, one of them false", 4, dict(flat=True, false=True, **V3)), ("a named set with MACs apart, one of them false", 4, dict(flat=True, false=True, variants=("V1", "V2"))), ("a named set with signatures", 4, dict(flat=True, variants=("V1", "V3"))), ("a restart between signatures", 4, dict(flat=True, between="restart")),
         ("new channels between signatures", 4, dict(flat=True, between="channels")), ("a key of a named owner", 4, dict(flat=True, owner=b"owner")), ("a server that makes no test", 4, dict(flat=True, cheats=True)))
if len(sys.argv) > 1: TABLE, IDLE, FORMS = ([x for x in t if any(a in x[0] for a in sys.argv[1:])] for t in (TABLE, IDLE, FORMS))
controls(check, [(r, r + ": " + t, p_) for r, t, p_ in TABLE], IDLE, [honest(tally, label, N, **o) for label, N, o in FORMS])
for label, t in tally.items(): print("    %s: %d asks and %d attempts give %d signatures that OpenSSL accepts, each the standard's on its nonce" % (label, t.asks, t.tries, t.good))
print("in all %d asks, %d attempts and %d signatures; %d asks named a batch whose attempts were all closed" % tuple(sum(getattr(t, x) for t in tally.values()) for x in ("asks", "tries", "good", "late")))
print("%d rows with %d plays, %d idle rows with %d plays" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(len(x[2]) for x in IDLE)))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
