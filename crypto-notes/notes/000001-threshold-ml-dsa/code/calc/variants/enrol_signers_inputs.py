"""Unaided Moulin and Graupel on enrolled pads as messages between parties, with tests that include those of Tables A and B in proofs/enrolled-pads-signers.md.

Run: python3 enrol_signers_inputs.py
The KEM, signatures, hash trees, the engines and the cover of a release are ideal. Values are linear forms over a small field, and the rank of the view decides whether the key shows.
The key is lost once the honest old places have erased and no T' honest new places hold true shares, also after a second claim on true data.
"""
import sys
from _enrol_signers_later import *


def check(text, ok): print(("ok   " if ok else "FAILED ") + text, flush=True)
def on(signers): return lambda f, *a: [lambda n, s=s, z=z: f(n, s, *z, *a) for s in signers for z in ((4, 3), (5, 4))]


both, moulin, graupel = on(("moulin", "graupel")), on(("moulin",)), on(("graupel",))
HONEST = [lambda n, a=(s, N, T, C, how, gap): calm(n, *a) for s, how in (("moulin", "made"), ("graupel", "made"), ("graupel", "dealt")) for N, T in ((4, 3), (5, 4)) for C in (set(), {1}, most(T)) for gap in (False, True)]
HONEST += both(dropped)
KERNEL = [lambda n, s=s, N=N: kernel(n, s, N) for s in ("moulin", "graupel") for N in (4, 5)]
WIDE = [lambda n, s=s, N=N: all_deal(n, s, N) for s in ("moulin", "graupel") for N in (6, 7)]
FORKS = [lambda n, s=s, N=N: two_claims(n, s, N, 3, True) for s in ("moulin", "graupel") for N in (5, 6)]
KEY, SUM, LOST, SEED, STOP = "the key shows", "a sum on the key shows", "the key is lost", "a batch is ready on a seed that no seed opening gave", "no T' honest places share keys"
TABLE = (
    ("first keys", "keys of a candidate serve no key generation: " + LOST, both(reused)), ("own keys", "the own signing key at the index: " + KEY, both(stranger)),
    ("own keys at a dealer", "the same before a dealt record: " + KEY, graupel(dealt_stranger)),
    ("code listed", "a listed form and code: " + SUM, both(short_code, "made", False)), ("code listed, code sizes", "the same and the sizes of the code: " + KEY, both(short_code, "made")),
    ("code listed at a dealer, code listed by the dealer, code sizes", "the same before a dealt record, at the place and at the dealer: " + KEY, graupel(short_code, "dealt")),
    ("candidates enrol, new place", "keys of a first place serve no enrolment, and each call makes a place: fewer than T places hold the key", both(first_enrols)),
    ("hash covers", "the hash covers signing keys: a claim from deals of cheaters only", both(relisted, "keys")),
    ("values in the stream", "the stream of a first tree reads its values: under a source that repeats " + KEY, both(replayed)),
    ("roots first", "roots before the coin: " + LOST, both(false_tree, "late")), ("proofs verified", "all proofs before the store: " + LOST, both(false_tree, "plain")), ("sum of Y", "the sum of Y: " + LOST, both(false_tree, "plain")),
    ("root formed", "the listed root: " + LOST, both(false_tree, "root")), ("lists formed", "the tested lists: " + LOST, both(false_tree, "lists")), ("weights formed", "the own weights: " + LOST, both(false_tree, "weights")),
    ("pin in the proof", "the pin joins the proof: " + LOST, both(false_tree, "faces")), ("point at a verifier", "verifiers form the point of a pin: " + LOST, both(point_in_proof)),
    ("point at a reader", "readers form the point of a pin: " + LOST, both(point_in_deal)),
    ("lists hashed, lists in the label", "psi and the label of the masks read the lists: at T = N " + LOST, KERNEL),
    ("second mask", "a second mask: " + SUM, both(plain_run)), ("own place of the mask", "its own place in the stream: " + SUM, both(plain_run)), ("one proof", "one proof for all lists: " + SUM, both(plain_run)),
    ("sid in the record", "sid in the record: with no cheater " + LOST, both(no_cheater)),
    ("T records", "T posts of a record: a false record is taken", both(outsider, 1)), ("distinct records", "of distinct places: the same", both(outsider, 2)),
    ("dealer link", "the link of the dealer: fewer than T honest places hold the key", graupel(second_dealer, "first")), ("dealer link, one record", "the link and one record for a place: " + KEY, graupel(second_dealer, "second")),
    ("new place", "a new place for each post: " + SUM, both(twice_enrolled)), ("told committee", "keys under the told hash: " + KEY, both(opened, "keys")), ("told posts", "posts under the told description: " + KEY, both(swapped_posts)), ("code named", "form and code in the test: " + KEY, both(opened, "code")),
    ("distinct signing keys, distinct KEM keys", "distinct keys of both kinds: " + KEY, both(named_twice)), ("honest by its maker", "an entry counts by its maker: " + KEY, both(copier, "alone")),
    ("enough posts", "T' posts: with no cheater " + LOST, both(sized, "few")), ("T within N, enough posts", "T' at most N', and T' posts: the same", both(sized, "above")), ("size capped", "the cap on N': " + KEY, graupel(sized, "wrap")), ("set serves", "a key set that serves T': no batch starts", moulin(sized, "set")[:1]),
    ("key at approval, key at a deal", "the hash of the key at old places: " + KEY, both(public, "named")), ("set at approval, set at a deal", "the key set at old places: " + KEY, moulin(public, "set")),
    ("source at approval", "the source at approval: candidates leave on a false record, and " + LOST, both(relisted, "leave")),
    ("stored hash at a view", "the stored hash of the committee: the same with no old cheater", both(made_up_leave)),
    ("code stored, own roots, code sizes", "the stored code, the own roots and the sizes of the code: " + SUM, both(short_code, "told")), ("pin of a pair", "the pin of a pair: beside one corrupt candidate no move ends", both(false_pin)),
    ("whole state hashed", "one hash over the whole state: after damage " + KEY, [p for who in ("before", "candidate", "holder") for p in both(hole, who)] + graupel(hole, "dealt")),
    ("whole state hashed, own roots", "the hash and the own roots: after damage to hk of a generated share " + SUM, both(hole, "first", False)),
    ("whole state hashed, own roots, code sizes", "the hash, the own roots and the sizes of the code: after damage to the code " + SUM, both(hole, "code")),
    ("consent to move", "consent to a move: " + KEY, both(no_consent)), ("live", "deals on the live description: " + KEY, both(no_consent, 1)),
    ("note kept", "the note outlasts a restart: on a fork " + KEY, both(rolled, "restart")), ("one write", "a late key leaves the note: on a fork " + KEY, both(rolled, "write")),
    ("record name", "a body hashes to its name: " + LOST, both(false_body)), ("told key", "told data meet the hash: " + KEY, both(public, "told")), ("table hashed", "the table meets its hash: " + KEY, graupel(public, "table")),
    ("index formed", "the own index: " + LOST, both(moved_index)), ("open sets formed", "open sets from headers: " + LOST, both(false_open)), ("open sets formed", "the same: " + SUM, graupel(kept_word, "open")), ("sizes formed", "sizes of the group key: " + KEY, graupel(kept_word, "sizes")),
    ("one claim", "one claim: on a fork " + SUM, both(two_claims)), ("coin seed erased", "the coin seed goes: after one read " + KEY, both(late_read, "coins")),
    ("batches end", "batches end at erasure: after one late read " + KEY, both(late_read, "batch")), ("pair keys erased", "pair keys go: the same", graupel(late_read, "keys")),
    ("tree secret erased", "the secret of a dealt tree goes: the same", graupel(late_read, "tree")), ("erasure with no share", "a place with no share erases: the same", both(held_back)),
    ("failed state erases", "a state that failed its hash erases: the same", both(stays, "damaged")), ("erasure with no claim", "a listed place with no claim erases: the same", both(stays, "unclaimed")),
    ("keys of peers stored", "keys of peers from the store: " + STOP, both(forged_greetings, "keys")), ("greeting signed", "the signature on a greeting: " + STOP, both(forged_greetings, "signed")),
    ("keys of peers stored, greeting signed", "both: " + KEY, graupel(forged_greetings, "both")), ("empty entries", "empty entries in a greeting: " + STOP, both(bad_key, "stall")),
    ("keys in a seed session", "keys in a seed session: " + SEED, moulin(chosen_seed, "keys")), ("S holds the party", "S holds the party: the same", moulin(chosen_seed, "outside")),
    ("own commitment", "C2: the same", moulin(chosen_seed, "own")), ("seed tags", "C4: the same", moulin(chosen_seed, "tags")), ("seed openings", "C5: the same", moulin(chosen_seed, "opening")),
    ("S rises", "S rises: 16 seeds of 16 are even", moulin(even)), ("consent to seed", "consent to a seed session: a seed is signed with none", moulin(unasked, 0)), ("consent to seed spent", "it is spent: two on one", moulin(unasked, 1)),
    ("none at first, signers stored", "no statement at a first committee, and keys of signers from the store: " + SEED, moulin(false_statement, "first")), ("a seed after a move", "a statement after a move: the same", moulin(false_statement, "none")),
    ("statement names", "the own description in a statement: on a fork the same", moulin(other_board)), ("own description, statement names", "the own description in session and statement: the same", moulin(false_statement, "elsewhere")),
    ("signers stored", "keys of signers from the store: the same", moulin(false_statement, "keys")), ("T signatures", "T' signatures: the same", moulin(false_statement, "few")), ("distinct signers", "of distinct places: the same", moulin(false_statement, "again")),
    ("seed in the task", "the seed in the task: two seeds under one sid", moulin(two_seeds)), ("keys in a batch", "keys in a batch: it is ready beside an honest member that never joined", moulin(missing)), ("keys in P1", "keys in P1: " + KEY, graupel(missing)),
    ("no key file", "no request for a key file: a generated share signs one with no consent", graupel(unapproved, "first")), ("consent names the share", "a consent names its share: a message is signed on the consent for another", both(unapproved, "share")),
    ("one proof", "one proof for all lists, with four or five honest dealers: " + KEY, WIDE), ("one claim", "one claim, on six or ten outputs: " + KEY, FORKS))
IDLE = (
    ("distinct at first", "distinct signing keys at a first committee", both(copied_signer)),
    ("code listed at a dealer, code listed by the dealer", "both tests of the listed code before a dealt record", graupel(short_code, "dealt", False)),
    ("code listed at a dealer, code sizes", "the test of the place and the sizes", graupel(short_code, "dealt", False)), ("code listed by the dealer, code sizes", "the test of the dealer and the sizes", graupel(short_code, "dealt", False)),
    ("code sizes", "the sizes of the code alone", both(short_code, "made", False)),
    ("lists hashed", "the lists under psi alone", KERNEL), ("lists in the label", "the lists in the label of the masks alone", KERNEL),
    ("none at first", "the refusal of a statement at a first committee alone", moulin(false_statement, "first") + moulin(false_statement, "own")),
    ("no key file", "the refusal of a key file, on a claimed share or for unaided Moulin", both(unapproved, "file") + moulin(unapproved, "first")),
    ("one record", "one record alone", graupel(second_dealer, "second")), ("T within N", "T' at most N' alone", both(sized, "above")),
    ("candidates enrol", "the flag at an enrolment alone", both(first_enrols)),
    ("distinct signing keys", "distinct signing keys alone", both(named_twice)), ("distinct KEM keys", "distinct ML-KEM keys alone", both(named_twice)),
    ("code stored, own roots", "the stored code and the own roots", both(short_code, "told")), ("code stored, code sizes", "the stored code and the sizes", both(short_code, "told")),
    ("own roots, code sizes", "the own roots and the sizes", both(short_code, "told") + both(hole, "first", False) + both(hole, "code")),
    ("whole state hashed, code sizes", "the hash over the state and the sizes, after damage to hk of a generated share or to the code", both(hole, "first", False) + both(hole, "code")),
    ("whole state hashed, own roots", "the hash over the state and the own roots, after damage to the code", both(hole, "code")),
    ("no old key", "no key of the old committee", both(copier, "old")), ("two or more", "T' at least 2", both(sized, "one")), ("above the own order", "an order number above the own", both(lower)),
    ("consent to move spent", "spending the consent to a move", both(respent)),
    ("key at approval", "the hash of the key at approval alone", both(public, "named")), ("key at a deal", "the same at a deal alone", both(public, "named")),
    ("set at approval", "the key set at approval alone", moulin(public, "set")), ("set at a deal", "the same at a deal alone", moulin(public, "set")),
    ("greeting names", "the names in a greeting", both(other_output)), ("no second key", "one key for a peer", both(greeted_again)), ("own entry", "the own entry toward a peer", both(bad_key, "own")),
    ("own description", "the own description in a seed session alone", moulin(false_statement, "elsewhere")), ("S in range", "the range of S", moulin(chosen_seed, "range")), ("kind signed, enough posts", "the kind under a signature, beside one good key", moulin(bad_key, "kind")))

if __name__ == "__main__":
    pick = lambda rows: [x for x in rows if not sys.argv[1:] or any(a in x[0] for a in sys.argv[1:])]
    controls(check, pick(TABLE), pick(IDLE), HONEST if not sys.argv[1:] else (), Stage)
