"""Public verdicts of Graupel with disputes on messages between parties.

Run:  python3 public_verdicts_inputs.py   (about two minutes)

Registration, batches, sessions and disputes run at small sizes, in integers. Evaluation, products by lock secrets, the proof of D4 to D6, hashes and signatures are ideal.
Where a rule says how a value is formed, its drop puts one other way in its place: the signing key comes from the seed sb, which D2 sends; a further use of the key signs any string under the context for statements; reports are signed under the keys of the record that they name.
Each play must fail under all rules, and at least one play of a row must work with the rules of the row dropped. Rows whose drop shows nothing are listed apart. The counts are no evidence of security.
"""
import sys

from _verdicts_shown import *

alt = lambda how, kind, n: on(altered, how, kind, n)
FRAMES = "evidence against an honest party"
TABLE = (
    ("option from the description, entries hold keys", "A, B the option from the description, and entries with keys: the coordinator names an honest party", on(beside, "off")),
    ("own bytes for the key", "A bytes of its own for the key: " + FRAMES, on(signs_as, "seed")),
    ("a key for each run, names are equal, forms dn", "A, C a key for each run, equal names, and dn formed: the same", on(stale)),
    ("a key for each party, signs number", "A a key for each party, and the number signed: the same", on(one_host)),
    ("own key stands", "A the own key stands in the list: the same", on(false_record, "all")),
    ("tags read keys, tags at K4", "A tags of K2 on the keys, and tags of K4: the same", on(false_record, "split")),
    ("tags read keys, reports what it stored", "A tags of K2 on the keys, and reports after the store: the same", on(false_record, "early")),
    ("record reads keys", "A the digest of the record reads the keys: the same", on(false_record, "swap")),
    ("one record for each key", "A one record for each key: the same", on(second_share, "same")),
    ("approves its own record", "A the own record alone under the context for records: the same", on(false_record, "reserved")),
    ("each sharing keeps the row", "A the same at a later sharing with the option off: the same", on(later, "off")),
    ("one context for records", "A one context for records at all sharings: the same", on(later, "context")),
    ("the context names the layout", "A the context for statements names the layout, beside a verifier on another one: the same", on(other_layout)),
    ("signs nothing else", "A the key signs nothing else: the same", on(signs_as, "link")),
    ("forms its statement", "A the party forms its statement: the same", on(signs_as, "handed")),
    ("answers less signatures", "A answers less their signatures: the same", alt("same", 0, 3)),
    ("the decline comes first", "A the decline comes first, on short masks: the same", on(narrow)),
    ("the key goes with the share", "A the key goes with the share: the same, from a late read", on(signs_as, "late")),
    ("erasure ends the run", "A an erasure ends the open run: the same, from a late read", on(open_run)),
    ("one write", "A one write at K4: the coordinator names an honest party", on(beside, "torn")),
    ("session of the attempt", "A fields from the session of the attempt: the same", on(beside, "sessions")),
    ("one process", "A one process for a batch: the coordinator marks an honest pair", on(beside, "process")),
    ("no second run", "A no second run of a dispute: the opening key shows", on(again)),
    ("opens no pair key", "A no pair key opens: the key of an honest pair shows, after a fault", on(opened_key, "fault")),
    ("takes no opened key, an opened key meets the tags", "B no opened key is taken, and its test on the tags of K2: the coordinator names an honest party", on(opened_key, "lie")),
    ("layout from the description", "B the layout from the description: the same", on(beside, "plain")),
    ("context from the description", "B the context from the description: the same", on(beside, "plain")),
    ("C0 at the coordinator", "B C0 at the coordinator, on a fault: the same", on(damaged, "lead")),
    ("no message replaces its record", "B no message replaces the record: the coordinator strikes honest parties", on(older)),
    ("its own copy", "B the own copy of the statement: a false response passes its dispute", on(liar, "disown")),
    ("tests the signature", "B the signature is tested: a mark has no evidence", on(liar, "unsigned")),
    ("private until the verdict", "B nothing shows before a verdict: a good attempt is sorted as rejected", on(liar, "reads")),
    ("pair keys from an honest source", "B pair keys from an honest source: evidence against an honest pair", on(unequal)),
    ("committee of the key", "B the committee of the key: evidence against a new host", on(moved)),
    ("C0, C0 at each use", "B C0 on the table, when it comes and at each use: " + FRAMES, on(false_table)),
    ("C0 at each use", "B C0 at each use, on a fault: the same", on(damaged, "table")),
    ("forms rec at a load", "B rec is formed at a load, on a fault: the same", on(damaged, "record")),
    ("T reports", "B T reports: the same", on(false_record, "few")),
    ("distinct reports", "B distinct reports: the same", on(false_record, "twice")),
    ("path of reports", "B the path of reports: the same", on(false_record, "keys")),
    ("reports before an erasure", "B reports before an erasure: the same, from a host that retired and fell", on(false_record, "moved") + on(false_record, "given up")),
    ("protected key", "B a signature on a protected key alone: the same", on(later, "unfit")),
    ("forms rec", "B rec is formed: the same, by a false key or a false t0", on(false_record, "digest") + on(false_record, "t0")),
    ("own kid in rec", "B the own kid in rec: the same, by the record of a later sharing", on(later, "own")),
    ("own kid in rec, reports name kid", "B the own kid in rec and in reports: the same, by the record of another key", on(second_share, "other")),
    ("signature of the group", "B the signature of the group: the same", on(false_record, "unsigned")),
    ("context of its own", "B a context of its own: the same", on(false_record, "context")),
    ("own group key", "C the own group key: the same", alt("group", 0, 6)),
    ("dg from the record", "C dg from the record: the same", alt("t0", 0, 2)),
    ("signature", "C the signature: the same", on(signs_as, "junk")),
    ("key at its place", "C the key at its place: the same", on(signs_as, "listed")),
    ("a failed match discards", "C a failed match discards: the same", on(signs_as, "junk") + alt("message", 0, 2)),
    ("one parse", "C one parse: the same", alt("cut", 0, 3)),
    ("signs step, counts of the step", "C the step signed, and its counts: the same", alt("step", 0, 2)),
    ("signs task", "C the task signed: the same", alt("task", 0, 6)),
    ("signs joint root", "C the joint root: the same", alt("jr", 0, 2)),
    ("signs opener", "C the opener: the same", alt("opener", 0, 3)),
    ("signs pick", "C the pick: the same", alt("pick", 1, 6)),
    ("signs candidates", "C the candidates: the same", alt("cands", 0, 3)),
    ("signs flag", "C the flag: the same", alt("flag", 0, 2)),
    ("signs coins", "C the coins: the same", alt("coins", 1, 3) + alt("late_coin", 0, 6)),
    ("signs hashes", "C the hashes of messages: the same", alt("hashes", 0, 3) + alt("hashes", 1, 3)),
    ("signs answers", "C the answers: the same", alt("answers", 0, 2)),
    ("signs fields of the view, forms dn", "C fields of the view signed, and dn formed: the same", alt("fb", 0, 6)),
    ("signs digests, chain to bid", "C digests signed, and the chain to bid: the same", alt("digests", 0, 6)),
    ("signs value, LockHash is equal", "C the value signed, and LockHash: the same", alt("v", 1, 6)),
    ("message hashes", "C messages meet their hashes: the same", alt("message", 0, 3) + alt("message", 1, 3)),
    ("messages by role", "C messages by role: the same", alt("roles", 0, 2)),
    ("ciphertext hashes", "C ciphertexts meet their digests: the same", alt("ciphertext", 0, 6) + alt("ciphertext", 1, 6)),
    ("ciphertexts by place", "C ciphertexts by place: the same", alt("place", 0, 6)),
    ("forms ct z, hash of ct z", "C the ciphertext of z formed, and its hash: the same", alt("ctz", 0, 6)),
    ("forms the switched ciphertexts", "C switched ciphertexts formed: the same", alt("sw", 1, 6)),
    ("LockHash is equal", "C LockHash is equal: the same", alt("ctv", 1, 6)),
    ("tests of the step", "C only the tests of the step: the same", alt("same", 0, 2) + alt("same", 1, 3)),
    ("no correlation test", "C no correlation test: the same", on(leaning)),
    ("one statement at a time", "C one statement at a time: the same, from a copy", on(joined)),
    ("both match", "C both statements match: evidence against an honest pair", on(paired, "unsigned")),
    ("one dn", "C one dn: the same", on(paired, "dn")),
    ("one coin, path of a coin", "C one coin, and the path of a coin: the same", on(paired, "coin")),
    ("sums by slot", "C sums by slot: the same", on(paired, "plain", shapes=(B,))),
)
IDLE = tuple((one, "'%s' alone, on the plays of '%s'" % (one, rules), plays) for rules, _, plays in TABLE if ", " in rules for one in rules.split(", ")) + (
    ("names are equal", "equal names", alt("names", 0, 2)),
    ("signs names", "names signed", alt("names", 0, 6)),
    ("signs views, forms dn", "views and the request of R1 signed, also with dn not formed", alt("views", 0, 6) + alt("views", 1, 6)),
    ("signs number", "the number signed, beside keys of their own", alt("number", 0, 2)),
    ("signs value", "the value signed, on the response kind", alt("v", 0, 6)),
    ("forms ct b", "the ciphertext of the bit formed", alt("ctb", 1, 6)),
    ("two parties", "two parties in a pair", on(paired, "self")),
    ("pair sums held", "the steps of a pair", on(paired, "early")),
    ("pair sums held, one coin", "the steps of a pair, also with no test on its coin", on(paired, "early")),
)
RUNS = (
    ("all honest", on(plain_run) * 3),
    ("a careless cheater is convicted", [f for lie in (dict(z=2**20), dict(lock=lambda j, x: [x[0] + 1024] + x[1:]), dict(pad=1)) for f in on(careless, lie)]),
    ("verdicts with no evidence", [f for how in ("silent", "unsigned", "gate") for f in on(no_evidence, how)]),
    ("the two worlds with signed statements show the same bytes", on(worlds, 1) + on(worlds, 2)),
    ("copies resumed on other requests", on(resumed)),
    ("a copied public key", on(copied_key)),
    ("a record under the group's signature, and at a second coordinator", on(by_group)),
    ("malformed showings are discarded", on(malformed, 0) + on(malformed, 1)),
    ("two changes in turn", on(walk, 0) + on(walk, 1)),
)

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print("ok  " if ok else "FAIL", text)
        bad.extend([] if ok else [text])

    for text, runs in RUNS:
        check("%s: %d runs" % (text, len(runs)), all(f(World(100 + n)) for n, f in enumerate(runs)))
    print("showings after two changes:", sum(WALKED))
    controls(check, TABLE, IDLE, on(plain_run), World)
    print("rows %d, plays %d, rows with no play found %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE)))
    sys.exit(bool(bad))
