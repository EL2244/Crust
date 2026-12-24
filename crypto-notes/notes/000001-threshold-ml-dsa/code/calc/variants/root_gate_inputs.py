"""A toy of the hosts, operators and verifiers around a root key. They take messages and make the tests of Tables A to C in section 7 of proofs/nilas-root.md.

Run: python3 root_gate_inputs.py   (under a minute)
Honest runs end at a stock verifier and a stock validator of paths. Each play must fail under all rules and work with the rules of its row dropped.
Real: both strings, the ML-DSA-65 signatures on credentials, vouches and messages, children of a key, and the validation of paths.
Ideal: the root, the certified schemes, signed approvals, releases and links. A flag stands for the head and checksum of a second store, and the name of a run is a field of the description.
Where a rule is a duty of operators or of a dealer, the run with the rule dropped is their slip, and the run under all rules has no such slip.
"""
import sys

from _inputs_kit import controls
from _root_gate_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


lines = [x.split(" = ")[1] for x in (CODE / "nilas-root" / "vectors" / "nilas-root.txt").read_text().splitlines() if " = " in x and x[0] != "#"]
top, leaf, lid = Record(pk=Pair(bytes([1]) * 32).pk), Pair(bytes([2]) * 32).pk, bytes([7]) * 64
same = [anchor(top.pk).hex() == lines[0]]
for tm, cred, flurry, ranges, cert in (lines[1:6], lines[6:11]):
    s = {(k, f): string(top, k, f, lid, leaf, bytes.fromhex(tm))[1] for k in UNIT for f in ("plain", "x509")}
    same += [cred[:-2 * SIG] == s["nilas", "plain"].hex(), cert[8:].startswith(s["nilas", "x509"].hex())]
    same += [hashlib.shake_256(s[k, "x509"]).hexdigest(32) == x for k, x in (("flurry", flurry), ("range", ranges))]
check("strings equal to the vectors of the crate: %d of %d" % (sum(same), len(same)), all(same))
lives = [("a", 1, "direct"), ("abc", 2, "direct"), ("abcd", 3, "signed")]
got = [life(World(k), *x) for k, x in enumerate(lives)]
check("keys certified and messages verified under one signer, 2 of 3 and 3 of 4 on signed approvals: %s" % got, got == [16] * 3)
n = World()
K, A = born(n, cap=L), Group(n, "nilas", 2, 3)
enter(K, A)
first = sum(passes(h, A, 2 * L) for h in K.good)
M = deal(n, K.root, hosts(n, "xyz"), old=K, cap=L)
enter(M, A)
check("passes under a cap of %d at each host: %d in one committee, %d after a move" % (L, first, first + (more := sum(passes(h, A, 2 * L) for h in M.good))), (first, more) == (2 * L, 2 * L))

both = lambda play, *a, **k: [lambda n, f=f: play(n, f, *a, **k) for f in ("plain", "x509")]
two = lambda play, *a, **k: [lambda n: play(n, *a, **k)] * 2
sizes = lambda how: [lambda n, cap=cap: keyless(n, how, cap) for cap in (None, 40)]
cut_anew = [lambda n, cap=cap: cut_short(n, None, "early", cap, True) for cap in (None, 40)]
F, C, S = ": a forgery", ": the cap is passed", ": a stall"
TABLE = (
    ("word from operators", "the word comes from the operators" + F, both(moved, "task")), ("word by record", "the word is found by the record, at a late newcomer" + F, both(late_word, "label")),
    ("word by record, named kind", "the word is found by the record and names the kind of take" + F, both(moved, "label")), ("named kind", "the word names the kind of take" + F, both(moved, "kind")),
    ("other word refused", "a take under another word is refused" + F, both(impostor, "first") + both(impostor, "first", "signed")), ("other word refused, word fixed", "the same, and a take keeps the word" + F, both(impostor, "back")),
    ("record filed", "a record serves only if it is filed" + F, both(impostor, "idle", "signed") + both(impostor, "loaded")), ("record filed, word held", "the same, and a held word" + F, both(wordless, "idle")),
    ("record filed, word held, store written", "the same, and no step after a loss" + F, both(wordless, "lost")), ("enrol replaces nothing", "a record with no share replaces nothing" + S, two(strangers, "enrol")),
    ("named key", "the word names the key of a move" + F, both(moved, "key")), ("same word", "old hosts agree only to the same word" + F, both(moved, "new")),
    ("same word, other word refused, word fixed", "the same, and both rules on a filed word, at hosts that stay" + F, both(moved, "stay")),
    ("same word, other word refused, word fixed, named from the take", "these three, and the naming reads the word of the take" + F, both(earlier, "stay") + both(earlier, "stay", "signed")),
    ("same word, word by key", "the same word, and the word under the key" + F, both(moved, "stay")), ("same word, words outlast restores", "the same word, and words outlast a restore" + F, both(moved, "restored")),
    ("same word, named over all committees", "the same word, and the naming reads all committees" + F, both(earlier, "new") + both(earlier, "new", "signed")),
    ("one record, other word refused, word fixed", "one record, and both rules on a filed word" + F, both(second, "after word")), ("one record, approval names record", "one record, and approvals under the record" + F, both(second, "after entry")),
    ("approval names record", "approvals under the record, with a false record first" + F, both(second, "before entry")),
    ("approval names record, other word refused", "the same, and the refusal of another word" + F, both(second, "before")),
    ("word by record, named kind, other word refused, replaces nothing", "a take replaces no share, with three rules on the word" + F, both(copied)),
    ("word first", "the word is written first" + S, two(cut_take, True)), ("word first, record filed, word held", "the same, a filed record and a held word" + F, both(moved, "cut")),
    ("first use, named from the take", "the word from the first use, and the naming reads the word of the take" + F, both(earlier, "before") + both(earlier, "before", "signed")), ("word stays", "the word is never dropped" + F, both(earlier, "later")),
    ("named over all committees", "the naming reads all committees, at a second handing" + F, both(earlier, "handed")), ("named from the take", "the naming reads the word of the take, after a loss of both stores" + F, both(earlier, "reborn")),
    ("named with late words", "the naming reads the words for takes to come" + F, both(late_word) + both(late_word, "moved") + both(late_word, "handed")),
    ("no later other word", "no other word for such a take after the naming" + F, both(late_word, "after")),
    ("named with word", "a root is named with the word" + F, both(earlier, "never")), ("clean import", "an imported key kept the rules" + F, both(earlier, "import")),
    ("operators add", "entries from the operators" + F, both(named_as, "sender")), ("written", "a string for the kind" + F, two(any_list, "written")), ("seconds, later lists", "X.509 on seconds, and later lists fit the uses" + F, two(heights, "x509")),
    ("one entry, rho at verifier", "one entry for a list, and rho at a client: a block of another domain", two(domains, "entries")),
    ("root on no list", "the root on no list" + F, both(listed)), ("names apart", "names apart at all hosts" + F, both(named_as, "apart") + both(named_as, "handed")), ("one form, later lists", "one form at all hosts, and later lists fit the uses: a plain key", two(forms, "x509", "hosts")),
    ("one unit", "one unit at all hosts, against a mark that ends" + F, two(mixed)), ("one unit, later lists", "one unit at all hosts, and later lists fit the uses" + F, two(heights, "plain", "hosts")),
    ("later lists", "later lists fit the uses: a forgery, or a plain key", two(seconds, "later") + two(forms, "x509", "later")), ("gated suffix, second byte at approver, second byte", "the second free byte, at all three places: a form on paper", two(forms, "plain", "byte")),
    ("paired once, one digest", "one pairing at the source, and one digest at all hosts" + F, both(pairing, "hosts")), ("paired once, digest from entry", "one pairing at the source, and the digest from the entry" + F, both(pairing)),
    ("operators point", "the operators point an entry" + S, two(strangers, "point")), ("same key", "an entry stays under its key" + F, two(two_roots, "plain", "slip")),
    ("same key, key from entry", "the same in X.509, and the key from the entry" + F, two(two_roots, "x509", "slip")),
    ("operators retire", "the operators retire a list" + S, two(strangers, "retire")), ("retired at all hosts", "a list is retired at all hosts" + F, both(retired, "left") + both(retired, "joined")),
    ("mark names the list", "a mark names the list" + F, both(retired, "kind")), ("mark lasts skew more", "a mark lasts for skew more" + F, two(pruned)),
    ("marks at a take", "marks at a take" + F, both(retired, "new") + both(retired, "handed")), ("store written, marks at a take", "the same, and no step after a loss" + F, both(retired, "lost")),
    ("store written", "no step after a loss, against a retirement between word and take" + F, both(retired, "gap")), ("store written", "no step after a loss, against a lower cap between word and take" + C, two(capped, "gap")),
    ("mark keeps its unit", "a mark keeps its unit" + F, two(pruned)), ("largest skew", "a mark keeps the largest skew" + F, two(pruned, skew=5)), ("duties at pointing", "the duties hold at pointing" + F, both(pointed) + both(pointed, True) + two(heights, "plain", "pointed")),
    ("no larger skew", "a retired list gets no larger skew" + F, two(outlived, "entered") + two(outlived, "pointed")), ("no other unit", "a retired list gets no other unit" + F, two(recast)),
    ("skew of words on the way", "a mark counts the skew of a word that has yet to arrive" + F, two(outlived, "sent")), ("mark lasts the last tick", "a mark stands at the last date plus skew" + F, two(pruned, True)),
    *(("mark replaces no mark", "a mark of another root replaces no mark, %s" % text + F, [lambda n, x=x, by=by: twice(n, x, by) for x in ("unit", "skew")]) for by, text in (("retire", "at a retirement"), ("take", "at a take"), ("store", "in a new store"))),
    ("marks side by side", "a mark is written beside one of another root" + F, [lambda n, x=x: twice(n, x, "first") for x in ("unit", "skew")]), ("mark of this root", "a later entry is read against the mark of this root" + F, two(outlived, "other")),
    ("marks of other roots", "with none, against the marks of other roots at hosts of this root" + F, two(outlived, "foreign") + two(outlived, "apart") + two(outlived, "moved") + two(outlived, "foreign", True) + two(recast, True)),
    ("ended marks too", "a later entry is read against marks that have ended" + F, two(outlived, "entered", True) + two(outlived, "foreign", True) + two(recast) + two(recast, True)),
    ("live height", "a height that nobody holds back: a back-dated key", two(held_back)), ("retired before a take", "marks between word and take" + F, both(retired, "between") + both(retired, "joins")),
    ("marks as they stand", "a new second store has all marks" + F, both(retired, "down") + [lambda n, x=x: twice(n, x, "alone") for x in ("unit", "skew")]), ("cap at a take", "the cap at a take" + C, two(capped, "stay")),
    ("cap at a take, cap held", "the same at new hosts, and a held cap" + C, two(capped, "new")), ("later cap stays", "a later cap stays" + C, two(capped, "lowered")),
    ("keyless word is never later", "a word that names no key is never the later one" + C, sizes("first")), ("keyless word raises no cap", "it raises no cap" + C, sizes("left") + sizes("back") + sizes("set")),
    ("keyless word lowers a cap", "it lowers a larger cap" + C, sizes("late") + sizes("named")), ("keyless word admits nobody", "it admits no further requester" + S, two(keyless, "admits", L)),
    ("keyless word strikes requesters", "it strikes a requester that it does not admit" + S, two(struck)), ("keyless word keeps the place", "it leaves the place of the held word" + C, sizes("wiped")),
    ("place in a new store", "a new second store has the place of the word on a cap" + C, two(capped, "placed") + two(keyless, "kept", 2)), ("one record", "one record, against a false one at the holders" + S, two(keyless, "beside", 0)),
    ("name last", "the name is filed after marks and cap, against a cut take" + F, both(cut_short, "early") + both(cut_short, "stored")),
    ("name last", "the same" + C, [lambda n, cut=cut, cap=cap: cut_short(n, None, cut, cap) for cut in ("early", "stored") for cap in (None, 40)]),
    ("a cap for each key", "a new second store has a cap for each key" + C, sizes("bare") + two(capped, "unset")),
    ("size of the keyed word", "a cap in a new second store is no larger than that of the last word that named the key" + C, sizes("sized")), ("size of each take", "with no such word, than that of each filed record" + C, sizes("last")),
    ("place in a new store, size of the keyed word", "place and size of the last word that named the key, where this word is on a take" + C, sizes("anew")),
    ("names as they stood, size of the keyed word", "a new second store files no name of a cut take, and the size of that word" + C, cut_anew),
    ("take writes its place", "a take writes the place of its word" + C, two(capped, "swapped")), ("late word changes nothing", "a word on a cap with an earlier place changes nothing" + C, two(capped, "held")),
    ("word at its test", "the word is filed at its test" + F, both(raced)), ("count before the name", "the count is made before the name is filed" + S, two(cut_take, False)),
    ("handed on as root", "a dealer hands the key on as a root" + F, both(moved, "handed")), ("word of its take", "a new second store has the word of the take" + F, both(moved, "written")), ("no mark", "a list with no mark" + F, both(retired, "restore") + both(retired, "again")),
    ("marks outlast restores", "marks outlast a restore" + F, both(retired, "restore")), ("operators limit", "the operators set the cap" + C, two(capped, "sender")),
    ("caps outlast restores", "the cap outlasts a restore" + C, two(capped, "bare")), ("counts outlast restores", "the count outlasts a restore" + C, two(capped, "restore")),
    ("count made once", "a count is made once" + C, two(capped, "move")), ("count held", "no pass with no count, after a loss of the counts alone" + C, two(capped, "lost")), ("cap held", "no pass with no cap, after a loss of the cap alone" + C, two(capped, "gone")), ("word held", "a held word, after a loss of the word alone" + F, both(wordless, "gone")), ("counted with no cap", "passes count with no cap" + C, two(capped, "late")),
    ("admitted", "admitted requesters, against an outsider" + S, two(spent, "replay")), ("held list", "a held list" + F, both(named_as, "held")), ("record from entry", "the record from the entry" + F, two(two_roots, "plain")),
    ("record from entry, key from entry", "the same in X.509, and the key from the entry" + F, two(two_roots, "x509")),
    ("format from entry", "the format from the entry" + F, two(any_list, "format")), ("kind from entry", "the kind from the entry" + F, two(other_kind)),
    ("rho from entry", "rho from the entry: a block of another domain", two(domains, "request")), ("own clock", "the own clock" + F, both(retired, "clock")),
    ("dates of a card", "dates of a card" + F, both(retired, "long", "range")), ("suffix of a card", "the suffix of a card" + F, both(named_as, "suffix", "range")),
    ("own context", "the own context" + F, two(any_list, "own context")), ("own string", "the own string" + F, both(shown)), ("cap", "the cap" + C, two(capped, "none")),
    ("count for all processes", "one count for all processes" + C, two(capped, "processes")), ("count for all entries", "one count for all entries" + C, two(capped, "entries")),
    ("raised first", "raised before the approval" + C, two(capped, "cut")), ("one act", "test and raise in one act" + C, two(capped, "race")), ("raised after tests", "raised after the tests" + S, two(spent, "junk")),
    ("short context", "a context of at most 255 bytes" + F, two(bypass, "x509", "long")), ("contexts of the scheme", "contexts of the root's scheme: the key", both(handed)),
    ("empty context", "the empty context" + F, two(bypass, "x509", "")), ("prefix", "the prefix" + F, two(bypass, "plain", "")), ("gate on signed", "the gate on signed approvals" + F, both(bypass, "", "signed")),
    ("own mu", "no outside mu" + F, both(bypass, "mu")),
    ("form of share, no path", "a share with no children and no path, with a child on a list" + F, both(derived, "listed")), ("approved", "an approval" + F, both(bypass, "none")),
    ("form of share, no path, word of the record, word held, path in approval", "no children and no path, with two rules on the word and the path in approvals" + F, both(derived, "filed")),
    ("own formatted", "no formatted message" + F, both(bypass, "m") + both(bypass, "m", "signed")), ("signers of the record", "signers of the own record, against three committees" + F, both(pooled, "pool")),
    ("T signers", "T signers" + F, both(pooled, "few")), ("distinct signers", "distinct signers" + F, both(pooled, "twice")), ("file formed, first byte", "a key file is formed and begins with 255, on a hashed report" + F, two(key_file, "handed", True)),
    ("file formed", "a key file is formed: a false key file", two(false_file)),
    ("first byte", "a key file begins with 255, on a report in the clear" + F, two(key_file, "named")), ("name not empty", "a name is not empty" + F, both(named_as, "empty")),
    ("root from settings", "the root key from the settings" + F, two(own_root, "plain", "rpk")), ("context from kind", "the context from the kind" + F, two(any_list, "context")),
    ("gated at verifier", "the gated byte at a verifier: a plain key", two(forms, "plain")), ("gated lists", "gated lists in X.509: a plain key", two(forms, "x509")),
    ("unit of the use", "the unit of dates at a verifier" + F, two(heights, "plain", "use") + two(seconds)), ("retired lists too", "unit and form of retired lists: a forgery, or a plain key", two(seconds, "retired") + two(forms, "x509", "retired")),
    ("unit names the chain", "the unit names the chain" + F, two(chains)), ("format of the use", "the format of a use" + F, two(any_list, "use")), ("filed by settings", "checked keys are filed by settings" + F, both(groups, "reset")),
    ("group kept", "the group of the kept credential" + F, both(groups, "kept")), ("anchor formed, signed by the root", "the anchor is formed, and the signature under the root key" + F, two(own_root, "x509", "top")),
    ("one anchor, signed by the root", "one anchor, and the signature under the root key" + F, two(own_root, "x509", "store")), ("not the root", "a certified key is not the root key: a free signature of the root", two(itself, "plain")),
    ("not the root, below the anchor, no CA, key usage, purpose, signed by the root", "the same, with five tests on the certificate: a free signature of the root", two(itself)),
    ("not the root, no string for the root", "the test on the root key in X.509, and no string for this key at the approver: a free signature of the root", two(itself, "x509")),
    ("field of the group", "the field of the group: a message of another group", both(groups, "mentioned")), ("own group written", "the signers write their group: a message of another group", both(groups, "mentioned")),
    ("unit", "the unit" + F, two(any_list, "unit")), ("lid", "lid" + F, both(groups, "lid")), ("name", "the name" + F, both(groups, "name")),
    ("rho at verifier", "rho at a client, with two hosts on two domains: a block of another domain", two(domains, "hosts")), ("filed by use", "checked keys are filed by use" + F, both(groups, "filed")),
    ("clock of the verifier", "the clock of the verifier" + F, two(ended, "nilas")), ("height from the message", "the height from the message: a block outside the terms", two(ended, "range")),
    ("group in message", "the group in the message: a message of another group", both(groups, "ascribed")), ("own handshake", "the own handshake: a handshake in the name", two(handshake)))
dealt, moves = both(second, "after word") + both(second, "after entry") + both(copied), both(moved, "stay") + both(moved, "restored") + both(earlier, "stay") + both(earlier, "new")
early = both(earlier, "before") + both(earlier, "before", "signed")
IDLE = (("word fixed", "the word that stays alone", dealt + moves + both(impostor, "back")),
        ("replaces nothing", "no replaced record alone", dealt), ("word by key", "the word under the key alone", dealt + moves),
        ("words outlast restores", "lasting words alone", moves),
        ("names as they stood", "the rule on the name of a cut take in a new second store alone", cut_anew), ("keyless cap in a new store", "the rule that a cap in a new second store with no word on the key is never the later one", sizes("before")),
        ("first use", "the first use alone", early), ("file formed", "the formed key file alone, toward a credential", two(key_file, "handed") + two(key_file, "marked")), ("seconds", "seconds alone", two(heights, "x509")),
        ("one form", "one form alone", two(forms, "x509", "hosts")), ("gated suffix, second byte", "the second byte in the suffix and at the verifier", two(forms, "plain", "byte")),
        ("gated suffix, second byte at approver", "the second byte in the suffix and at the approver", two(forms, "plain", "byte")), ("second byte at approver, second byte", "the second byte at approver and verifier", two(forms, "plain", "byte")),
        ("form of share", "the form of the share alone", both(derived, "listed")), ("no path", "no path alone", both(derived, "listed")), ("no statement", "no pre-signature", both(bypass, "", "ahead")),
        *((x, x + " alone", two(itself)) for x in ("below the anchor", "no CA", "key usage", "purpose")),
        ("not the root", "the test on the root key alone, in X.509", two(itself) + two(itself, "x509")), ("no string for the root", "the refusal of the root key at the approver alone", two(itself, "x509")),
        ("signed by the root", "the signature under the root key alone", two(itself) + two(own_root, "x509", "top") + two(own_root, "x509", "store")),
        ("anchor formed", "the formed anchor alone", two(own_root, "x509", "top")), ("one anchor", "one anchor alone", two(own_root, "x509", "store")),
        ("word of the record", "the word of the record alone", both(derived, "filed")), ("path in approval", "the path in approvals alone", both(derived, "filed")), ("one entry", "one entry alone", two(domains, "entries")),
        ("key from entry", "the key from the entry alone", both(two_roots) + both(two_roots, "slip")), 
        *((x, text, both(pairing) + both(pairing, "hosts")) for x, text in (("paired once", "one pairing alone"), ("one digest", "one digest alone"), ("digest from entry", "the digest from the entry alone"))), ("pure, pure at validator", "pre-hashed messages, at both ends", two(bypass, "x509", "hash")),
        ("form at taker", "the form of a message on signed approvals", two(bypass, "x509", "hash", "signed")), ("first byte", "the first byte, on a hashed report", two(key_file, "named", True) + two(key_file, "handed", True)))
controls(check, TABLE, IDLE, [lambda n, x=x: life(n, *x) for x in lives], make=World)
three = "pure", "pure at validator", "empty context"
check("control: a pre-hashed message passes once the test of the empty context is dropped too", bypass(World(0, three), "x509", "hash"))
check("control: on signed approvals the form of the message still stops it, and it passes with this test dropped too", not bypass(World(0, three), "x509", "hash", "signed") and bypass(World(0, three + ("form at taker",)), "x509", "hash", "signed"))
check("control: the cap at the take of the move stops the play on a new second store with no word on the key, whatever place its cap has", all(p(World(0, ("cap at a take", *x))) for p in sizes("before") for x in ((), ("keyless cap in a new store",))))
n = World()
K, a = parent(n, False)
check("control: a key that is no root signs under a child", verifies(under(K.desc, a), b"", b"text", child(K, a, b"", b"text")))
n = World()
K, A = born(n, cap=L), Group(n, "nilas", 2, 3)
enter(K, A)
check("limit: an admitted requester uses the caps up by repeats", all(passes(h, A, L) == L for h in K.good) and not certify(K, A, A.make(TM)[1]))
check("limit: operators who name the key of a false record, in a word on a cap or on a move, set the cap of the root", keyless(World(), "taken") and false_move(World()))
check("limit: the take of a late newcomer of a key generation lowers a cap that was raised before it", raised(World()) == L)
check("limit: a false record that comes first with the word no root bars the true one", barred(World()))
check("limit: a false record lowers a cap of %d to 1 or strikes the requester, until the operators set them again" % L, (lowered(World(), cap=1), lowered(World(), cap=L, admits=["other"])) == ((1, L - 1), (0, L)))
check("limit: passes under a false record use up the cap of the key", counted(World()) == [0, L])
check("limit: a false list at one honest host, or T leaked keys of a true list, certify a key of the adversary", all(misled(World(), f, x) for f in ("plain", "x509") for x in (False, True)))
check("limit: a message passes under a second list that vouches for the key, and under a second root that certifies it", all(shared(World(), f, x) for f in ("plain", "x509") for x in ("list", "root")))
check("limit: a use with no rho takes a block of a second domain that is entered after its set-up", later_domain(World()))
print("rows with plays: %d, idle rows: %d; tests of the base with no play:" % (len(TABLE), len(IDLE)), ", ".join(sorted(BASE)))
sys.exit(1 if bad else 0)
