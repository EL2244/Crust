"""Hosts, owners and readers of reports around Nunatak's key generation and import (proofs/nunatak.md, section 6), with the plays of Table H on the tests of Tables E to G.

Run:  python3 nunatak_hosts_inputs.py   (about three minutes)

The parties are in _nunatak_hosts_host.py and _nunatak_hosts_owner.py, and the plays in _nunatak_hosts_plays.py and _nunatak_hosts_moves.py. Most plays run once for each number c, which is the cheater's where a play has one. Five rows of TABLE run at one number only, of which the play on one pk works at number 2 alone, and the row on seeds runs at the two numbers at which it works.
KEM, signatures, hashes and signing are ideal, and a generation has no digits and no proofs. The key shows if the view fixes it. It is lost if the honest hosts and the owner together cannot form it again.
An import never ends if four tries of the honest course fail.
"""
import sys
from collections import Counter
from itertools import combinations, permutations, product

from _nunatak_hosts_moves import *
from _nunatak_hosts_plays import *


def honest(c, how):
    def run(n):
        A, O = born(n, c if how != "none" else None)
        B, old, said, splits = A, O.backup(), [], 1
        if how == "retry":
            A.receipts(O, A.ready(O)[0], tell=False), O.crash(), [h.restart() for h in A.h]
        if how == "stopped":
            A.start(O), A.expect(O), A.hand(O), A.run(O, last=[c])
        if how == "waiting":
            A.start(O), A.expect(O), A.hand(O), [h.restart() for h in A.h]
        if how in ("move", "back"):
            A.ready(O), O.void()
            B, splits = moved(A, O, [c]), 2
            said = B.orders(O, B.h, hold=True)
            B.deliver(O, said)
        if how == "back":      # the holder that left with no report returns
            B.ready(O), O.void(), A.give(O)
            B, splits = A, 3
        if how == "ruin":      # one machine is destroyed, and the cheater withholds its report
            A.ready(O), O.void(), O.destroyed(ik=A.h[A.good[0]].ik)
            B, splits = moved(A, O, [c, A.good[0]]), 2
        if how == "relink":
            A.ready(O), O.void(), relink(A.h[A.good[0]])
            B, splits = Ring(n, A.h), 2
        if how in ("swapped", "swapped, load"):      # two links are swapped, and one of their holders leaves
            t, v = list(A.table), (c + 1) % 3
            t[c], t[v] = (t[c][0], t[v][1]), (t[v][0], t[c][1])
            A.give(O, tuple(t)), A.start(O), A.expect(O), A.hand(O), O.void()
            B, splits = moved(A, O, [v], more=A.table), 2
            how == "swapped" or O.load(old)
        if how == "load":
            A.ready(O), O.load(old)
            splits = 2
        if how == "hole":
            A.ready(O)
            O.live()["at"], splits = [0, 0, 0], 2
        ok = [B.course(O, reach=B.h if how in ("move", "ruin") else None), len(O.log) == splits]
        B.deliver(O, said, tell=False), [h.restart() for h in B.h], O.read()
        sid = max(B.h[0].shares.values(), key=lambda x: x["num"])["sid"]
        return all(ok) and same(B.taken(B.outsider(("import", O.vk), tr=O.tr), sid), O.pk) and B.clear(sid, give=True) and B.sign(sid, "m", others(c)) and B.alive(O.pk) and not shows(O)
    return run


def retired(c):
    def run(n):      # the cheater never reports to the owner
        A, O = born(n, c)
        num, sid = A.ready(O)
        return O.retire(num=num, known=A.known(O, num)) and (O.read() or A.alive(O.pk)) and A.sign(sid, "m", others(c)) and not shows(O)
    return run


def made(c, macs):
    def run(n):
        A, n.macs = ring(n, c), {} if macs else None
        sid = A.run(A.jobs("a"))
        return A.clear(sid) and A.taken(A.outsider(("generated",), "a"), sid) and A.clear(sid, give=True) and A.sign(sid, "m", others(c)) and not A.sign(sid, "m", others(c), consent=False)
    return run


def more(n, extra): setattr(n, extra, True); return n
def each(play, *a, at=(0, 1, 2)): return [lambda n, c=c: play(n, c, *a) for c in at]


TABLE = (("owner of a handing", "E: the owner of a handing comes from the link: the import never ends", each(barred, "claim", at=(0,))), ("bytes are authentic", "the link authenticates the bytes: the key", each(shifted, "sign")),
         ("bytes are authentic, receipt", "the same with no test of the receipt: the owner erases, on a cleared share with moved pieces", each(shifted, "end")), ("job names the key", "a job names owner and key: the import never ends", each(barred, "first", at=(0,))),
         ("numbers for each owner", "numbers for each owner: the same", each(barred, "order", at=(0,))), ("number of a handing, open handings go", "the number of a handing, with open handings kept: the key, at a later read", each(stays, "late")),
         ("addressee of a handing, a new key drops reports", "the addressee of a handing, with reports on an old key kept: the same", each(relinked, "swapped")), ("addressee of a handing, links differ", "the same where the honest holder leaves, with one key for two links: the same", each(relinked, "leaves")), ("addressee of a handing", "the addressee of a handing, where the wrong key stays in the next word: the same", each(wrong, "handing")),
         ("job of the handing", "a run takes the job of its handing: the same", each(stays, "job")),
         ("digest of waiting bytes", "the digest of waiting bytes: the key", each(torn, "host")), ("one run, one sid for the owner", "one run, with no test of sid at the owner: the owner erases, and no cleared share is common", each(apart, "twice")),
         ("earlier runs stop, one sid for the owner", "earlier runs stop, likewise: the same", each(apart, "early")), ("one record, replaces nothing", "one record, with shares replaced: a generated key is lost", each(generated, "replaced")),
         ("one record, consent names the share", "one record, with consents by key: a forgery", each(generated, "crossed")), ("stored before a report, the mark is stored", "a share is stored first, with the mark kept in memory: the key is lost", each(unsure, "memory")),
         ("stored before a report", "a share is stored first, alone: an honest caller has cleared a generated key that is lost", each(generated, "memory")),
         ("the mark is stored", "the mark is stored: the owner erases, and no cleared share is common", each(unsure, "restart")), ("replaces nothing", "a share replaces nothing: the same, after a retirement", each(retried)),
         ("owner of an order", "the owner of an order comes from the link: the same", each(foreign, "claim")), ("job names the owner", "the job names the owner: the same, and a generated key is lost", each(foreign, "stranger") + each(generated, "order")),
         ("number of an order", "the number of an order, where an old order comes again at each handing: the import never ends", each(repeated)), ("last numbers stay", "last numbers stay, where hosts also restart before each handing: the same", each(repeated, CAP)),
         ("addressee, ends of an order", "the addressee, with the ends that the link names: the import never ends", each(nuisance)), ("addressee, ends of an order, void number", "the same with no void number: the owner erases, and no cleared share is common", each(foreign, "passed")),
         ("number of an order, void number", "the number of an order, likewise: the same", each(foreign, "replay")), ("last numbers stay, void number", "last numbers stay, likewise: the same", each(foreign, "restart")),
         ("addressee", "the addressee of an order, where a word swaps the keys of two honest holders: the key, at a later read", each(wrong, "order")),
         ("process goes", "the process goes: the key, at a later read", each(stays, "process")), ("runs go", "runs go: the same", each(stays, "run")), ("waiting bytes go", "waiting bytes go: the same", each(stays, "bytes")),
         ("torn bytes go", "bytes that fail their digest go: the same", each(stays, "misfiled")), ("store is tested", "the store is tested: the same", each(stays, "hole")), ("open handings go", "keys of open handings go: the same", each(stays, "flight")), ("erased before the report", "the erasure comes first: the same", each(stays, "crash")),
         ("owner in an erasure, ends of an erasure", "the owner in the report, with the ends that its link names: the same", each(stays, "owner")), ("key in an erasure, own link key", "tr in the report, with one key of links for two keys: the same", each(stays, "key")),
         ("report with nothing held", "a report with nothing held: the import never ends", each(newcomer)), ("no own erasure", "no erasure at a restart: the owner erases, and no cleared share is common", each(unsure, "restart")),
         ("fresh string", "F: a fresh string: a key is taken from a list that has erased", each(stale, "old")), ("a question ends", "a question ends: the same", each(stale, "held")), ("held now", "a share that is held now: the same", each(stale, "now")),
         ("label follows the mark", "the label follows the mark: a key is taken, and no cleared share is common", each(generated, "label")), ("second label", "the second label only: the same", each(generated, "label")),
         ("gives out as an outsider", "a caller gives out as an outsider: the same", each(generated, "gives")), ("three reports", "three reports: a key is taken that one holder lacks", each(generated, "two")),
         ("number", "the number in a report, under MACs: the same", each(generated, "returned")), ("list", "the list: a signature on a consent for another list", each(listed, "relayed")),
         ("list, one sid", "the same with no test of sid: the key of the adversary is taken", each(listed, "own key")), ("job", "the job: the same", each(listed, "import")), ("one pk", "one pk: the same", each(generated, "other key", at=(2,))),
         ("tr at the outsider", "tr of an import, after the old holders have fallen: the same", each(stale, "fallen")), ("tenant", "the tenant: a signature on a consent of another tenant", each(listed, "tenant")), ("one sid", "one sid: a key is taken, and no cleared share is common", each(apart, "retry")),
         ("cleared for the owner", "only a cleared share is reported to the owner: the owner erases, and the shares are not cleared", each(unsure, "uncleared")), ("list for the owner", "the list in this report: the key stays on another list", each(unsure, "list")),
         ("cleared before use", "the mark before a party starts: one key signs on a consent of each of two tenants", each(listed, "unmarked")), ("struck on disk", "a consent is struck on disk: two signatures", each(generated, "twice")),
         ("own link key", "G: the key of the links serves one key: the key is lost", each(foreign, "same")), ("counter stays", "the counter stays: the same", each(crossed, "copy")), ("ends at the counter", "the record ends at the counter: the same", each(crossed, "copy") + each(crossed, "snapshot")), ("retire after the last void", "a retirement rests on shares after the last void: the same", each(crossed, "retire")),
         ("one sid at a retirement", "it rests on shares under one sid: the owner erases, and no cleared share is common", each(retiring, "apart")), ("all three at a retirement", "it rests on shares at all three holders: the owner erases, and one honest holder has not cleared", each(retiring, "two")),
         ("list at a retirement", "it rests on shares on the list given last: the key stays on another list", each(retiring, "list") + each(retiring, "copy")),
         ("no word on an old record", "no word on an old record: the key is lost, or shows at a later read", each(crossed, "word") + each(leavers, "voided") + each(leavers, "hole, word")), ("no erasure on an old record", "no erasure on an old record: the key is lost", each(crossed, "stored")),
         ("links differ", "the keys of links differ: the key, at a later read", each(relinked, "between")), ("links differ, sealed bytes", "the same with no test of the sealed bytes: the key", each(slip, "same") + each(slip, "same mend")),
         ("sealed bytes", "the test of the sealed bytes, at a slip of the owner's machine: the same, and the owner ends on three reports", each(slip, "sealed")), ("the list goes at a void", "the list goes at a void: the key", each(robbed)),
         ("holders on the list", "a report from each holder on the list: the key, at a later read", each(stays, "unsent")), ("two of each split", "two of each split: the same", each(leavers, "two")),
         ("split stored first", "the split is stored first: the same", each(slip, "forgot")), ("digest at the owner", "the digest at the owner: the key, or its loss", each(torn, "owner") + each(leavers, "hole") + each(crossed, "zero")),
         ("a failure makes the record old", "a failure makes the record old, where the owner voids and seals the torn record in its place: the key, at a later read", each(leavers, "hole")), ("link ends at the holder", "the link ends at the holder: the key", each(slip, "network", at=(0,))),
         ("the live split only, bytes go at a void", "no bytes after a void: the key, at a later read", each(stays, "after")), ("a change takes a void", "a change takes a void: the key", each(slip, "links") + each(slip, "holder")),
         ("latest handing, receipt, no report after a void", "number and receipt of the latest handing, with the first test on the void: the key is lost", each(crossed, "new")), ("no report after a void, not void at the end", "both tests on the void: the same", each(crossed, "held")),
         ("not void at the end", "the test at the end: the same", each(crossed, "late")), ("one act", "one act: the same", each(crossed, "between")), ("three receipts", "three reports to the owner: the same", each(unsure, "two")),
         ("bytes go", "bytes go: the key, from the owner's store", each(theft, "plain")), ("copies go", "copies go: the same", each(theft, "copy") + each(theft, "record")),
         ("seeds go, the split reads the key", "the seed of the split goes, with streams that do not read the key: the same, beside holder 0 or 1", each(theft, "plain", at=(0, 1))),
         ("link key goes", "the key of the links goes: the key is lost", each(foreign, "thief")), ("copy passes at a void, copy passes at an order", "both tests of the copy: the same", each(holed, "void")),
         ("copy passes at a void, copy passes at an order, copies go", "both tests of the copy, with copies kept: the same", each(holed, "gone")),
         ("copy passes at a void", "the test at a void, before the first handing: the same", each(holed, "early")), ("copy passes at an order", "the test at an order: the same", each(holed, "order")), ("void stored first", "the void is stored first: the same", each(crossed, "crash")), ("orders follow a void", "orders follow a void: the same", each(crossed, "live")),
         ("void names the counter", "the void names the counter: the key, at a later read", each(loaded, "number")), ("counter stays", "the counter stays, under the note and before a mend: the same", each(loaded, "back")),
         ("number in an erasure", "the number in an erasure: the same", each(stays, "stale")), ("newest link, a new key ends the old one", "it comes on the newest link, with old keys kept in the record: the same", each(relinked, "late")), ("a new key drops reports", "a new key drops reports: the same", each(relinked, "early")), ("destroyed counts once", "the word on a destroyed machine counts once: the same", each(stays, "ruin")), ("a report counts for its void", "it counts for the void that its order names: the same", each(stays, "again")),
         ("list again", "the list comes again: the same", each(loaded, "list")), ("a word raises the counter", "a word on a list, or a mend, raises the counter: the same", each(loaded, "word") + each(loaded, "mend")), ("one write at a mend", "one write at a mend: the same", each(leavers, "cut") + each(leavers, "hole, cut")), ("earlier lists again", "earlier lists come again: the same", each(leavers, "copy")),
         ("newest key at a mend", "a mend names the newest key of a link: the same", each(relinked, "mended")), ("a mend drops reports", "a mend drops orders and reports: the same", each(leavers, "replayed")))
IDLE = (("receipt", "the receipt alone", each(shifted, "end") + each(crossed, "new")), ("number of a handing", "the number of a handing alone", each(stays, "late")), ("one run", "one run alone", each(apart, "twice")),
        ("earlier runs stop", "the stop of earlier runs alone", each(apart, "early")), ("one sid for the owner", "one sid at the owner alone", each(apart, "twice") + each(apart, "early")),
        ("one record", "one record alone", each(generated, "replaced") + each(generated, "crossed")), ("consent names the share", "consents by share alone", each(generated, "crossed")),
        ("void number", "the void number alone", each(foreign, "passed") + each(foreign, "replay") + each(foreign, "restart")),
        ("ends of an order", "the ends of the link in an order alone", each(nuisance) + each(foreign, "passed") + each(wrong, "order")),
        ("owner in an erasure", "the owner in an erasure alone", each(stays, "owner")), ("ends of an erasure", "the ends of its link alone", each(stays, "owner")),
        ("newest link", "the test on the newest link alone", each(relinked, "late")), ("a new key ends the old one", "the end of old keys alone", each(relinked, "late")),
        ("key in an erasure", "tr in an erasure alone", each(stays, "key")), ("latest handing", "the latest number alone", each(crossed, "new")),
        ("no report after a void", "the first test on the void alone", each(crossed, "held") + each(crossed, "new")),
        ("the live split only", "the test on the live split alone", each(stays, "after")), ("bytes go at a void", "the erasure of bytes at a void alone", each(stays, "after") + each(theft, "old") + each(theft, "mended")),
        ("seeds go", "the erasure of seeds alone", each(theft, "plain")), ("the split reads the key", "the key in the streams of a split alone", each(theft, "plain")))

WEAK = (("newest link", "a new key ends the old one"), ("holders on the list",))      # controls that the schedules are too short to meet
good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(c, how) for c in range(3) for how in ("none", "plain", "retry", "stopped", "waiting", "move", "back", "ruin", "relink", "swapped", "swapped, load", "load", "hole")] + [retired(c) for c in range(3)] + [made(c, m) for c in range(3) for m in (False, True)], Land)
    alone = [(", ".join(r), text) for rules, text, plays in TABLE for all_ in [rules.split(", ")] for k in range(1, len(all_)) for r in combinations(all_, k) if any(p(Land(i, r)) for i, p in enumerate(plays))]
    check("no play of a row with two or three rules works with a smaller part of them dropped%s" % "".join(" [%s: %s]" % x for x in alone), not alone)
    for extra, text in (("notes", "a note before each load of a copy"), ("timers", "timers on open handings and runs that fire before a late handing and before the read")):
        left = [(label.split(":")[0], sum(bool(p(more(Land(i, rules.split(", ")), extra))) for i, p in enumerate(plays)), len(plays)) for rules, label, plays in TABLE]
        print("with %s, fewer plays work in these rows: %s" % (text, "; ".join("%s (%d of %d)" % x for x in left if x[1] < x[2])))
    check("a wrong key of a link that stays in the words gives the key under all tested rules, at a later read: 3 of 3, and 0 of 3 with the right key", all(wrong(Land(c), c, "void") and not wrong(Land(c), c, "void", False) for c in range(3)))
    check("a cheater that moves the piece which its peer lacks gets no signature and no piece: 3 of 3", not any(lone(Land(c), c) for c in range(3)))
    check("with no lasting numbers and one restart only, the import ends: 3 of 3", not any(repeated(Land(c, ["last numbers stay"]), c, 1) for c in range(3)))
    check("a restart inside each handing stops the import under all rules: 3 of 3", all(inside(Land(c), c) for c in range(3)))
    out = [[swapped(Land(c, ["addressee of a handing"]), c, order, *x) for x in product(product((0, 1), repeat=2), product(range(3), repeat=2))] for c in range(3) for order in list(permutations(range(3)))[1:]]
    far = Counter(max(s for s, _ in o) for o in out)
    check("links in another order, with no retry and no addressee in a handing: %d cases with %d choices of the cheater each, which reach at most %s; the key shows in %d runs" % (len(out), len(out[0]), ", ".join("%s (%d)" % (STAGES[s], far[s]) for s in sorted(far)), sum(k for o in out for _, k in o)), not any(k or s == 4 for o in out for s, k in o))
    for drop, count in (((), 400), (("no report after a void", "not void at the end"), 100), (("open handings go",), 100), (("ends at the counter",), 100), (("digest at the owner",), 100), *((w, 100) for w in WEAK)):
        out = [walk(Land(i, drop)) for i in range(count)]
        won = sum(bool(o[0]) for o in out)
        check("random schedules%s: %d of %d won, the owner ended in %d, and %d had two splits or more" % (" without: " + ", ".join(drop) if drop else "", won, count, sum(o[1] for o in out), sum(o[2] > 1 for o in out)), bool(won) == bool(drop) or drop in WEAK)
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
