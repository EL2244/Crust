"""Gyre on an untrusted log, the duties outside the library (proofs/gyre-async.md, Tables C and D): operators, clients and nodes that take messages, and moves against them.

Run:  python3 gyre_operators_inputs.py   (about two minutes)

Rule numbers are those of specs/gyre-async.md and its byte file.
Real: the steps and tests of operators, clients and a node, on ledgers, words and machines with a lasting medium; the tests J3 to J5, E2, S7, S8 and W5; each approval as an ask and an answer on a link; Shamir shares of degree f + a, sealed under the seed of a disk.
Ideal: sessions, hashes and signatures. Values are linear forms over a small field, and the rank of the view decides whether the key shows. A session has one attempt, which T echoes release as a mask plus a multiple of the key, with no rejection. A release under a false key hands over the value, which stands for the leak of section 4 there. The adversary opens sessions and picks who hears what. Honest operators take a step of their own choice when the play says so, and only their tests stop them. A chain is a list of signed states, and operators approve its tasks as under sequencers, but in one play.
Each move runs under all rules, where it must fail, and with the rules of its row dropped. The lines "no play found" show moves that fail in both cases.
The key is lost if no stored output, and none made anew from a stored blank output, signs beside silent cheaters after all honest operators have shared all that they hold. On a chain only the installed output signs. Late means that the machines of a committee are read after the key has left it and the news has come.
Unfit plays run beside a committee with more than f corrupt positions, and plays with a read key beside one more identity key of a signing committee. Unless a play says otherwise it runs at 3 of 4, beside one corrupt seat.
"""
import sys

from _gyre_operators_plays import *


def noise(how):
    """Two identity keys of the signing committee, one of them read, endorse noise on an OPEN of an approved task."""
    def run(n):
        w = Launch(n); r = w.first(); w.form(2, "ABCA" if how == "sibling" else "ABCz"); t = task("reshare", hsh(r["out"]), dig(w.com[2])); [o.approve(t=t) for o in w.who()]
        if how == "sibling": leak(w, "A", 2, 4)
        x = w.fake(1, 2, w.key, w.sks(1, "A"), dict(task=t, number=1, lives=()), {1: "shown"} if how == "shown" else {}); w.tell(x); h = hsh(x["out"])
        w.keep(x); [o.hear_kept(w=w.word("z", "kept", h=h, pos=4 if how == "again" else 1)) for o in w.who() if how in ("again", "other")]
        w.acts([x], drop=False); return w.lost(w.key)
    return run
def kept_after(n, withdrawn=True):
    """A copy with the true entry of A and noise elsewhere gets its pass while its signer is listed, and is kept after the withdrawal, or with no withdrawal."""
    w = Launch(n); r = w.first(); w.form(2); new = w.move(r, 2, tell=""); sks = w.sks(1, "A"); z = w.fake(1, 2, w.key, sks, new["op"]); out = new["out"] | dict(ent=new["out"]["ent"][:1] + z["out"]["ent"][1:])
    x = z | dict(out=out, cert=tuple((p, n.sign(sk, "endorse", w.ns, out["sid"], p, hsh(out))) for p, sk in sks.items())); w.tell(x); t = task("sign", hsh(out)); [o.approve(t=t) for o in w.who()]
    w.session(t, w.com[2], None, x); [o.withdraw(number=1) for o in w.who() if withdrawn]; w.keep(x); w.acts([x], drop=False); return w.lost(w.key)
def kept_blank(n):
    """A copy of a second blank output, with the key written in, is offered for a keep on the OPEN of its key generation. Its entries have the shape of blank shares, so S8 gives no pass."""
    w = Launch(n); r = w.first(); r2 = w.step(r, 2); b = w.keygen(2, 1); x = w.fake(2, 2, w.key, w.sks(2, "A"), b["op"], like=b); w.tell(x); w.keep(x); w.acts([r2, x]); return w.lost(w.key)
def unnoted(how):
    """All list committee 9, where the party of A is corrupt beside the cheater, and no resharing toward it was approved. B joined late. The OPEN names a task that nobody noted, a noted one toward another target, or a noted key generation in committee 9."""
    def run(n):
        w = Launch(n, "ACD"); r = w.first(1, "ADCz"); B = w.add("B", w.O["A"].L["table"], w.O["A"].L["blank"]); B.list(number=1); B.store(**r); r2 = w.step(r, 2); w.news(); w.form(9); leak(w, "A", 9, 1)
        t = task("keygen", None, dig(w.com[9])); [o.approve(t=t) for o in w.who() if how == "keygen"]
        x = w.fake(9, 9, w.key, w.sks(9), dict(task=None, target=dict(r2["op"], number=77), keygen=dict(task=t, number=77, lives=()))[how]); w.tell(x); w.keep(x); w.acts([x], "B", drop=False); return w.lost(w.key)
    return run
def beside_unfit(how):
    """Operator A sits in a committee that is not fit and lists it. B joined with the second committee."""
    def run(n):
        w = Launch(n, "ACD"); r = w.first(1, "ADCz"); B = w.add("B", w.O["A"].L["table"], w.O["A"].L["blank"]); B.list(number=1); B.store(**r); r2 = w.step(r, 2); w.news(); U = w.form(9, "Axyz", who="A")
        B.enter_late(words=[w.O["A"].say_entry(number=9), w.word("z", "entry", number=9, digest=dig(U), ops=tuple("Axyz"))], com=U, by=2)
        uu, cu = w.fake(9, 9, w.key, w.sks(9)), w.fake(2, 9, w.key, w.sks(2)); [o.hear_kept(w=w.word(x, "kept", h=hsh(r["out"]), pos=p)) for o in w.who() for r in (uu, cu) for p, x in ((2, "x"), (3, "y"))]
        w.acts(dict(alone=[uu], joined=[r2, uu], unsigned=[cu])[how], drop=False); return w.lost(w.key)
    return run
def on_chain(how, voters=1):
    """The new output has its CERT in the state and is kept, and a trail on it comes before the block that installs it. The keys of committee 1 vote until that block, or the voters sit in no committee."""
    def run(n):
        w = Launch(n, kind="chain"); r = w.first(); w.form(2); new = w.move(r, 2); w.keep(new); h, b = hsh(new["out"]), w.final[w.live]
        w.acts([new], final=dict(old=b, cert=dict(state=h, hash=H("state", h), sig=n.sign(w.bad[w.com[1][2][3]]["sk"], "block", H("state", h))), state=b | dict(state=h))[how]); w.epoch_ends(new, voters); return w.lost(w.key)
    return run
def own_output(n): w = Launch(n); r = w.first(); w.acts([r]); return w.lost(w.key)
def fork(n):
    w = Launch(n); r = w.first(); w.step(r, 3); r2 = w.step(r, 2); w.done(w.move(r2, 2, 1)); w.news(); return w.lost(w.key)
def after_move(n): w, _ = moved(n); return w.lost(w.key)
def late_read(n): w, *_ = retired(n); return w.late(1)
def crash(again):
    """A and B stop between the end of their processes and the erasure, and start again. The trail comes once, or a second time."""
    def run(n):
        w = Launch(n); r = w.first(); new = w.step(r, 2); [setattr(o, "crash", True) for o in w.who("AB")]; w.acts([new])
        if again: w.acts([new])
        return w.late(1)
    return run
def copied(n): w = Launch(n); r = w.first(); [o.copy_disk(vk=w.com[1][2][j]) for j, o in enumerate(w.who("AB"))]; r2 = w.step(r, 2); w.done(w.move(r2, 2, 1)); w.news(); return w.late(1)
def borrowed(n):
    """Three corrupt operators among seven seats, one of which shows an honest key of a naming that was given up."""
    w = Launch(n, "ABCDH"); w.O["H"].name_committee(number=7, f=1, T=3, ops=tuple("HABz")); vh = w.O["H"].make_disk(number=7, seat=1); said = w.keys(1, "ABCDxyz", 2, 5, "ABCD"); said[6] = w.seat("z", 1, 7, vh["key"]) | dict(sig=vh["sig"])
    [o.learn_key(w=x) for o in w.who("ABCD") for x in said]; com = w.close(1, "ABCDxyz", "ABCD")
    if not com or not w.fit(com): return False
    c = Client(n, w.name, w.ns, com, tuple("ABCDxyz")); c.set_up(words=[w.word(x, "group key", key=other_key(n)) for x in "xyz"]); return bool(c.take_signature(msg=b"m", sig=n.sig(Lin(7), b"m")))
def false_cert(w, c, first=False):
    """The application names a task on an output of a committee that is not fit, or on its blank output, and this committee endorses an output under another key."""
    U = w.form(9, "wxyz"); t = task("reshare", hsh(w.fake(9, 9, None if first else c.key, w.sks(9))["out"]), dig(U)); c.name_task(t=t, com=U, first=first)
    return c.take_cert(t=t, **w.fake(9, 9, other_key(w.n), w.sks(9), dict(task=t, number=1, lives=())))
def wrong_cert(n): w = Launch(n); w.first(); c = Client(n, w.name, w.ns, w.com[1], tuple("ABCz")); c.set_up(words=w.said); return bool(false_cert(w, c))
def twins(how):
    """A second process of A acts under the life that the session lists, after a start on a stuck source or from a snapshot. Each of two messages then has T echoes."""
    def run(n):
        n.stuck = how == "stuck"; w = Launch(n); r = w.first(); t = task("sign", hsh(r["out"]), None, 3); P = {p.op.name: p for p in w.boot()}
        [(o.approve(t=t), o.approve_message(key=w.key, msg=b"1"), o.approve_message(key=w.key, msg=b"2")) for o in w.who()]; e = w.session(t, w.com[1], None, r)
        if how == "stuck": q = w.O["A"].start(P["A"].vk); q.join(**e.args)
        else: q = w.O["A"].resume(P["A"])
        e.sign(b"1", [P["A"], P["B"]]); e.sign(b"2", [P["C"]] + [q] * bool(q)); return shows(n)
    return run
def client(how):
    """Cheaters say a key of their own to a client, in words, in a CERT or beside a signature, and sign under it."""
    def run(n):
        w = Launch(n); w.form(1); b = w.keygen(1); r = w.move(b, 1); c, bad = Client(n, w.name, w.ns, w.com[1], tuple("ABCz")), other_key(n); lie = lambda x: w.word(x, "group key", key=bad)
        if how == "signer":
            U = w.form(9, "Axyz", who="A"); x = w.fake(9, 9, bad, w.sks(9), dict(task=task("reshare", hsh(b["out"]), dig(U)), number=1, lives=())); w.tell(x, "A")
            c.set_up(words=[lie("z")] + [s for s in [w.O["A"].learn_group_key(h=hsh(x["out"]))] if s])
        elif how in ("cert", "out"): c.set_up(words=[o.learn_group_key(h=hsh(r["out"])) for o in w.who()])
        else: c.set_up(words=[lie(x) for x in how])
        if how == "cert": false_cert(w, c, True)
        return bool(c.take_signature(msg=b"m", sig=n.sig(Lin(7), b"m"), **(dict(out=r["out"] | dict(key=bad)) if how == "out" else {})))
    return run
def node_open(n):
    w = Launch(n, kind="chain"); r = w.first(); w.form(2); new = w.move(r, 2, tell=""); w.install(new); w.share(); w.keep(new); w.news(); return w.late(1)
def node_age(asked):
    """A misses two moves. It then gets outputs from the node alone, or from the other operators too."""
    def run(n):
        w = Launch(n, "ABCD", "chain"); r = w.first(late="B")
        for k in (2, 3): w.form(k, "DBCz", who="BCD"); r = w.move(r, k, who="BCD"); w.done(r, "BCD")
        w.news("BCD"); w.node.age(w.live); [w.O["A"].list(number=k) for k in (2, 3)]; w.news(asked); return w.late(1)
    return run


TABLE = [
    ("counts from the naming", "counts from the naming (5 of 7; key)", [lower_counts]), ("key from its operator", "the sender of a key (key)", [early_word]),
    ("key from its operator, confirm from its operator", "the sender of both key and confirmation (key)", [stranger_seat]), ("one naming for a number", "one naming for a number (named twice; lost)", [renamed]),
    ("free number at an entry, entries never change", "a free number at an entry, and entries never change (two namings; late)", [same_number(False)]),
    ("entries never change", "entries never change (two namings; late)", [late_confirmation]),
    ("all seats confirm", "confirmations of all seats (lost)", [split("apart")]), ("first key, one digest", "the first key and one digest (lost)", [split("again")]),
    ("first key", "the first key alone (chain, 5 of 7; lost)", [late_trade]), ("new disk", "a new disk alone (two committees confirmed at once; lost)", [early_disks]),
    ("old keys untested at an entry by words", "no test on old keys at an entry by words (lost)", [reused_key("sequencers"), reused_key("chain")]), ("own keys untested at an entry by words", "no test on own keys there (lost)", [lent_key("sequencers"), lent_key("chain"), lent_signer]),
    ("confirmed digest at its number", "a confirmed digest at its number (unfit; lost)", [own_number]),
    ("last not lower", "the order in the last output alone (unfit; lost)", [lower_last]), ("a resharing", "a keep reads the OPEN of a resharing (unfit; lost)", [unnoted("keygen")]), ("signer listed at keep", "the listed signer at a keep (read key; lost)", [kept_after]),
    ("noted task", "the noted task at a keep (unfit; lost)", [unnoted("task")]), ("W5 at a keep", "W5 at a keep (unfit; lost)", [unnoted("target")]), ("answer from the list", "answers from the list alone (false chain, read key; key)", [false_state]),
    ("new disk, no key of another entry", "a new disk and the test on old keys (lost)", [same_disks]), ("own seeds", "seeds of their own (key)", [template]), ("read back", "the read back (one torn write; lost)", [torn]),
    ("operators in an entry word", "equal operators in words on an entry (key)", [false_operators]), ("count of entry words", "the count of words on an entry (lost)", [false_number(1)]), ("speakers listed", "speakers from a listed committee (unfit; lost)", [false_number(5)]),
    ("dropped for good", "a drop is for good (read key; key)", [listed_again]), ("tasks go with the signer", "tasks go with the signer (read key; key)", [open_session]),
    ("endorsed", "endorsements at a store (move barred; unfit, lost)", [barred("told"), beside_unfit("unsigned")]), ("output stored", "the output of a task is stored (move barred)", [barred("claim")]),
    ("signer listed", "its signer is listed (read key; move barred)", [barred("read")]), ("filed after the tests", "filing after the tests (late)", [poisoned("cert")]), ("open gives sid", "the OPEN gives the sid (late)", [poisoned("op")]),
    ("discard none", "no discard (lost)", [discarded]), ("target listed, answer from the list", "a listed target and answers from the list (unfit; key)", [unfit("unlisted")]),
    ("task whole", "the whole task (unfit; key)", [unfit("other task")]), ("task whole, committee whole", "the whole task and committee (5 of 7; key)", [same_keys]),
    ("one blank", "one blank output (two keys)", [second_blank("plain")]), ("one blank, one key for a target", "the same, and the note beside the target (two keys in one committee)", [second_blank("same")]),
    ("first ledger", "one ledger for a name (two keys)", [second_blank("join")]), ("no older ledger", "no older ledger (two keys)", [second_blank("older")]), ("failed part stops", "a failed part stops (two keys)", [second_blank("failed")]),
    ("one live ledger", "one live ledger (two keys)", [second_blank("twin")]), ("no party moves", "no party moves to another role (two keys; lost)", [second_blank("move"), merged]),
    ("confirm from its operator", "the sender of a confirmation (lost)", [split("claims")]), ("operators in a confirmation", "the operators in a confirmation (two namings; chain, 5 of 7; lost)", [two_names, traded]),
    ("an answer names its ask", "an answer names its ask by the hash (read key; key)", [lambda n: open_session(n, tap="replay")]), ("an answer is authentic", "an answer is authentic (read key; key)", [lambda n: open_session(n, tap="make")]),
    ("a missing answer refuses", "a missing answer refuses (read key; key)", [lambda n: open_session(n, tap="silent")]), ("life and count in an ask", "life and count in an ask (stuck source, read key; key)", [stuck_ask]),
    ("a link for each machine", "a link for each machine (read key, late; key)", [read_link]), ("by position in a confirmation", "operators by position in a confirmation (chain, 5 of 7; lost)", [traded]),
    ("operators stand by position", "operators stand by position (chain; late)", [rising_keys]),
    ("an output stays once listed", "an output stays once its signer is listed (outputs from the cheater alone; lost)", [flood(False)]), ("signer noted with the task", "the signer is noted with the task (read key, two failed copies; key)", [lambda n: open_session(n, "AB")]),
    ("marks at a join", "marks at a join (read key; a newcomer barred)", [newcomer]),
    ("signed by the key", "the signature in a word key (5 of 7, three corrupt operators; forgery)", [borrowed]), ("signer listed, answer from the list", "a listed signer and answers from the list (read key; key)", [still_held]),
    ("order rises", "the order rises (late)", [lower_order]), ("order rises, last not lower", "the same, and the order in the last output (lost)", [back_again]),
    ("one key for a target", "one key for a target (two blank outputs; lost)", [two_keys("target")]), ("key of the trail", "the key of a trail (two blank outputs; lost)", [two_keys("trail")]),
    ("open names the blank", "the OPEN names the blank output (two blank outputs; lost)", [two_keys("open")]), ("blank committee signed", "its committee signed (unfit; forgery)", [client("signer")]),
    ("counter at each start", "the counter at each start (stuck source; key)", [twins("stuck")]), ("no snapshot", "no snapshot (key)", [twins("copy")]), ("memory only", "memory only (late)", [late_read]),
    ("a pass", "the pass of S8 (read key; lost)", [noise("plain")]), ("encrypted", "the flag (read key; lost)", [noise("shown")]), ("pass at this position", "the pass at this position (read key; lost)", [noise("sibling")]),
    ("kept from its operator", "the sender of a word kept (read key; lost)", [noise("other")]), ("distinct positions", "distinct positions (read key; lost)", [noise("again")]), ("count of kept", "their count (read key; lost)", [noise("plain")]),
    ("last committee listed", "the last committee is listed (unfit; lost)", [beside_unfit("alone")]), ("start", "the first output (unfit; lost)", [beside_unfit("alone")]), ("each signed the next", "each committee signed the next (unfit; lost)", [beside_unfit("joined")]),
    ("installed", "the state names the output (chain, voters in the committee, a true block of the old state; lost)", [on_chain("old")]), ("certificate", "the certificate (chain, voters in the committee; lost)", [on_chain("cert")]), ("state under its hash", "the hash of the state (chain, voters in the committee; lost)", [on_chain("state")]),
    ("last above the disk", "the last committee is above the disk (lost)", [own_output]), ("signer at or above", "the signer at a destruction (lost)", [fork]), ("signer above", "the signer at a drop (lost)", [after_move]),
    ("mark first", "the mark comes first (crash, the trail comes once; late)", [crash(False)]), ("marks are finished", "marks are finished (crash, the trail comes once; late)", [crash(False)]), ("processes end", "processes end (late)", [late_read]), ("each copy goes", "each copy goes (late)", [late_read]),
    ("a copy is noted", "a copy of a disk is noted (late)", [copied]),
    ("client count", "D: the count of words (forgery)", [client("z")]), ("client: distinct positions", "D: distinct positions (forgery)", [client("zz")]), ("client: noted operators", "D: noted operators (forgery)", [client("zx")]),
    ("no key from a cert", "D: no key from a CERT (unfit; forgery)", [client("cert")]), ("key of a cert", "D: the key in a CERT is the stored one (unfit; a false CERT taken)", [wrong_cert]), ("stored key", "D: the stored key (forgery)", [client("out")]),
    ("node keeps the open", "D: a node keeps the OPEN (late)", [node_open]), ("node drops no output", "D: a node drops no output (outputs from the node alone; late)", [node_age("A")])]
IDLE = [
    ("one digest", "one digest alone", [split("again")]), ("no key of another entry", "the test on old keys alone", [reseated(False), reseated(True)]), ("free number at an entry", "a free number at an entry alone", [same_number(True)]),
    ("target listed", "a listed target alone", [unfit("unlisted"), early_approval]), ("committee whole", "the whole committee alone", [same_keys]),
    ("refresh has another signer", "another signer in a refresh", [refreshed]), ("a resharing", "the OPEN of a resharing, on a copy of a second blank output (read key)", [kept_blank]),
    ("installed", "the state that names the output, if voters sit in no committee", [on_chain("old", None)]), ("certificate", "the certificate, if voters sit in no committee", [on_chain("cert", None)]),
    ("state under its hash", "the hash of the state, if voters sit in no committee", [on_chain("state", None)]),
    ("mark first", "the mark first, if the trail comes again", [crash(True)]), ("marks are finished", "finished marks, if the trail comes again", [crash(True)]),
    ("node drops no output", "a node's outputs, if other operators hand theirs on", [node_age(None)]),
    ("an output stays once listed", "the rule that an output stays, if honest operators have handed it on", [flood(True)])]


def honest(kind, ops, f, T, late):
    def run(n):
        who = [x for x in ops if x.isupper()]; w = Launch(n, who, kind); r = w.first(1, ops, f, T); c = Client(n, w.name, w.ns, w.com[1], tuple(ops)); took = c.set_up(words=w.said); calm = not n.refused
        for k in (2, 4):
            if k == 4: w.form(3, ops, f, T); given = w.move(r, 3, tell="")  # committee 3 takes its shares, and nobody is told the output
            r = w.step(r, k, ops, late, f=f, T=T); [o.restart() for o in w.who()]; w.boot(); w.news()
        c.name_task(t=task("reshare", hsh(r["out"]), dig(w.com[4]), 1), com=r["out"]["com"]); r = w.move(r, 4, 1); took = took and c.take_cert(t=r["op"]["task"], **r); w.done(r); w.news(); s = w.sign(r, b"m", silent=True)
        left = sorted({k for o in w.who() for (k, _), vk in o.L["disks"].items() if o.machines[vk].medium}); listed = sorted({o.num(d) for o in w.who() for d in o.L["listed"]})
        print("%s, %d of %d: disks are left for committee %s, committee %s is listed, and late reads of all others fix %d sums on the key" % (kind, T, len(ops), left, listed, w.late(1, 2, 3)))
        return calm and given and took and c.take_signature(msg=b"m", sig=s) and left == listed == [4] and not w.late(1, 2, 3) and not w.lost(w.key)
    return run


def walk(n):
    """A random schedule with one key: namings, moves, refreshes, keeps, trails, crashes and restarts reach random sets of operators, and the corrupt operator may show two keys. It makes no move on secrecy, the cheater draws each key anew, and each party of an honest operator is honest. On a chain one new output in three is never installed, and processes may still join under it, which is more than B5 gives the adversary."""
    w = Launch(n, "ABCD", ("sequencers", "chain")[n.rng.integers(2)]); pick = lambda xs: xs[n.rng.integers(len(xs))]; some = lambda low=0: "".join(n.rng.permutation(list("ABCD"))[:n.rng.integers(low, 5)])
    recs, free, chain = [w.first()], list(n.rng.permutation(range(2, 7))), w.fields[0] == "chain"
    for i in range(24):
        act = n.rng.integers(6) * (i > 1)
        if act == 0 and free:
            k, ops = int(free.pop()), some(4)[:3] + "z"; said = w.keys(k, ops, 1, 3); two, left = w.seat("z", k, 4), some() if n.rng.integers(3) == 0 else ""
            [o.learn_key(w=x) for o in w.who() for x in said[:3] + [two if o.name in left else said[3]]]; w.close(k, ops, lists=some(3), shut=some()[:2])
            w.com[k] = pick([o.L["table"][k][0] for o in w.who() if k in o.L["table"]] or [None])
        if act in (1, 2):
            r = next(x for x in recs if hsh(x["out"]) == w.live) if chain else pick(recs); who = some(3); new = w.move(r, pick(list(w.com)), next(w.num), who=who, late=some()[:n.rng.integers(2)], tell=some())
            if new: recs.append(new); chain and n.rng.integers(3) and w.install(new)
        if act == 3 or act == 2 and new: r = pick(recs[-2:]); who = some(2); w.tell(r, who); w.keep(r, who, hear=some(2))
        if act == 4:
            p = [pick(recs)]
            while len(p) < 4 and n.rng.integers(2) and (more := [r for r in recs if r["out"]["signer"] == dig(p[-1]["out"]["com"]) and r not in p]): p.append(pick(more))
            w.O[pick("ABCD")].crash = bool(n.rng.integers(2)); w.acts(p, some(1))
        if act == 5: [o.restart() for o in w.who(some())]; n.rng.integers(3) or [o.withdraw(number=pick(list(o.L["table"]))) for o in w.who(some())]; w.boot(some()); n.rng.integers(2) and w.entries(); [o.list(number=k) for o in w.who(some()) for k in o.L["table"]]
    w.news(); return w.lost(w.key)


def newcomers(kind):
    """An operator joins late, a seat enters by words after a withheld confirmation, and a client takes the first two CERTs. On a chain no OPEN of the blank output is handed on."""
    def run(n):
        w = Launch(n, kind=kind); w.form(1); c = Client(n, w.name, w.ns, w.com[1], tuple("ABCz")); b = w.keygen(1, tell=""); w.blank = b; w.tell(b | dict(op=None)); r = w.move(b, 1)
        [c.name_task(t=x["op"]["task"], com=w.com[1], first=True) for x in (b, r)]; took = c.take_cert(t=b["op"]["task"], **b) and c.take_cert(t=r["op"]["task"], **r) and not c.key and c.set_up(words=[o.learn_group_key(h=hsh(r["out"])) for o in w.who()]); w.done(r)
        L = w.O["A"].L; D = w.add("D", L["table"], L["blank"], L["dropped"]); D.list(number=1); D.store(**r); said = w.keys(2, "DBCz", 1, 3, "BCD"); [o.learn_key(w=x) for o in w.who("BCD") for x in said]; w.close(2, "DBCz", "BCD", shut="D")
        r = w.move(r, 2, who="BCD"); w.entries(); [o.list(number=2) for o in w.who()]; w.tell(r); w.done(r); r = w.move(r, 2, 1); w.done(r); w.news()
        return took and c.take_signature(msg=b"m", sig=w.sign(r, b"m", silent=True)) and not w.late(1) and not any(m.medium for m in w.O["A"].machines.values())
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    check("under all rules, one failed copy of an output that one honest operator alone has stored loses the key, and the key stays if the copy holds", one_copy(World(0)) and not one_copy(World(0), False))
    check("under all tests, two namings under one number, which the agreement on numbers bars, shut a seat out and lose the key, and the key stays under two numbers", taken_number(World(0)) and not taken_number(World(0), 7))
    check("outside Few, a false number for a committee that nobody has confirmed loses the key if it is higher, and the true number does not", early_number(2, 9, False)(World(0)) and not early_number(9, 9, False)(World(0)))
    check("outside Few, such a number shows the key late if it is lower, and the true number does not", early_number(5, 3, True)(World(0)) and not early_number(3, 3, True)(World(0)))
    check("outside Few, with a read key of a signer that is listed, honest members sign under a false copy and the key shows, and after the drop they do not", still_listed(World(0)) and not still_held(World(0)))
    check("outside Few, with such a key a copy with one true entry is kept and the key is lost, and after a withdrawal it is not", kept_after(World(0), False) and not kept_after(World(0)))
    check("outside Few, a late joiner that lists a higher committee that is not fit destroys its live disk and the key is lost, and with no listing it is not", late_joiner(World(0), "B") and not late_joiner(World(0), ""))
    controls(check, TABLE, IDLE, [honest(k, *x) for k in ("sequencers", "chain") for x in (("ABCz", 1, 3, ""), ("ABCz", 1, 3, "A"), (SEVEN, 2, 5, "AB"))] + [newcomers("sequencers"), newcomers("chain")], World)
    for drop, runs in (((), 250), (("all seats confirm",), 50), (("signer above",), 50), (("last above the disk",), 50), (("order rises", "last not lower"), 50)):
        hit = sum(walk(World(i, drop)) for i in range(runs)); check("random schedules without %s: the key was lost in %d of %d" % (", ".join(drop) or "a dropped rule", hit, runs), bool(hit) == bool(drop))
    print("random schedules without signer at or above, which they seldom show: %d of 100" % sum(walk(World(i, ("signer at or above",))) for i in range(100)))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
