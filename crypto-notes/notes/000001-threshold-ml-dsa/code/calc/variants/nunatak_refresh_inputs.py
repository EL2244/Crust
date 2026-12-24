"""Nunatak's refresh and repair: machines take messages and make the tests of the tables in proofs/nunatak-refresh.md.

Run: python3 nunatak_refresh_inputs.py
Models: machines with a disk and a memory, births, descriptions, runs, the store with power cuts, triggers, deadlines, restarts, reads, and batches and signing as linear forms.
KEM, signatures, hashes and the tags of signing are ideal. The key has two values, which are forms over a small field, and the rank of the view decides whether it shows.
Not modelled: key generation (ideal), retries and reports of the first committee, ranges of values, the test of an encapsulation key, loads, import, the adder, the check and stock signatures.
A play reads only messages, public lists and the machines that it has read or holds.
Under all rules a play counts as a success if one sum on the key shows. With the rules of its row dropped, each line also gives the number of values of the key that show.
A key counts as lost if, once their runs have timed out, the machines that are left could not form one value of it from all that they hold and all messages.
The last lines count exposed and faulty places as premises (B) and (A) do.
"""
import sys
from functools import partial as P

from _nunatak_refresh_plays import *

REPAIRS = [(v, a) for v in range(3) for a in others(v)]
LIES = (none, parts, false_hash), (piece, salt, low, stranger)


def plain_move(net, v):
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v) if v is not None else None).run().end()
    return m.done() and all(len(h.disk["places"]) == 1 for h in m.hosts) and not K.false(m.hosts) and all(signs(m, r, "m%d" % r[0]) for r in ((0, 1, 2), (1, 2, 0), (2, 0, 1))) and not net.fixes()


def plain_loss(net, v, lost):
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v)).run().end()
    return K.lost([h for j, h in enumerate(m.hosts) if j != lost])


def chain(net, first):
    """Five moves. One number of each committee is read after its trigger and before the next birth, and lost devices are destroyed."""
    m, hs = scene(net)
    K, ok = m, True
    for o, v in enumerate((None, first, None, (first + 1) % 3, None)):
        m.hosts[(o + first) % 3].read()
        ok &= signs(m, (o % 3, (o + 1) % 3, (o + 2) % 3))
        m = Move(m, o + 1, v, fresh(net, m, v) if v is not None else None).run().end()
        [h.restart() for h in m.hosts]
        ok &= m.done() and not K.false(m.hosts)
    m.hosts[first].read()
    return ok and signs(m) and not net.fixes()


def cut(net, point, i, v):
    """The power fails at one point. Each two old machines or all three new ones hold the key, and a further move ends."""
    K, hs = scene(net)
    new = fresh(net, K, v) if v is not None else hs
    new[i].cut = point
    m = Move(K, 1, v, new).run()
    [h.ask(at=a) for h, a in zip(new, m.at)] if m.ok else None
    m.end()
    [h.tick(now=100) for h in new]
    ok = all(K.held([new[a], new[b]]) for a in range(3) for b in range(a) if v not in (a, b) or m.shows(0))
    src = m if m.ok and all(h.named(m.sid) for h in new) else K
    n = Move(src, 2, v, fresh(net, src, v) if v is not None else None, deadline=200).run().end()
    return ok and n.done() and signs(n) and not K.false(n.hosts) and not net.fixes()


def retry(net, v):
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v) if v is not None else None).run(1, 2)
    [h.restart() for h in m.hosts[:2]]
    return m.run(2).end().done() and signs(m)


def beside(net, v):
    """The survivors still sign on a batch that the lost party dealt."""
    K, hs = scene(net)
    roles = (v, *others(v))
    name = batch(K, roles)
    Move(K, 1, v, fresh(net, K, v))
    [hs[i].consent(sid=K.sid, msg="m") for i in others(v)]
    return sign(K, roles, name, "m")


honest = ([P(plain_move, v=v) for v in (None, 0, 1, 2)] + [P(chain, first=v) for v in range(3)] + [P(retry, v=v) for v in (None, 0, 1, 2)] + [P(beside, v=v) for v in range(3)]
          + [P(cut, point=p, i=i, v=v) for p in ("birth", "signed", "key", "share", "ack", "trigger") for i in range(3) for v in (None, 0, 2)])
lies = ([P(cheat, c=c, v=v, lie=l) for c in range(3) for v in (None, 0, 1, 2) for l in LIES[0]] + [P(cheat, c=c, v=v, lie=l) for v, c in REPAIRS for l in LIES[1]]
        + [P(cheat, c=c, v=None, lie=none, edit=e) for c in range(3) for e in (mirror, twice, one_stream)] + [P(cheat, c=c, v=v, lie=piece, edit=flip) for v, c in REPAIRS])
honest += [lambda n, p=p: not p(n) for p in lies]

reads = [P(epochs, a=a, b=b) for a, b in ((0, 1), (1, 2), (2, 0))] + [P(repaired, v=v, a=a) for v, a in REPAIRS]
each = lambda lie, **k: [P(cheat, c=c, v=v, lie=lie, **k) for v, c in REPAIRS]
three = lambda lie, **k: [P(cheat, c=c, v=None, lie=lie, **k) for c in range(3)]
lower = lambda lie, **k: [P(cheat, c=min(others(v)), v=v, lie=lie, **k) for v in range(3)]
moved, false_t0, false_pk = Key.moved, P(Key.other, field="t0"), P(Key.other, field="pk")
then = lambda f, **k: [P(repaired, v=v, a=a, then=f, **k) for v, a in REPAIRS]

inside = [
    ("own tr, key from pk", "the hash of the stored key at birth and at erasure: another key is lost, with nobody corrupt", [other_key]),
    ("own tr", "the hash of the stored key at birth: the same, after a read of a newcomer in its run", [P(foreign, v=v, how="birth") for v in range(3)]),
    ("pk tr", "the newcomer tests the hash of the public key: the same", [P(foreign, v=v, how="run") for v in range(3)]),
    ("own number, by number", "the number of the stored share, and old values taken by their numbers: the key", [swap]),
    ("birth data", "the description holds the data of the birth: the key", [source]),
    ("fresh key", "the link key comes from fresh coins: the key", [P(stand_in, how="key", v=v) for v in range(3)]),
    ("peer keys", "keys of peers come from the description: the key", [P(stand_in, how="own", v=v) for v in range(3)]),
    ("peer keys", "the same for acknowledgements: the key is lost", [P(trigger, how="keys")]),
    ("fresh seed", "a fresh seed for each run: the key", reads),
    ("sign 0", "the signature on round 0: the key", [P(stand_in, how="round 0", v=0)]),
    ("sign 1", "the signature on round 1: the key", [P(stand_in, how="round 1", v=2)]),
    ("one run", "a new run erases the one before: the key", then(stalled("new"))),
    ("stop erases", "a run that stops erases its state: the key", then(stalled("timeout")) + then(stalled("tag"))),
    ("once", "one message from each peer in a round: a false share is stored", three(none, edit=twice)),
    ("rising", "rising run numbers: one number is joined again", [P(counted, how="same")]),
    ("run on disk", "the run number outlasts a restart: the same", [P(counted, how="restart")]),
    ("three labels", "run key, pair key and salt have labels of their own: the key", reads),
    ("new pair keys", "new pair keys, in a refresh: the key", reads[:3]),
    ("new pair keys", "the same in a repair, from the lost device and a survivor after its trigger: the key", [P(device, v=v, a=a) for v, a in REPAIRS]),
    ("name run, name messages, never replaced", "names differ, and a stored name is not replaced: the key is lost", [same_name]),
    ("pad", "pads: the key", reads),
    ("label step", "the step in the labels: a sum on the key", each(none)),
    ("label sender", "the sender in the labels: a false sharing is stored", three(none, edit=mirror)),
    ("part label", "the part has a label of its own: the key", each(none)),
    ("tag 2", "the tag of step 2: a moved piece is stored", each(piece, edit=flip, harm=moved)),
    ("piece hash", "the newcomer tests each piece and salt: a moved piece is stored", each(piece, harm=moved)),
    ("shift places", "two shifts from two places of the stream: the key", [P(epochs, a=a, b=2) for a in (0, 1)]),
    ("tag 3", "both tags of step 3: a false sharing is stored", three(parts)),
    ("head shift, head piece", "seed and new piece in the heads: the same", three(parts)),
    ("head piece", "the new piece in the heads: the same, after a false share at a clean machine", [P(false_piece, v=v) for v in range(3)]),
    ("head public", "the public values in the heads: a false t0 is stored", lower(low, harm=false_t0)),
    ("pk tr, head public", "these and the hash of the public key: a false public key is stored", lower(stranger, harm=false_pk)),
    ("equal hashes", "two equal hashes: the next repair moves a piece", [P(planted, c=c) for c in range(3)]),
    ("key goes", "the link key goes at the store: the key", then(alone(), shown=False)),
    ("key first", "it goes before the share is written: the key, after a power cut", then(alone("share"), shown=False)),
    ("share first", "the share is written before the acknowledgement leaves: the key is lost", [early]),
    ("one meaning", "erasure reads 'has stored' as the trigger does: the key is lost", [half_stored]),
] + [("erase " + x, "the store erases " + t + ": the key, from a late read", reads) for x, t in (
    ("fresh", "the fresh seed"), ("seed", "the own seed"), ("kem", "ML-KEM keys, coins and secrets"), ("run keys", "run keys"), ("pads", "pads"), ("bodies", "plain bodies"),
    ("parts", "parts"), ("shift", "the shift and its seed"), ("copies", "copies of old values"))] + [
    ("own memory", "a batch serves the place that prepared it: the key", [mixed]),
    ("both acks", "acknowledgements of both other numbers: the key is lost", [P(trigger, how="twice")]),
    ("ack signature", "their signatures: the same", [P(trigger, how="false")]),
    ("own store", "the machine has stored this sharing: the same", [P(trigger, how="unstored")]),
    ("order from store", "the order comes from the store: the same", [P(trigger, how="order")]),
    ("stored stays", "deadline and caller erase no stored place: the same", [P(expired, how=h) for h in ("clock", "word")]),
]
limits = [
    ("order above", "an order above all that were noted: the key, from reads before and after a trigger", [P(epochs, order=0)]),
    ("orders on disk", "noted orders outlast a restart: the same", [P(epochs, order=0, restart=True)]),
    ("birth data", "the order in the description is that of the birth: the same", [high]),
    ("source below trigger", "no source below a trigger: the key", [older]),
    ("none noted", "no first share below a noted order: the key", [late_first]),
    ("own tr", "the hash of the stored key at birth: a run outlives its source, and the key shows", [P(outlives, tr=H("no key"))]),
    ("source order", "the order of the stored share: the same", [P(outlives, srcorder=2)]),
    ("erase waiting", "a waiting place goes with its source: the same", [outlives]),
    ("drop waiting", "a birth erases other waiting places: a repair cannot end", [stale]),
    ("bar", "survivors work no more with the lost number: the removed party signs", [P(removed, restart=False)]),
    ("bar on disk", "this outlasts a restart: the same", [P(removed, restart=True)]),
    ("marks add", "a later repair keeps the earlier mark: the same", [remark]),
    ("cap", "the cap: more runs", [P(counted, how="up")]),
    ("consent names", "a consent names the sharing: two signatures on one consent", [doubled]),
    ("erase shares", "the trigger erases old shares: the key", [epochs]),
    ("erase batches", "and batches: the key", [P(epochs, before=in_flight)]),
    ("erase approvals", "and approvals: the key", [P(epochs, before=approved)]),
    ("repeat at start", "a start repeats the erasure: the key", [P(epochs, cut="trigger")]),
    ("deadline", "the deadline: one read and one loss end the key", [waiting]),
    ("stored is share", "the share marks the store, for trigger and erasure: a power cut at the newcomer and the loss of a survivor end the key", [P(half_new, v=v, lost=a) for v, a in REPAIRS]),
    ("own key", "the own key at the own number: in a refresh, a false key in the description and one loss end the key", [P(false_key, i=i) for i in range(3)]),
    ("one description", "one description for a place: the key is lost, by a second one with two keys of the cheater", [P(lists, how="late", harm=lambda K, m, good: K.lost(good))]),
]
again = [P(replayed, how=h, v=v, no=1, frm=f) for v in (None, 0, 1) for h, f in (("run", 0), ("run", 1), ("back", 1))]
tries = [P(lists, how=h) for h in ("copy", "late", "split")] + [P(replayed, how=h, v=v) for h in ("run", "back") for v in (None, 0, 2)] + [P(views, c=c) for c in range(3)]
idle = [(r, t, tries + reads[:4]) for r, t in (
    ("distinct keys", "three distinct keys"), ("signed description", "the description in signed strings"), ("signed run", "the run number in them"),
    ("signed number", "the sender's number in them"), ("signed number, distinct keys", "number and distinct keys together"), ("name run", "description and run number in the name"),
    ("name messages", "the messages in the name"), ("never replaced", "the rule that a stored name stays"), ("carry", "the term under the old pair key"))] + [
    ("key from pk", "reading the key from the store alone", [other_key]), ("own tr", "the hash of the stored key at birth alone, with nobody corrupt or read", [other_key]),
    ("rising", "rising run numbers, on messages of the first join in the second", again), ("run on disk", "the run number on disk, on the same", [P(p, restart=True) for p in again]),
    ("new pair keys", "new pair keys, from a survivor before a repair and the newcomer after it", reads[3:]),
    ("name run, name messages", "both fields of the name, beside the rule on stored names", [same_name]), ("name run, never replaced", "this rule and the first field", [same_name]),
    ("name messages, never replaced", "this rule and the second field", [same_name]),
    ("head piece", "the new piece in the heads alone, on two parts", three(parts)),
    ("pk tr", "the hash of the public key alone, on a false one from a survivor", lower(stranger)), ("head public", "the public values in the heads alone, on the same", lower(stranger)),
    ("own number", "the number of the stored share alone", [swap]), ("by number", "old values taken by their numbers alone", [swap]),
    ("label kind", "labels of their own for pad and MAC key", three(none, edit=one_stream) + each(none) + reads),
    ("head shift", "the seed in the heads alone", three(parts) + each(piece) + [P(false_piece, v=v) for v in range(3)]),
    ("head pair key", "the new pair key in the heads", three(parts) + each(piece) + tries + [P(false_piece, v=v) for v in range(3)]),
    ("list shape", "the tests on the list of machines and on the newcomer's number", [P(shape, how=h) for h in ("twice", "seven")]),
    ("empty goes", "erasing a place with no key and no share", [P(emptied, v=v) for v in range(3)]),
    ("erase kappa", "erasing the string behind a pair key", reads), ("erase mac keys", "erasing MAC keys", reads + then(alone(), shown=False)),
    ("ack name", "description and name in an acknowledgement", [renamed, P(lists, how="late"), P(lists, how="split")]),
]

LOSS = [inside[i][1] for i in range(len(inside)) if "lost" in next(t for _, t, _ in inside[i::-1] if not t.split(": ")[-1].startswith("the same")).split(": ")[-1]]
COUNTED = ("drop waiting", "bar", "bar on disk", "marks add", "cap", "consent names")
fails = []


def shown(rules, plays):
    """The numbers of values of the key that show in the plays that work with these rules dropped."""
    nets = [World(i, rules.split(", ")) for i in range(len(plays))]
    return {n.fixes() for p, n in zip(plays, nets) if p(n)}


def wanted(rows):
    """What the words of each row ask for: all values of the key, one sum, or none. "The same" repeats the row above."""
    out, want = {}, None
    for rules, text, plays in rows:
        gain = text.split(": ")[-1]
        want = want if gain.startswith("the same") else C if gain.startswith("the key") and "lost" not in gain or gain.endswith("key shows") else int(gain.startswith("a sum"))
        out[text] = (want, shown(rules, plays))
    return out


def check(text, ok):
    row = next((gains[t] for t in gains if text.startswith(t + ": ")), None)
    if row:
        text, ok = text + "; values of the key shown: %s of %d" % (" or ".join(map(str, sorted(row[1]))), C), ok and row[1] == {row[0]}
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


print("honest runs %d, runs beside a corrupt place %d; rows inside the budget %d, rows on the limits %d" % (len(honest) - len(lies), len(lies), len(inside), len(limits)))
rows = inside + [(r, "[limit] " + t, p) for r, t, p in limits]
gains = wanted(rows)
controls(check, rows, idle, honest, World)


def premises(rows):
    """For each play that works with the rules of its row dropped: the rules, the words of the row, and whether it stayed within (B) and within (A)."""
    return [(rules, text, n.within(), n.available()) for rules, text, plays in rows for i, p in enumerate(plays) for n in [World(i, rules.split(", "))] if p(n)]


upper, below = premises(inside), premises(limits)
loss = [x for x in upper if x[1] in LOSS]
check("plays of the rows inside the budget that work and stay within (B): %d of %d" % (sum(x[2] for x in upper), len(upper)), all(x[2] for x in upper))
check("plays on loss among them that stay within (A): %d of %d" % (sum(x[3] for x in loss), len(loss)), all(x[3] for x in loss))
check("each play on the limits leaves (B) or (A), or gains a signature, a run or a stall that the theorems count or set aside", all(x[0] in COUNTED or not (x[2] and x[3]) for x in below))
check("control: an honest repair that ends and one later loss stay within (A)", all(not plain_loss(n, v, a) and n.available() for v, a in REPAIRS for n in [World(0)]))
[print("     %s: %s" % ("counted or set aside" if r in COUNTED else "leaves (B)" if not b else "leaves (A)", t)) for t, (r, b) in {x[1]: (x[0], x[2]) for x in below}.items()]
sys.exit(bool(fails))
