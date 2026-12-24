"""Robust Frazil for large groups (proofs/tables-large-robust.md) as messages between parties, with the tests of Tables A to F.

Run:  python3 tables_robust_inputs.py   (about four minutes)

Holders, the coordinator and a judge read messages and their own state only. Hashes, signatures, runs of pair keys and the dealer of the key are ideal.
Honest runs sign at full size for a stock verifier, on ideal tables, kits and checks. The plays of Table 2 run among seven holders with two corrupt, and two of them at full size.
The others run on forms over a small field, where the span of the view decides what shows, with an ideal first check and an ideal verifier. There "the key" is one or more
sums on its values, a play names the verdict of its kit, and the two plays on a guess of P are handed a right and a wrong one.
"""
import sys

from _robust_inputs_noise import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def P(fn, *a, **k):
    """Two runs of a play. It fails if it needs a value that is not in the view."""
    def run(net):
        try:
            return fn(net, *a, **k)
        except Refused:
            return False
    return [run, run]


def full(N, count, out=0, lie=None, cheats=()):
    net = World(N + out)
    A = Full(net, N, 3)
    g = Lead(net, A, dict(N=N, f=A.f, T=A.T, kinds=KINDS, dealer=None), cheats)
    g.late = set(range(1, out + 1))
    for c in cheats:
        g.P[c].lie = lambda st, j, x, ctx: lie(g, st, j, x, ctx) if x is not None else x
    ok = g.records() and sum(bool(g.sign(b"message %d" % i, most=40)) for i in range(count))
    return ok, g


print("1. Full size: signatures that OpenSSL's verifier accepts")
for N, out, count in ((4, 0, 6), (4, 1, 4), (7, 0, 8), (7, 2, 4), (13, 0, 4), (13, 4, 4), (25, 0, 2)):
    ok, g = full(N, count, out)
    check("%d holders, %d left out: %d of %d, with no event" % (N, out, ok, count), ok == count and not g.events)
flip = lambda x, j=1: [x[0] ^ np.eye(len(x[0]), dtype=x[0].dtype)[j]] + x[1:]
by = lambda step_, field, fn: at(step_, lambda g, j, x, c: dict(x, **{field: fn(x[field], j)}))
for what, lie in (("spare bits in a term of the coin", at("list", lambda g, j, x, c: flip(x, -1))), ("a false term of the coin", at("list", lambda g, j, x, c: flip(x, j))), ("none on a coin with a pick", at("number", lambda g, j, x, c: "none")), ("a false point in the wrap", put("number", "wrap", flip)),
                  ("false terms in Release", by("release", "sums", lambda x, j: [flip(y, j) for y in x])), ("a false refusal", by("release", "refusal", flip)), ("a false point of the response", put("release", "lock", lambda x: [(x[0] + 1) % 8380417])),
                  ("silence at Release", at("release", lambda g, j, x, c: None)), ("a false string", put("passed", "s1", lambda x: b"s")), ("a false root", put("noted", "root", lambda x: b"r"))):
    ok, g = full(7, 6, 0, lie, (1, 2))
    check("seven holders, two lie with %s: %d of 6, named %s, late %s" % (what, ok, sorted(g.named), sorted(g.late)), ok == 6 and g.sound() and g.named | g.late)


def calm(N, f, T, kz, out):
    def run(net):
        g = honest(net, who=(), N=N, f=f, T=T, kz=kz, none=40)
        g.late = set(range(1, out + 1))
        return all(g.sign(b"m%d" % i, most=40) for i in range(3)) and not g.events and not net.fixes()
    return run


def kinds(net):
    g = honest(net, who=(), late=[7])
    out = [g.prepare(k, L=list(range(1, 7))) for k in ("turns", "named turns")] + [g.prepare("named repair", R=[7]), g.prepare("gen")]
    v = g.view(g.item("attempt"), g.item("kit", 1), g.good, b"m", turns=g.prepare("named turns")["turned"][7])
    g.run(v)
    return all(isinstance(x, dict) for x in out) and (v.get("sig") or not v["pick"]) and not net.fixes()


def made_with(net, lie, who):
    """Key generation beside false MACs toward one holder: only cheaters are named, nobody stores before, and the others then make a key."""
    g = honest(net, lie, who=who)
    while isinstance(c := g.prepare("gen"), Event):
        if not c.who or any(g.P[j].out for j in g.good):
            return False
    return g.named == set(who) and not g.late and all(g.P[j].out for j in g.good)


def turned_with(net, lie, who):
    """Turns with names beside false points or MACs after the lock: only cheaters are named, and the others then make turns."""
    g = honest(net, lie, who=who)
    while isinstance(c := g.prepare("named turns"), Event):
        if not c.who:
            return False
    return g.named == set(who) and not g.late and not net.fixes()


def caught(lie, bits=(1,), **k):
    def run(net):
        g = honest(net, lie, **k)
        return g.sign(b"m", bits, 30) and g.sound() and g.named | g.late and not net.fixes()
    return run


LIES = [put(st, fd, plus) for st, fd in (("dealt", "terms"), ("placed", "terms"), ("noted", "blind"), ("noted", "mu"), ("blinded", "point"), ("take_e", "terms"), ("take_eu", "terms"), ("take_b", "point"), ("number", "wrap"), ("release", "lock"))]
LIES += [put(st, "macs", lambda m: dict.fromkeys(m, bytes(32))) for st in ("join", "blinded", "take_b")] + [at(st, lambda g, j, x, c: None) for st in ("join", "noted", "passed", "ready", "list", "number", "release")]
LIES += [at("list", lambda g, j, x, c: plus(x)), at("diff", lambda g, j, x, c: plus(x, j)), at("number", lambda g, j, x, c: "none"), put("release", "sums", lambda x: [plus(y) for y in x]), at("noted", reform("noise")), at("noted", reform("noise", [1])), at("noted", reform("eta"))]
HONEST = [calm(4, 1, 3, 1, 0), calm(4, 1, 3, 1, 1), calm(7, 2, 5, 2, 0), calm(7, 2, 5, 2, 2), kinds] + [caught(x, who=w) for x in LIES for w in ((1,), (1, 2))] + [caught(put("release", "refusal", plus), (0,))]
HONEST += [caught(x, bend=toward(u, 5, p)) for x in (None, at("g1", false_mark)) for u, p in (("a", 0), ("x", 0), ("term", 0), ("mac", 0), ("step", 1), ("step", 2), ("step", 3))] + [lambda net, k=k: certified(net, k) for k in ("gate", "replay", "point")]
HONEST += [lambda net, k=k, w=w: made_with(net, put(k, "macs", lambda m: {**m, 5: bytes(32)}), w) for k in ("join", "blinded") for w in ((1,), (1, 2))]
HONEST += [lambda net, x=x, w=w: turned_with(net, x, w) for x in (at("diff", lambda g, j, x, c: plus(x, j)), put("take_e", "point", plus), put("take_e", "macs", lambda m: {**m, 5: bytes(32)})) for w in ((1,), (1, 2))]

plain_run = lambda net: ends(g := group(net), g.start())
NEVER, WHOLE, NONCE = "a listed item is never freed", "all of s_1 shows at full size, on one slot", "the nonce of a released attempt shows"
KEY, RESP, GAP, FALSE, BLAME = "the key shows", "a refused response shows", "T'(c) - T'(c') shows", "all take a false value", "an honest holder is named or late, or a lie ends with no event"
ROWS_ = [
    ("no other field, memory takes named fields", "a signature with no approval", P(smuggled)), ("no other field, memory takes named fields", BLAME, P(judged, "replay", "shown")),
    ("request on the link", BLAME, P(intruder, "open")), ("request on the link", BLAME, P(intruder, "spend")), ("request on the link", BLAME, P(intruder, "number")),
    ("off the link nothing changes", BLAME, P(intruder, "number")), ("off the link nothing changes", BLAME, P(intruder, "open")),
    ("more than 3f, T under Q", GAP, P(views, "six")), ("signer sets meet", KEY, P(sets_apart)),
    ("claims from the caller, own claim", KEY, P(listed, "all")), ("claims from the caller, hashes in the name", KEY, P(listed, "others")),
    ("named dealer, dealer in the name", "a key of an honest pair shows", P(dealer, "first")), ("named dealer, dealer in the name, one run a name", KEY, P(dealer, "after")),
    ("run in the string", KEY, P(gate, "run")), ("label in a mark", KEY, P(gate, "label")), ("peer in a mark", KEY, P(gate, "peer")), ("lower number first", KEY, P(gate, "true")),
    ("listed key", KEY, P(gate, "stranger")), ("signature at the gate", KEY, P(gate, "unsigned")), ("other mark", KEY, P(gate, "true")),
    ("complaint after a stop", FALSE, P(forged, "keys")), ("no complaint under shut", "one holder stores false turns", P(shut, "complain")), ("memory only", KEY, P(restarted)),
    ("own salt", KEY, P(twice)), ("admitted runs", KEY, P(foreign, "batch")), ("admitted runs", RESP, P(foreign, "list")), ("admitted for this key", KEY, P(foreign, "other key")), ("preparers, members are holders", KEY, P(strangers)), ("no lasting wire", KEY, P(loaded)),
    ("part in the label", KEY, P(opened)), ("rid in the label", KEY, P(opened, True)), ("attempt in a noise key", KEY, P(plain_run)), ("attempt in a noise key", WHOLE, P(noise_key)), ("attempt in a label", WHOLE, P(term_label)), ("direction of a MAC", KEY, P(reflected)),
    ("order", KEY, P(redealt)), ("sum of MACs", FALSE, P(forged, "bent")), ("points of a list", FALSE, P(forged, "long")), ("value of a list", FALSE, P(forged, "true")), ("own point in a list", FALSE, P(beside)), ("stopped, one pass", FALSE, P(forged, "stop")),
    ("own note", KEY, P(apart, "notes")), ("K inside the batch", KEY, P(chosen, "outside")), ("one K", KEY, P(swapped)), ("K in the chain", KEY, P(split)),
    ("no lock after an opening", KEY, P(apart, "opened")), ("first lock erases, no locked part opens", KEY, P(opened)), ("set after the lock", KEY, P(apart, "unlocked")), ("all first strings", KEY, P(apart, "strings")), ("set once, " + NEVER, GAP, P(again, "set")),
    ("points once set", KEY, P(apart, "strings")), ("kid of the batch", "the difference of two keys shows", P(other_key)), ("run once set", KEY, P(apart, "run")), ("one e", NONCE, P(more_e)), ("panel formed", NONCE, P(panels)),
    ("one e_u", FALSE, P(false_run, "twice")), ("weights after the replies", FALSE, P(false_run, "kernel")), ("row of e", FALSE, P(false_run, "e")), ("row of e_u", FALSE, P(false_run, "e_u")), ("list after the reply", FALSE, P(false_run, "list")),
    ("length of e*", FALSE, P(empty, "e*")), ("length of e'*", FALSE, P(empty, "e'*")),
    ("second lock erases, no locked part opens", KEY, P(again, "passed2")), ("all second strings", KEY, P(early, "strings")), ("first strings kept", KEY, P(early, "given")), ("one w, " + NEVER, KEY, P(again, "w")),
    ("one w", "a response opens on a challenge that the coordinator picks", P(split_coin, True)), ("one w", BLAME, P(blamed_w)),
    ("no opening under shut", KEY, P(shut, "open")), ("spent is final, ready once, one w", KEY, P(again, "spent")),
    ("approval", "a signature with no approval", P(unapproved)), ("free items", KEY, P(listed_twice)), ("kid of items", "a response opens on a test for another key", P(other_kid)), ("form of the coin", "a response opens on a challenge that the coordinator picks", P(split_coin)),
    ("size of S", GAP, P(small_sets, "three")), ("signers prepared, members are holders", GAP, P(small_sets, "strangers")),
    ("Number once", GAP, P(other_coin, True)), ("no step after a burn", RESP, P(late_burn, "burn first")), ("burnt stays burnt", RESP, P(relisted, "same")), ("spend ends the list, no step after a burn", RESP, P(late_burn, "spent")), ("role from memory", RESP, P(late_burn, "members")),
    ("a false vote drops alone", BLAME, P(lists, both(at("list", lambda g, j, x, c: plus(x)), at("d_1", lambda g, j, x, c: dict.fromkeys(x, b"v"))))),
    ("quorum in (E2)", "a bit of another cell shows", P(other_cell, "E2")), ("vote after E2", "a bit of another cell shows", P(other_cell, "E3")),
    ("shown key", "the test tells a right guess from a wrong one", P(oracle, "signer")), ("size of P", RESP, P(false_number, "long")), ("own point in Release", RESP, P(false_number, "all")), ("P in d3", RESP, P(false_number, "each")), ("refusal apart", RESP, P(stage3, "E2")),
    ("d_a from memory", KEY, P(long_release, "d_a")), ("c from the hash", KEY, P(long_release, "c")),
    ("distinct voters", RESP, P(late_burn, "repeat")), ("voters are preparers, members are holders", RESP, P(late_burn, "stranger")), ("direction of a vote", RESP, P(late_burn, "mirror")), ("word of a vote", RESP, P(long_release, "word")), ("a burn names the view", GAP, P(views, "all")),
    ("one burn", GAP, P(views, "twice")), ("items of this list", RESP, P(late_burn, "other list")), ("burn before Release", RESP, P(late_burn, "members")), ("own digest of a signer", GAP, P(other_coin)),
    ("own burn, own vote if cast", RESP, P(late_burn, "unburnt")), ("first quorum", RESP, P(relisted, "others")), ("votes before the test", "the test tells a right guess from a wrong one", P(oracle, "witness")), ("own point in (E1)", RESP, P(bent, 0)),
    ("size of B", RESP, P(stage3, "long")), ("own point on B", RESP, P(stage3, "bent")), ("B holds 1", RESP, P(stage3, "true")), ("size of the second quorum", RESP, P(stage3, "bent")), ("second quorum, own vote", RESP, P(stage3, "none")),
    ("showing", RESP, P(long_release, "unshown")), ("votes in (Z2)", KEY, P(long_release, "no list")), ("d3 in the votes of (Z1)", KEY, P(long_release, "coin")),
    ("equal entries", BLAME, P(own_print)), ("keys for claims against the run", BLAME, P(claims, "key")), ("none is an answer", BLAME, P(true_none)),
    ("a complaint before late", BLAME, P(batch, put("join", "macs", lambda m: dict.fromkeys(m, bytes(32))))), ("sender from the link", BLAME, P(batch, at("passed", lambda g, j, x, c: dict(sender=3, body=dict(x, s1=b"s"), own=x)))),
    ("form of an answer", BLAME, P(lists, at("list", lambda g, j, x, c: []))), ("a last list is tested", BLAME, P(batch, at("blinded", moved))), ("list on mu", "false points of the mask pass, within eight tries", P(bad_mu)), ("K after the roots", "false noise spoils twelve lists with no event", P(unaudited)),
    ("gate before a name", BLAME, P(batch, whine)), ("strings against notes", BLAME, P(batch, put("passed", "s1", lambda x: b"s"))),
    ("audit points fit", "a false point passes the audit", P(audited, "x")), ("keys against n_j", "a noise key that was picked late passes", P(audited, "eta")), ("leaf against the root", "false noise passes", P(audited, "noise")),
    ("round 1 before a view", BLAME, P(audited, "x", True)),
    ("nobody is asked under shut", BLAME, P(closed, put("join", "macs", lambda m: {**m, 5: bytes(32)}))), ("nobody is asked under shut", BLAME, P(closed, put("blinded", "point", plus))),
    ("both ends", BLAME, P(lists, None, bend=toward("step", 5, 1), none=256)), ("both ends", BLAME, P(batch, bend=toward("x", 7))), ("signed mark", BLAME, P(batch, both(at("g1", lambda *a: false_mark(*a, False)), at("g2", lambda *a: None)), toward("x", 7))), ("mark of the shown subkey", BLAME, P(batch, bend=toward("x", 7))),
    ("print of a shown key", BLAME, P(batch, both(at("g1", false_mark), at("g2", lambda *a: b"k")), toward("x", 7))),
    ("Q points", BLAME, P(lists, both(at("list", lambda g, j, x, c: plus(x)), at("d_2", concert("coin", [3]))), who=(1, 2))), ("points of round 1", BLAME, P(lambda net: batch(net, first_only("diff", plus)))),
    ("Commit opens its leaf", BLAME, P(batch, at("ready", lambda g, j, x, c: {a: (y[0], plus(y[1])) for a, y in x.items()}))), ("points of the number fit", BLAME, P(lists, put("number", "wrap", plus))), ("tags in Number", BLAME, P(lists, at("number", fitted), who=(1, 2))),
    ("the last sum", BLAME, P(lists, put("release", "sums", lambda x: [plus(y) for y in x]))), ("stream of the link", BLAME, P(lists, at("release", rush), who=(2,))), ("replay of a list", BLAME, P(lists, at("list", lambda g, j, x, c: plus(x)))),
    ("names off all candidates", BLAME, P(lists, at("release", concert("lock", [3, 4, 6])), who=(1, 2))), ("no name without a candidate", "an honest holder is named", P(no_candidate)),
    ("view formed", BLAME, P(judged, "replay", "hash")), ("root formed", BLAME, P(judged, "point", "root")), ("steps on single wires, step at the judge", BLAME, P(judged, "point", "Z")),
    ("run of the judge, key of a signer", BLAME, P(judged, "point", "run")), ("signer is a holder, members are holders", BLAME, P(judged, "point", "strangers")), ("key of a signer", BLAME, P(judged, "gate", "vk")), ("signature in a certificate", BLAME, P(judged, "gate", "unsigned")),
    ("print of the named end", BLAME, P(judged, "gate", "print")), ("key meets the print", BLAME, P(judged, "gate", "key")), ("peer formed by the judge", BLAME, P(judged, "gate", "peer")), ("false mark", BLAME, P(judged, "gate", "true")),
    ("one run in a gate", BLAME, P(judged, "gate", "run")), ("kid of the judge", BLAME, P(judged, "replay", "kid")),
    ("program of the judge", BLAME, P(judged, "replay", "program")), ("public key of the judge", BLAME, P(judged, "replay", "pk")), ("silence names nobody", BLAME, P(judged, "replay", "missing")),
    ("count of signers", BLAME, P(judged, "point", "few")), ("distinct signers", BLAME, P(judged, "point", "repeat")), ("degree of the judge", BLAME, P(judged, "point", "degree")), ("one step and digest", BLAME, P(judged, "point", "digest")),
    ("one wire", BLAME, P(judged, "point", "wire")), ("points fit", BLAME, P(judged, "point", "unfit")),
    ("all first strings", "a key that the cheaters know is stored", P(made, "strings")), ("set after the lock, the store erases", "a key that the cheaters know is stored", P(made, "unlocked")),
    ("no lock after an opening", "a key that the cheaters know is stored", P(made, "dead")), ("the string stays", "a key that the cheaters know is stored", P(made, "string")), ("key out at the store", "a key that the cheaters know is handed out", P(made, "out")),
    ("one pass, first lock erases, no locked part opens", "a stored key shows", P(whined)), ("first lock erases, no locked part opens", "a stored key shows", P(whined, "open")),
    ("points once set", KEY, P(named_kind, "named turns", "early") + P(named_kind, "named repair", "early")), ("value of a list", FALSE, P(named_kind, "named turns", "false")),
]
TABLE = [(r, "%s: %s" % (r, t), p) for r, t, p in ROWS_]
IDLE = [(r, r, p) for r, p in (
    ("more than 3f", P(views, "six")), ("T under Q", P(views, "six")), ("claims from the caller", P(listed, "all") + P(listed, "others")), ("own claim", P(listed, "all")), ("hashes in the name", P(listed, "others")),
    ("no other field", P(smuggled) + P(judged, "replay", "shown")), ("memory takes named fields", P(smuggled) + P(judged, "replay", "shown")),
    ("named dealer", P(dealer, "first")), ("dealer in the name", P(dealer, "first") + P(dealer, "first", "own")), ("named dealer, dealer in the name", P(dealer, "after")), ("named dealer, one run a name", P(dealer, "after")), ("dealer in the name, one run a name", P(dealer, "after") + P(dealer, "after", "own")),
    ("first lock erases", P(opened) + P(whined, "open")), ("second lock erases", P(again, "passed2")), ("no locked part opens", P(opened) + P(again, "passed2") + P(whined, "open")),
    ("distinct claims", P(copied)), ("distinct claims, signer in the string", P(copied)), ("stored run", P(odd, "run")), ("peer", P(odd, "peer")), ("label form", P(odd, "label")), ("kind", P(barred)),
    ("members are holders", P(strangers) + P(small_sets, "strangers") + P(late_burn, "stranger") + P(judged, "point", "strangers")), ("preparers", P(strangers)), ("signers prepared", P(small_sets, "strangers")), ("voters are preparers", P(late_burn, "stranger")),
    ("set once", P(again, "set")), (NEVER, P(again, "set") + P(again, "w") + P(again, "ready")), ("ready once", P(again, "ready")), ("ready once, " + NEVER, P(again, "ready")), ("spend ends the list", P(late_burn, "spent")), ("no step after a burn", P(late_burn, "spent")),
    ("own burn", P(late_burn, "unburnt")), ("own vote if cast", P(late_burn, "unburnt")), ("signer is a holder", P(judged, "point", "strangers")), ("kid in a leaf", P(judged, "point", "kid")),
    ("stopped", P(forged, "stop")), ("one pass", P(forged, "stop") + P(again, "passed") + P(whined)), ("one second pass", P(again, "passed2")), 
    ("other forms", [p for how in ("program", "e", "e_u", "no e_u") for p in P(short, how)] + [p for how in ("P", "B", "view") for p in P(odd_rows, how)]),
    ("count of notes", P(chosen, "notes")), ("K rises", P(chosen, "twice")), ("ready after the lock", P(early, "own")),
    ("kinds of items", P(other_kind, "attempt") + P(other_kind, "kit")), ("voters are members", P(outside_votes)), ("one vote", P(stage3, "twice")), ("own vote", P(stage3, "none")),
    ("showing after Release", P(long_release, "unreleased")), ("votes toward witnesses", P(long_release, "members")), ("free or burnt on d3", P(long_release, "listed")), ("(Z2) spends", P(long_release, "twice")),
    ("signed prints", P(claims, "unsigned")), ("view after an opening", P(judged, "replay", "closed")),
    ("steps on single wires", P(judged, "point", "Z")), ("step at the judge", P(judged, "point", "Z")), ("run of the judge", P(judged, "point", "run")), ("two ends", P(judged, "gate", "self")),
    ("second quorum", P(stage3, "none")), ("key of a signer", P(judged, "point", "run")),
    ("a key for each peer", P(judged, "replay", "keys")), ("store once set", P(named_kind, "named repair", "store")))]
IDLE += [(r, r + ", by a complaint after a key is stored", P(whined)) for r in ("one pass, first lock erases", "one pass, no locked part opens", "first lock erases, no locked part opens")]
IDLE += [(r, r + ", by an opening after the own store", P(made, "unlocked")) for r in ("set after the lock", "the store erases")]
IDLE += [("one w", "one w, by a second list", P(again, "w"))]
IDLE += [(r, r + ", by a list after a spend", P(again, "spent")) for r in ("spent is final", "spent is final, ready once", "spent is final, one w", "ready once, one w")]
IDLE += [("K in the chain", "K in the chain, at the other holders and panels", [lambda net, h=h, i=i: split(net, h, i) for h in range(3, 8) for i in range(1, 8) if (h, i) != (7, 5)])]
IDLE += [(r, r + ", for the key", P(fn)) for r, fn in (("one e", lambda net: more_e(net) and net.fixes()), ("panel formed", lambda net: panels(net) and net.fixes()))]
only = sys.argv[1:]
print("2. Small model, unless a line says full size: runs beside an honest coordinator, then each move with its rules dropped and under all rules")
controls(check, [x for x in TABLE if not only or x[0] in only], [x for x in IDLE if not only or x[0] in only], HONEST * (not only), World)
print("rows with a play: %d, on %d rules; rows with no play found: %d" % (len(TABLE), len({r for x in TABLE for r in x[0].split(", ")}), len(IDLE)))
sys.exit(1 if bad else 0)
