"""Tracked Moulin as messages between parties, with the tests of Tables A, B, D, E and F of specs/moulin-tracked.md.

Run:  python3 moulin_tracked_inputs_toy.py   (about four minutes)

Part 1 runs key generation, write, read back, load, a batch and its sessions at full size on a stock key, and OpenSSL verifies the signatures. Part 2 plays lies of
one cheater beside an honest coordinator. Part 3 plays one move for each tested row, which must fail under all rules and work with the test of its row dropped.
Signatures, K-PKE, links, commitments, proofs and the engine are ideal. The engine shows the seed of a party that answers a false sum. Parts 2 and 3 run in a
ring of degree 8 with the real moduli, 12 cells, six attempts, two audited pieces, and three rows where the text has five.
"""
import sys

from _moulin_tracked_inputs_frames import *
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def whole(net, N, T, S):
    K = Group(net, N, T)
    K.born(lambda: K.lead(False))
    V, name = Verifier(net, H(K.desc)), K.data["name"]
    took = V.take(data=K.data, acks=K.acks)
    took = all(Signer(h).load(data=h.store[name]["data"], acks=V.hand(name=name), index=j) for j, h in K.hosts.items()) and took
    l = K.batch(K.lead(False), S)
    out = [l.session(a, MSG) for a in l.live()]
    true = all(isinstance(x, bytes) or x in ("rejected", "no pick", "spoiled") for x in out) and not l.named | l.silent      # too many hints end in response proofs that pass
    return bool(took) and true and same(took["t"], net.L.image(took["rho"], K.s)), sum(isinstance(x, bytes) for x in out), len(out)


for seed, (N, T, S) in enumerate(((3, 2, (1, 3)), (4, 3, (1, 2, 4)), (5, 3, (1, 2, 3, 4, 5)))):
    ok, sigs, n = whole(World(seed, (), FULL), N, T, S)
    check("full size, %d of %d with %d signers: %d attempts gave %d signatures that OpenSSL accepts" % (T, N, len(S), n, sigs), ok and sigs > 0)


def lies(net, kind, n):
    """One value in message n of a cheater is changed. True if no honest party is identified, and a run that fails identifies the cheater or finds it silent."""
    K, g, told = Group(net, 4, 3, {2}), net.rng, []
    def change(m, s):
        if told:      # one lie for each play
            return m
        told.append(n)
        m, spots = wire(m), []
        def walk(x):
            for k, v in (x.items() if isinstance(x, dict) else enumerate(x)):
                walk(v) if isinstance(v, (dict, list)) else spots.append((x, k)) if isinstance(v, (bytes, np.ndarray)) and len(v) else None
        walk(m)
        x, k = spots[g.integers(len(spots))]
        x[k] = g.bytes(len(x[k])) if isinstance(x[k], bytes) else bump(x[k], int(g.integers(x[k].size)), 1, Q if x[k].max() < Q else P)
        return m
    if kind == "key":
        done = K.lie(**{"message_%d" % n: change}).generate(lambda: K.lead(False)) and K.acknowledge()
        return bool(told) and not K.framed(K.last) and (bool(done) or not K.escaped(K.last)), bool(done)
    K.born()
    l = K.lie(**{("message_%d" if kind == "batch" else "round_%d") % n: change}).lead(False)
    done = K.batch(l, (1, 2, 3))
    out = [l.session(a, MSG) for a in l.live() if not l.named | l.silent] if done else []
    fine = bool(done) and all(isinstance(x, bytes) or x in ("rejected", "no pick") for x in out)
    return bool(told) and not K.framed(l) and (fine or not K.escaped(l)), fine


for kind, rounds in (("key", (2, 3, 4, 5, 6, 7, 8, 10, 11)), ("batch", (2, 3, 4, 5, 6, 7, 8, 9, 11, 12)), ("session", (1, 2, 3))):
    got = [lies(World(1000 * n + i), kind, n) for n in rounds for i in range(12)]
    check("%s: %d single lies named no honest party, %d left no failure, and each other one named the cheater or found it silent" % (kind, len(got), sum(f for _, f in got)), all(o for o, _ in got))


def on(f, *how): return [lambda n, a=a: f(n, *a, *how) for a in ((3, 2, {3}), (4, 3, {2, 4}), (4, 3, {3, 4}), (4, 3, {1, 2}))]


check("a cheater whose commitment of the engine opens to nothing or to other secrets is named or silent: 12 plays", all(p(World(i)) for how in ("none", "other", "both") for i, p in enumerate(on(uploads, how))))
KEY, BENT, FRAMED, FREE, FALSE = "the key shows", "a response opens on false values", "an honest party is identified", "a cheater spoils and is not named", "all acknowledge a false t"
SILENT, LOST = "an honest party is silent with no frame dropped", "a key is taken that no honest party loads"
TABLE = [("record", "A, the operator's hash", KEY, on(described, "lower")), ("distinct keys", "A, distinct keys", KEY, on(described, "twice")), ("sizes", "A, T at most N", "a key that no set holds", on(described, "above")),
         ("approval spent", "A, an approval is spent", "a second key", on(described, "again")), ("accepted", "A, an accepted coordinator", "a stranger gets a batch", on(request, "stranger")),
         ("party link", "A, the tag on a reply", FRAMED, on(network, "down")), ("lead link", "A, the tag on a message", FRAMED, on(network, "up")), ("link index", "A, the link reads the index", FRAMED, on(network, "swap")),
         ("own index", "A, the index is formed", FRAMED, on(network, "swap")), ("loaded group", "A, the group name in a request", FRAMED, on(request, "other")),
         ("one link", "A, one link for each index", SILENT, on(links, "second")), ("one link, exit hash", "A and B, one link and the hash of an exit", FRAMED, on(links, "exit")),
         ("frame number", "A, the number of an answer", FRAMED, on(astray, "replay")), ("tag direction", "A, the tag reads the direction", FRAMED, on(frames, "echo")),
         ("link of the listed key", "A, the link key of the listed identity", FRAMED, on(links, "elsewhere")), ("number rises, next reply", "A and B, rising numbers and the order of replies", FRAMED, on(frames, "copy")),
         ("copy keeps number, next reply", "A and B, the number of a copy and the order of replies", FRAMED, on(frames, "again")),
         ("copy keeps number", "A, a copy keeps its number", SILENT, on(frames, "late")), ("both numbers", "A, an exit under either number", SILENT, on(exits, "old")),
         ("gap passes", "A, a gap in numbers passes", "an honest party withholds its audit", on(exits, "gap")), ("own store", "A, the read back reads the own store", LOST, on(lost, "served")),
         ("tests at a write", "A, tests at a write", "an honest party never reads back", on(lost, "planted")), ("replaces nothing", "A, a write replaces nothing", LOST, on(lost, "second")),
         ("load keeps acks", "A, a load keeps acknowledgements", LOST, on(lost, "again")), ("verifier keeps acks", "A, a verifier keeps acknowledgements", LOST, on(lost, "alone")),
         ("all ciphertexts", "A, signatures on the ciphertexts of peers", "a party that lost its store loads from no honest peer", on(lost, "peers")),
         ("lead acks", "A, acknowledgements at the coordinator", SILENT, on(stored, "unacknowledged")), ("lead hands acks", "A, it hands them on", SILENT, on(stored, "withheld")),
         ("lead named group", "A, the group name at the coordinator", SILENT, on(stored, "uncalled")),
         ("named group", "A, the group name at a load", "a batch runs on a key that the application did not name", on(stored, "second")),
         ("set size", "A, at least T signers", BENT, on(request, "short")), ("rising", "A, each signer once", BENT, on(request, "repeat")), ("parameter set", "A, parameters are formed", BENT, on(request, "wide")),
         ("form name", "A, a party forms the group name", BENT, on(stored, "load")), ("all ciphertexts, mac", "A, signatures and MAC at a read back", BENT, on(stored, "back")),
         ("acks", "A, acknowledgements at a load", "a new verifier takes the key from no honest store", on(stored, "planted")),
         ("acks, named group", "A, acknowledgements and the group name at a load", "a batch runs on a key that a party has not read", on(stored, "unread")),
         ("lead forms name", "A, the coordinator forms the name", FRAMED, on(stored, "judge")),
         ("verifier record", "A, the record of a verifier", "it takes a key of cheaters", on(stored, "weaker")), ("verifier name", "A, a verifier forms the name", "it takes a false key", on(stored, "name")),
         ("verifier acks", "A, acknowledgements at a verifier", "it takes a false key", on(stored, "none")), ("distinct signers", "A, all N sign", "it takes a false key", on(stored, "one")),
         ("form", "B, the layout of an entry", BENT, on(keygen, "degree")), ("own entry", "B, the own entry", BENT, on(batch, "entry")), ("part digest", "B, digests of keys and ciphertexts", KEY, on(middle)),
         ("coin hash", "B, hashes of coin shares", "a cheater sets a byte of the coin", on(batch, "coin")),
         ("joint rows", "B, rows come after what they test", BENT, on(batch, "early") + on(keygen, "early")), ("rows read values", "B, a hash for rows reads the values", FALSE, on(keygen, "kernel")),
         ("opening range", "B, the range of an opening", FALSE + ", or " + BENT, on(keygen, "long") + on(batch, "long")), ("adds itself", "B, a party adds listed values", FALSE + ", or " + BENT, on(keygen, "adds") + on(batch, "adds")),
         ("exit ends", "B, no commit after an exit", KEY, on(opened, "before")), ("no exit after commit", "B, no exit after a commit", KEY, on(opened, "after")),
         ("silent stop", "B, a stop of its own is silent", FRAMED, on(links, "halt")), ("lead parts", "B, the form of parts for a peer at the coordinator", "a cheater is only silent", on(quiet, "form")),
         ("lead digests", "B, their digests at the coordinator", "a cheater is only silent", on(quiet, "digest")),
         ("lead ranges", "B, ranges at the coordinator", FREE, on(unnamed, "range")), ("exit number", "B, the number in an exit", FREE, on(unnamed, "number")), ("exit late", "B, a late exit is dropped", FREE, on(late)),
         ("exit hash", "B, the hash of an exit", "a maker of pieces from a second seed is not named", on(dodge, "second")[1:]),
         ("verdict", "C, the check of the engine", KEY + ", or a key outside the caps", on(batch, "probe") + on(keygen, "bits")), ("products checked", "C, products for the verdict are checked", BENT, on(batch, "product")),
         ("engine proof", "C, the proof of the engine", KEY, on(batch, "unproved")), ("engine values", "C, its claim on listed values", KEY, on(batch, "fitted")),
         ("test bits", "D, both bits are 1", "a key outside the caps", on(keygen, "failed")), ("sum range, reduce once", "D, a dealt sum", "the verdict follows a hidden pad", on(wrap)),
         ("pad ends", "D, pads name their ends", KEY, on(ends)), ("degree", "D, T coefficients", BENT, on(keygen, "degree")), ("dealer proof", "D, the proof of a dealer", BENT, on(keygen, "zero")),
         ("value at zero", "D, its value at 0", BENT, on(keygen, "zero")), ("both fields", "D, its tie of the fields", "the shares modulo q are false", on(keygen, "field")), ("mask range", "D, its range", FALSE, on(keygen, "wide") + on(keygen, "below")),
         ("five forms of a dealing", "D, its five forms", BENT, on(keygen, "five")), ("receiver proof", "D, the proof of a receiver", BENT, on(keygen, "one")), ("one point", "D, its one point", BENT, on(keygen, "one")),
         ("rows on a point", "D, its rows", BENT, on(keygen, "rows")), ("on polynomial", "D, points lie on the polynomial", BENT, on(keygen, "point")), ("five sum", "D and E, five forms sum to the opened rows", BENT, on(keygen, "sum") + on(batch, "sum")),
         ("rho hash", "D, shares for rho", "a cheater sets a byte of rho", on(keygen, "rho")), ("proof of image", "D, the proof of an image", FALSE, on(keygen, "image")), ("image proof", "D, its claim", FALSE, on(keygen, "image")),
         ("lead stored", "D, the signature of step 7 at the coordinator", FREE, on(unnamed, "stored")), ("struck off", "E, an audited piece never serves", KEY, on(shown, "piece")),
         ("labels differ, verdict", "E, labels differ, once the engine is not checked", BENT, on(zero_copy)), ("check hash", "E, hashes of check values", BENT, on(batch, "rush")), ("check sum", "E, check values sum to zero", BENT, on(batch, "total")),
         ("tag sum", "E, the private check on tags", FRAMED, on(blame, "offset")), ("own row stays", "E, the own row on tags stays", "a rejected response opens", on(shown, "sent")),
         ("mask digest", "E, the digest of the masks", BENT, on(batch, "digest")), ("proof of key step", "E, the proof of the key step", BENT, on(batch, "step")), ("key step", "E, its claim", BENT, on(batch, "step")),
         ("five forms in the key step", "E, its five forms", BENT, on(batch, "five")), ("loaded commitment", "E, its commitment comes from the load", BENT, on(batch, "key")),
         ("audit", "E, the audit", FREE, on(blame, "audit")), ("audit from an exit", "E, the audit from an exit", "a maker of false pieces is not named", on(dodge, "changed")[1:]),
         ("piece digest", "E, the digest of a piece", FREE, on(blame, "swap")), ("stage", "F, stages", KEY, on(shown, "again")),
         ("approved", "F, the approval", "a signature on another message", on(steer, "message")), ("approval names group", "F, it names the group", "the same", on(request, "approval")),
         ("message of the request", "F, the message is that of the request", FRAMED, on(astray, "handed")), ("form mu", "F, mu is formed", "a signature on another message", on(steer, "mu")),
         ("seed hash", "F, hashes of pad seeds", "a cheater sets a byte of the challenge", on(steer, "seed")), ("kept d", "F, d comes from memory", "the coordinator sets w", on(steer, "d")),
         ("form challenge", "F, the challenge is formed", "the coordinator sets c", on(steer, "pick")), ("accept label, own response", "F, the accept label and the own response", "a rejected response shows", on(shown, "asked")),
         ("stage values", "F, a statement holds values of the stage", "a rejected response opens", on(shown, "totals")), ("no own tag rows", "F, and no own row on tags", "a rejected response opens", on(shown, "proved")),
         ("lead seed hash", "F, pad seeds at the coordinator", FREE, on(blame, "seed")), ("lead form", "F, the form of round 2 at the coordinator", FREE, on(blame, "end")),
         ("judge digests", "F, digests at the judge", FRAMED, on(blame, "digests")), ("judge forms", "F, the judge forms the statement", FRAMED, on(blame, "forms")),
         ("proof of labels", "F, the claim on labels", FRAMED, on(blame, "labels")), ("rows on f", "F, on rows of tagged values", FRAMED, on(blame, "f")), ("rows on tags", "F, on rows of tags", FRAMED, on(blame, "tags")),
         ("proof of round 2", "F, on the values of round 2", FREE, on(blame, "v")), ("six rows", "F, on six rows", FREE, on(blame, "six")), ("check values", "F, on check values", FREE, on(blame, "check")),
         ("piece fits", "F, the piece fits its rows", FREE, on(blame, "fits")), ("proof of the response", "F, the claim on the response", FREE, on(blame, "z"))]
IDLE = [("number rises", on(frames, "copy")), ("next reply", on(frames, "copy") + on(frames, "again")), ("names lead", on(request, "relay")), ("mac", on(stored, "back")),
        ("opens", on(stored, "point")), ("ranges", on(steer, "range")), ("sum digest", on(batch, "split")), ("first signed, commit signed, once signed", on(stand_in)[1:]),
        ("sum range", on(wrap)), ("reduce once", on(wrap)), ("bits", on(batch, "bits")),
        ("labels differ", on(zero_copy)), ("lead labels", on(blame, "equal")), ("view in labels", on(steer, "split")), ("accept label", on(shown, "asked")), ("own response", on(shown, "asked"))]
controls(check, [(r, a + ": " + b, p) for r, a, b, p in TABLE], [(r, r, p) for r, p in IDLE], [lambda n, a=a: whole(n, *a)[0] for a in ((3, 2, (1, 3)), (4, 3, (1, 2, 4)), (4, 2, (1, 2, 3, 4)))], World)
print("%d rows with a play, %d with none found" % (len(TABLE), len(IDLE)))
sys.exit(1 if bad else 0)
