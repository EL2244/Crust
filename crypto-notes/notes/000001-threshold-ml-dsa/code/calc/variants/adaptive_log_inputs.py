"""Gyre under adaptive corruption (proofs/adaptive-gyre.md, sections 2 and 3): parties that take messages, and plays for some rows of Tables A to C.

Run:  python3 adaptive_log_inputs.py   (about three minutes)

Table A: members of a batch with a coordinator. Table B: the ends of a link, beside a simulator that must explain recorded frames at a fall. Table C: the lasting dealing.
Hashes, KEM and signatures are ideal. So are dealing and extraction in Table A, and the holds of DEAL and FIX and the circuits in Table C. No signature is made. Cheaters are fixed at the start, and only an end of a link falls during a play.
A play reads messages and the state of corrupt parties. It wins by the outcome that its row names: T echoes, roots of opened squares, a frame, two ciphertexts, a test that the simulator fails, a sum on the key, a false key, a stall or a false finding.
"""
import sys

from _adaptive_log_links import *
from _adaptive_log_plays import *


def batch(n, T, f, M, bad, chords=False, keys=None, key=b"key"):
    n.approved = getattr(n, "approved", set())
    sks = keys or {j: n.pair("sig") for j in range(1, M + 1)}
    rec = dict(keys={j: k[1] for j, k in sks.items()}, T=T, f=f, label=n.rng.bytes(8), chords=chords)
    co = [[int(x) for x in n.rng.integers(1, PRIME, size=f + 1)] for _ in range(3)]
    pair = {e: n.rng.bytes(32) for e in combinations(sks, 2)}
    return {j: Member(n, j, sks[j][0], rec, key, list(sks), [at(c, j) for c in co], {l: pair[tuple(sorted((j, l)))] for l in sks if l != j}, j in bad) for j in sks}, sks, [c[0] for c in co]


def stripped(n, T, f, M, bad, asks, chords=False, rules=None):
    """The coordinator sends these requests. The squares open under a true group in any case."""
    B, _, truth = batch(n, T, f, M, bad, chords)
    seen, c = [], B[min(bad)]
    for p in B.values():
        p.rules = rules or {}
    for active, block in asks:
        group = [active[(block + k) % len(active)] for k in range(2 * f + 1)]
        for h in set(group) - bad:
            for v, x in enumerate(B[h].parts(active=active, block=block) or ()):
                E = [(1 if h < l else -1, l) for l in c.edges(h, active, group)]
                known = sum(g * B[l].pad(h, l, group, block)[v] for g, l in E if l in bad)
                seen.append(({(v, tuple(sorted(group)), min(h, l), max(h, l), None if "rule in label" in n.drop else c.rules.get(h)): g for g, l in E if l not in bad}, {(v, h): lag(set(group), 0, h)}, (x - known) % PRIME))
    return roots(seen, {v: {j: B[j].pts[v] for j in bad} for v in range(3)}, {v: x * x % PRIME for v, x in enumerate(truth)}) == dict(enumerate(truth))


def lists(M, f, block): return [(list(S), block) for k in range(2 * f + 1, M + 1) for S in combinations(range(1, M + 1), k)]
def members(n): return stripped(n, 7, 3, 10, {1, 2, 4}, [([1, 2, 3, 4, 6, 7, 8], 0)])
def thin(n): return stripped(n, 7, 3, 10, {2, 4, 9}, [([1, 2, 3, 4, 5, 6, 9], 0)])
def turned(n): return stripped(n, 5, 2, 7, {2, 6}, lists(7, 2, 5), True)
def ordered(n): return stripped(n, 7, 3, 10, {1, 2, 4}, [(o, 0) for o in ([1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 6, 5, 7], [5, 2, 3, 4, 6, 1, 7])])
def rules(n): return stripped(n, 7, 3, 8, {2, 3, 7}, [([1, 2, 3, 4, 5, 6, 7], 0)], rules={6: (0, 1, 5, 2, 6, 3, 4)})
def short(n): return stripped(n, 5, 2, 7, {1, 2}, [([1, 2, 3], 0)])


def forged(n, how, T=3, f=1, M=4):
    """T members echo a message that fewer than T parties of the record approved or lost. A seed holds one name, so in key the record has 2T - f parties, and the honest holders of a second key approve and do not echo."""
    bad, M = set(range(1, f + 1)), 2 * T - f if how == "key" else M
    B, sks, _ = batch(n, T, f, M, bad)
    good, m, more = [j for j in B if j not in bad], b"m", {}
    A = [(c, B[c].approve(m=m)) for c in sorted(bad)]
    if how in ("word", "no word"):
        A = None
        [B[j].word(m=m) for j in good[:T - f] if how == "word"]
    if how == "again":
        A = (A * T)[:T]
    if how == "junk":
        A += [(j, n.rng.bytes(32)) for j in good[:T - f]]
    if how == "count":
        more = dict(T=f)
    if how == "keys":
        Z = batch(n, T, f, M, set(B))[1]
        A, more = [(j, n.sign(Z[j][0], B[1].text(B[1].rec, b"key", m))) for j in range(1, T + 1)], dict(keys={j: k[1] for j, k in Z.items()})
    if how in ("message", "record", "key"):
        O = B if how == "message" else batch(n, T, f, M, bad, keys=sks)[0]
        for j in O if how == "key" else ():
            O[j].rec, O[j].key = B[j].rec, b"other key"
        A += [(j, O[j].approve(m=b"other" if how == "message" else m)) for j in (good[T - f:] if how == "key" else good[:T - f])]
    if how == "own":
        A += [(j, B[j].approve(m=m)) for j in good[:T - f - 1]]
    echoes = sum(bool(B[j].echo(m=m, approvals=A + [(j, n.rng.bytes(32))] if how == "own" else A, **more)) for j in (good[:T - f] if how == "key" else good))
    return echoes + f >= T and sum((B[j].rec["keys"][j], H(rec), b"key", m) in n.approved for j in good for rec in [B[1].rec]) + f < T


class Pair:
    """Party 1 holds the key of the KEM, party 2 encapsulates, and party 3 is corrupt."""

    def __init__(w, n):
        w.n, w.D = n, {j: dict(zip(("sk", "vk"), n.pair("sig")), secret=n.rng.bytes(32)) for j in (1, 2, 3, 4)}
        w.com = {j: w.D[j]["vk"] for j in (1, 2, 3)}

    def end(w, j, as_=None): return End(w.n, w.D[j], as_ or j, w.com | ({as_: w.D[j]["vk"]} if as_ and w.own else {}), j > 2)
    own = False

    def dial(w, H_, E, a=1, b=2, key=(None, None)):
        more = lambda k: dict(key=k) if k else {}
        w.offer = H_.offer(peer=b, **E.hello(peer=a, **more(key[0])), **more(key[1]))
        w.capsule = E.take_key(**w.offer)
        return bool(w.capsule) and bool(H_.take_capsule(**w.capsule))


NAME, BODY = ("deal", 2, 1, 0), b"a point of a share"


def between(n, how):
    """The network stands at one end with keys of its own, and reads a private frame."""
    w = Pair(n)
    w.own = how == "peer"
    if how == "capsule":
        A, Z, name = w.end(1), w.end(4, 2), ("deal", 1, 2, 0)
        Z.hello(peer=1)
        ok = A.take_capsule(**Z.take_key(**A.offer(peer=2, nonce=Z.nonce)))
    else:
        A, Z, name = w.end(2), w.end(4, 1), NAME
        ok = w.dial(Z, A, key=(w.D[4]["vk"] if how == "peer" else None, None))
    return bool(ok) and Z.take(**A.send(name=name, body=BODY)) and Z.taken[name] == BODY


def junk(n): return dict(head=NAME, tag=n.rng.bytes(32), text=n.rng.bytes(len(BODY)))


def drawn(n, how):
    """One signed key draws two ciphertexts. With junk, a false record ends the link first."""
    w = Pair(n)
    A, E = w.end(1), w.end(2)
    w.dial(A, E)
    if how == "junk":
        E.take(**junk(n))
    if how == "nonce":
        E = w.end(2)
        E.hello(peer=1)
    E.take_key(**w.offer)
    return len({ct for ek, ct in n.capsules if ek == A.ek}) > 1


def framed(n, how):
    """An end takes a frame that the named sender did not send to it."""
    w = Pair(n)
    if how == "peer":
        A, Z = w.end(1), w.end(3)
        return w.dial(A, Z, 1, 3) and bool(A.take(**Z.send(name=NAME, body=BODY))) and NAME in A.taken
    A, E = w.end(1), w.end(2)
    return w.dial(A, E) and bool(E.take(**E.send(name=NAME, body=BODY))) and NAME in E.taken


def relayed(n, how):
    """A cheater or the network moves handshake messages between links, and tries to read or plant a frame."""
    w = Pair(n)
    A, B, E = w.end(1), w.end(1), w.end(2)
    nonce = E.hello(peer=1)["nonce"]
    o = A.offer(peer=3 if how == "names" else 2, nonce=nonce)
    B.offer(peer=2, nonce=nonce)
    c = E.take_key(**o)
    if c and how == "names":
        c["sig"] = n.sign(w.D[3]["sk"], A.text("capsule", w.com[1], w.com[3], nonce, c["ct"], A.ek))
    R = B if how == "key" else A
    if not (c and R.take_capsule(**c)):
        return False
    up, down = R.send(name=("deal", 1, 3, 0), body=BODY), E.send(name=NAME, body=BODY)
    R.take(**down)
    return bool(E.take(**up)) or R.taken.get(NAME, BODY) != BODY


def erased(n):
    """New processes dial again, and a read of their memory opens a frame of the link before."""
    w = Pair(n)
    A, E = w.end(1), w.end(2)
    w.dial(A, E)
    rec = E.send(name=NAME, body=BODY)
    A, E = w.end(1), w.end(2)
    w.dial(A, E)
    inner = n.unbox(A.link["inn"], 0, rec)
    return inner is not None and xor(inner, A.pad(A.link["x"], NAME, len(BODY))) == BODY


def bound(n, how, simulate=True):
    """The adversary records frames, queries what it can, corrupts the sender and opens the records with the keys that it is shown. With body, the library hands the link two bodies under one name, which R5 bars."""
    n.simulate, w = simulate, Pair(n)
    A, E = w.end(1), w.end(2)
    w.dial(A, E)
    said = [(NAME, BODY), (NAME if how == "body" else ("give", 2, 1, 0), BODY[::-1]), (NAME, BODY)]
    recs = [(r, x) for x in said for r in [E.send(name=x[0], body=x[1])] if r]
    for x in [H("export", (w.offer["ek"], w.capsule["ct"], E.nonce))] + [bytes([b]) for b in range(256)]:
        E.pad(x, NAME, len(BODY))
    L = E.fall()
    return any(xor(n.unbox(L["out"], k, r), E.pad(L["x"], name, len(body))) != body for k, (r, (name, body)) in enumerate(recs))


def again(n, how, simulate=True, second=BODY[::-1]):
    """The network sends the ciphertext again after one frame, and the library then hands the link a second body under the same name, which R5 bars if it differs. With junk, a false record ends the link first."""
    n.simulate, w, name = simulate, Pair(n), ("deal", 1, 2, 0)
    A, E = w.end(1), w.end(2)
    w.dial(A, E)
    recs = [(A.send(name=name, body=BODY), BODY)]
    if how == "junk":
        A.take(**junk(n))
    A.take_capsule(**w.capsule)
    recs += [(r, second) for r in [A.send(name=name, body=second)] if r]
    L = A.fall()
    return any(xor(n.unbox(L["out"], 0, r), A.pad(L["x"], name, len(body))) != body for r, body in recs)


def on(play, *how): return [lambda n, s=s: play(n, *s, *how) for s in ((4, 3, 1, {2}), (7, 5, 2, {2, 5}))]
def P(play, *how): return [lambda n: play(n, *how)]
def sizes(how): return [lambda n: forged(n, how), lambda n: forged(n, how, 5, 2, 7)]


TABLE = [("approvals only", "A: no echo on a caller's word, which T - f callers give with no approval: T echoes on fewer than T approvals and cheaters", sizes("word")), ("listed keys", "A: keys from the record: the same", sizes("keys")), ("count formed", "A: T from the record: the same", sizes("count")),
         ("distinct", "A: distinct parties: the same", sizes("again")), ("signed", "A: the signatures: the same", sizes("junk")), ("own tested", "A: the own approval is tested: the same", sizes("own")), ("message approved", "A: the message in an approval: the same", sizes("message")),
         ("record approved", "A: the record in it: the same", sizes("record")), ("key approved", "A: the key in it, beside T - f honest holders of a second key of the record: the same", sizes("key")),
         ("graph on group", "A: a graph on the group: roots of squares show", [members]), ("connected", "A: connected after f removals: the same", [thin]), ("rising order", "A: rising order, on a graph with chords: the same", [turned]),
         ("rising order, rising list", "A: rising order and a rising list, on a ring: the same", [ordered]), ("group", "A: 2f + 1 distinct members: the same", [short]),
         ("rule in label", "A: the rule in the label, beside a host on another rule: the same", [rules]),
         ("peer key", "B: the peer's key from the committee: a frame is read", P(between, "peer")), ("key signed", "B: the signature on the key: the same", P(between, "key")), ("capsule signed", "B: the signature on the ciphertext: the same", P(between, "capsule")),
         ("nonce signed", "B: the nonce under the signatures: two ciphertexts to one key", P(drawn, "nonce")), ("one capsule", "B: one encapsulation for a nonce: the same", P(drawn, "again")),
         ("one capsule, end at refusal", "B: this and the end at a refusal, after a false record: the same", P(drawn, "junk")),
         ("sender", "B: the sender is the peer: a false frame is taken", P(framed, "peer")), ("two keys, sender, receiver", "B: a key for each direction and both positions of the name: the same", P(framed, "back")),
         ("names signed, receiver", "B: both names under the signatures and the receiver: the same", P(relayed, "names")),
         ("fresh coins", "B: fresh bytes in coins: a late read opens an erased link", [erased]), ("inner pad", "B: the inner pad: a record binds", P(bound, "")), ("export secret", "B: the exported secret reads the secret of the KEM: the same", P(bound, "")),
         ("export size", "B: its size: the same", P(bound, "")), ("name in pad", "B: the name in the pad: the same", P(bound, "")), ("one body", "B: one body for a name, on two bodies from the library: the same", P(bound, "body")),
         ("one decapsulation, key goes", "B: one decapsulation for a key, and its erasure when the link opens, on two bodies: the same", P(again, "")),
         ("one decapsulation, key goes, end at refusal", "B: these and the end at a refusal, after a false record, on two bodies: the same", P(again, "junk")),
         ("digest copies", "C: f + 1 copies of the digest: two headers show a sum on the key", on(twice, "digest")), ("digest copies", "C: the same: honest positions end void", on(voided, "digest")),
         ("no fresh bytes", "C: no fresh bytes in keys: a sum on the key", on(twice, "")), ("fixed set", "C: the fixed set: the same", on(twice, "marks")), ("receiver in keys", "C: the receiver in keys: the same", on(passive)),
         ("given mask", "C: the mask is given: no output is built", on(voided, "")), ("mask", "C: the mask: a sum on the key", on(passive)), ("own mask", "C: a mask for each position: the same", on(passive)),
         ("header signed", "C: the header under the signature: the same", on(entry, "header")), ("own digest", "C: weights on the held digest (an unsigned field of FIX in its place): the same", on(entry, "digest")), ("weights", "C: weights from the header (an unsigned field of FIX in their place): the same", on(entry, "weights")),
         ("weights", "C: weights from the header (a field of the acknowledgement in their place): a false key is read", on(planted, "weights")), ("void flag", "C: flags from opened values: the same", on(planted, "flags")), ("no void", "C: no session with a void position: the same", on(planted, "")),
         ("endorsed", "C: endorsements of an output: the same", on(planted, "copy")), ("ack shape, output shape, degree", "C: all three tests of the degree: the same", on(planted, "long")),
         ("task approved", "C: the approved task: a sum on the key", on(stranger)), ("old from open", "C: the old committee from the OPEN: the same", [smaller]),
         ("ack shape", "C: the shape of an acknowledgement: no process holds the output", on(malformed)), ("few void", "C: the cap on void positions: an output under which no session runs", [lost]),
         ("counted header", "C: points under the counted header: no target decodes", on(second)), ("counted header", "C: the same, on a frame that comes after DEAL", on(second, True)),
         ("counted header", "C: points under the counted header: a false key is read", on(second, False, True)), ("counted header", "C: the same, on a frame that comes after DEAL", on(second, True, True)),
         ("fresh digest", "C: the fresh digest in a complaint: a member lacks points", on(both, False)), ("log leaves out", "C: the log leaves void positions out: no session runs", on(unlisted)),
         ("revealed passes", "C: a revealed position passes: the same", on(silent)), ("path resent", "C: the path comes again: the same", on(silent)), ("lasting names", "C: names and places of the resharing: the same", on(silent)),
         ("output header", "C: the header from the output: a false key is read", on(later, "header")), ("constant", "C: a revealed share from the output: the same", on(later, "share")), ("good both", "C: a good covers both parts: the same", on(later, "item")),
         ("leaf both", "C: a forward covers both parts: a member lacks points", on(later, "leaf")), ("help both", "C: help covers both parts: the same", on(both)), ("one part", "C: a complaint reads one header: an honest dealer is convicted, and a sum on the key shows", on(mixed)),
         ("reader forms", "C: a reader takes the header from the output: an honest dealer is named", on(named)),
         ("fresh pads", "C: pads from the fresh keys: roots of squares show", on(squares)), ("own header", "C, outside the bound: the test of the own header: noise is taken for a share", on(noise)),
         ("own header, share in keys", "C, outside the bound: this test and the share in keys: eight bits of a share show", on(flips))]
IDLE = [("approvals only", "A: the refusal of a caller's word, where no caller gives one", sizes("no word")), ("rising list", "A: a rising list alone", [ordered]), ("rising order", "A: rising order alone, on a ring", [ordered, lambda n: stripped(n, 5, 2, 7, {2, 6}, lists(7, 2, 5))]), ("names signed", "B: both names under the signatures", P(relayed, "names")),
        ("key in capsule", "B: the key under the second signature", P(relayed, "key")), ("end at refusal", "B: the end at a refusal alone", P(drawn, "junk") + P(again, "junk")),
        ("one capsule", "B: one encapsulation alone, after a false record", P(drawn, "junk")), ("one body", "B: one body for a name, where the library keeps to one", P(bound, "")),
        ("one decapsulation, key goes", "B: one decapsulation and the erasure of the key, where the library keeps to one body", P(again, "", True, BODY)),
        ("one decapsulation, key goes, end at refusal", "B: these and the end at a refusal, after a false record, where the library keeps to one body", P(again, "junk", True, BODY)),
        ("one decapsulation", "B: one decapsulation alone", P(again, "")), ("key goes", "B: the erasure of the key alone", P(again, "")),
        ("one decapsulation, end at refusal", "B: one decapsulation and the end at a refusal", P(again, "junk")), ("key goes, end at refusal", "B: the erasure of the key and the end at a refusal", P(again, "junk")),
        ("one decapsulation, key goes", "B: one decapsulation and the erasure of the key, after a false record", P(again, "junk")),
        ("two keys", "B: a key for each direction alone", P(framed, "back")), ("receiver", "B: the receiver in the name alone", P(framed, "back") + P(relayed, "names")),
        ("two keys, sender", "B: a key for each direction and the sender", P(framed, "back")), ("two keys, receiver", "B: a key for each direction and the receiver", P(framed, "back")), ("sender, receiver", "B: both positions of the name, on a frame that is sent back", P(framed, "back")),
        ("share in keys", "C: the share in keys alone", on(tries) + on(flips)), ("sid in keys", "C: the session in keys", on(tries)), ("number zero", "C: the number 0 in names", on(tries)), ("digest in call", "C: the digest in call 0", on(tries)),
        ("output shape", "C: the shape of an output alone", on(planted, "long")), ("degree", "C: the degree in later sessions alone", on(planted, "long")),
        ("ack shape, output shape", "C: the shapes of acknowledgement and output, beside the degree in later sessions", on(planted, "long")), ("ack shape, degree", "C: the first and the last test of the degree", on(planted, "long")), ("output shape, degree", "C: the last two tests of the degree", on(planted, "long")),
        ("own header", "C: the test of the own header, inside the bound or on flipped bits", on(tries) + on(flips))]


def chain(N, T, f, bad):
    def run(n):
        K, w = born(n, N, T, f, bad, finish=False)
        acks, c = w.acks(lie=lambda g, p, j: dict(vals=plus(g["vals"], ONE), digest=OTHER)), sorted(bad)
        same = all({k: v for k, v in K.start(j).take_gives(opened=w.open, source=None, gives=w.given[j]).items()} == acks[j] for j in K.good)
        h = outside(K, c[0])
        acks[c[0]] = cheat(K, w, c[0], [0] * (V + 1), {h: ONE})[0]
        ok = same and w.fix({j: m for j, m in acks.items() if j not in K.absent})
        s = Session(K)
        repaired, out = {i for _, i in n.convicted} == {c[0]}, []
        s.release()
        ok = ok and s.ready() and not s.false()
        K.p |= {j: K.start(j) for j in K.good}
        for _ in range(2):
            B = nxt(K)
            t = Session(K, B, silent=c[1:], cut={(K.good[0], K.good[1])} if len(c) == 1 and len(K.listed()) > T else ())
            acks = t.acks()
            acks[c[-1]] = cheat(B, t, c[-1])[0]
            ok = ok and t.ready() and not t.false() and t.fix({j: m for j, m in acks.items() if j != B.good[-1]})
            K, out = B, out + [[j for j, e in B.out["pos"].items() if e.get("void")]]
        u = Session(K)
        u.release()
        print("%d of %d: equal acknowledgements after a restart %s, one dealer convicted and repaired %s, void positions %s, sums on the key %d" % (T, N, same, repaired, out, n.fixes()))
        return ok and repaired and u.ready() and not (u.false() or n.fixes()) and out == [[c[-1]]] * 2 and {i for _, i in n.convicted} <= bad
    return run


def sums(T, f, M, chords):
    def run(n):
        B, _, truth = batch(n, T, f, M, set(), chords)
        A = [(j, B[j].approve(m=b"m")) for j in range(1, T + 1)]
        got = [[sum(x) % PRIME for x in zip(*[B[active[(b + k) % len(active)]].parts(active=active, block=b) for k in range(2 * f + 1)])] for b in range(M) for active in (list(B), list(B)[1:])]
        return all(g == [x * x % PRIME for x in truth] for g in got) and all(p.echo(m=b"m", approvals=A) for p in B.values())
    return run


def talk(n):
    w = Pair(n)
    A, E = w.end(1), w.end(2)
    back = ("deal", 1, 2, 0)
    return w.dial(A, E) and all(A.take(**E.send(name=NAME, body=BODY)) for _ in range(2)) and E.take(**A.send(name=back, body=BODY[::-1])) and (A.taken, E.taken) == ({NAME: BODY}, {back: BODY[::-1]})


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)


if __name__ == "__main__":
    check("real links pass the test at a fall, also with each rule dropped under which a record binds", not any(play(Wire(0, r.split(", ")), how, False) for r, play, how in (
        ("", bound, ""), ("inner pad", bound, ""), ("export secret", bound, ""), ("export size", bound, ""), ("name in pad", bound, ""), ("one body", bound, "body"), ("one decapsulation, key goes", again, ""), ("one decapsulation, key goes, end at refusal", again, "junk"))))
    controls(check, TABLE, IDLE, [sums(7, 3, 10, False), sums(5, 2, 7, True), sums(3, 1, 4, False), talk, chain(4, 3, 1, {2}), chain(7, 5, 2, {2, 5})] + on(named, True), Wire)
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
