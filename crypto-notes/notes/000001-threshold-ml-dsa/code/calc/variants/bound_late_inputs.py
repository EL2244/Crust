"""Pingo in the bound and the full form: plays on the rows of Tables A to C that the crate does not play (proofs/glaze-bound-late.md).

Run: python3 bound_late_inputs.py   (about two minutes)

The plays on signing have the signers 1 and 3 corrupt and, unless a play says otherwise, the signer 0 copied, and 2 and 4 good. Key and seeds are dealt and the engine is ideal.
A judge asks for the sum of unknowns that the row names. Under all rules these runs may fix no sum on shares, directions and scores, and none on the nonces of one attempt.
Key generation runs apart, at the sizes of ML-DSA-65. The plays on radii have one honest active signer, at eight roots.
"""
import sys

import _bound_late_parties
from _bound_late_keys import PS, Q, Group, Namer, Verifier, image, ml, sign
from _bound_late_model import END, SHIFTS, SQUARE, TAIL, nearest, releases, twins
from _bound_late_parties import *
from _inputs_kit import controls

bad, seen, kept, C, BLOCKS = [], [], [], (1, 3), 300000


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(seed, drop):
    net = World(seed, drop)
    kept[:] = [n for n in kept if n.keyvars] + ([] if drop else [net])
    return net


def anything(net): return net.fixes() + net.nonces() > 0
def directions(net): return net.reads(*(x for a in net.named("direction", 0, 0, 0) for b in net.named("direction", 0, 0, 1) for x in a - b))
def share(net): return net.reads(net.cells["share", 2][0])


def two_scores(net, *who):
    """Each of these signers has two scores on each attempt of block 0, and their difference is fixed."""
    pairs = [net.named("score", i, 0, k) for i in who or (0,) for k in (0, 1)]
    return all(len(x) == 2 for x in pairs) and net.reads(*((a - b)[0] for a, b in pairs))


def totals(net):
    """The honest scores of attempt 1 of block 0, less the honest score of attempt 0 of block 1."""
    x = [net.named("score", *at) for at in ((0, 0, 1), (2, 0, 1), (2, 1, 0))]
    return all(x) and net.reads((x[0][0] + x[1][0] - x[2][0])[0])


def honest(corrupt=(), **version):
    def run(net):
        lead = Lead(net, corrupt, (2, 1, 3, 2, 2), **version).ready()
        return all(lead.scored(b) and lead.signed(b, K - 1) for b, K in enumerate(lead.sizes)) and not anything(net)
    return run


def five(play):
    """The same play with all five signers active."""
    def run(net):
        _bound_late_parties.ACTIVE = 5
        try:
            return play(net)
        finally:
            _bound_late_parties.ACTIVE = 3
    return run


def proved(lead):
    """All prove attempt 0 of block 0. It gives two copies of signer 0 from before, and the call of attempt 1."""
    one, two = lead.who[0].copy(), lead.who[0].copy()
    lead.ask("prove", lead.call(0, 0))
    return one, two, lead.call(0, 1)[0]


def form_named(net):
    lead = Lead(net, C).ready(form="plain")
    lead.scored(0)
    one, _, call = proved(lead)
    net.show(one.prove(**call))
    return directions(net)


def second_build(net):
    lead = Lead(net, C, supplied=[0]).ready()
    lead.scored(0)
    other = Signer(net, lead.stores[0], "two", bytes)
    return all(net.show(getattr(other, name)(**msg)) is not None for name, msg in lead.log[0]) and two_scores(net)


def again(how):
    """A second content of one block, after a restart or a drop at all signers."""
    def play(net):
        lead = Lead(net, C).ready()
        [s.save() for s in lead.who.values()]
        lead.scored(0)
        [s.drop(0) for s in lead.who.values()]
        who = {i: Signer(net, lead.stores[i]) for i in ALL} if how == "restart" else lead.who
        return bool(lead.scored(0, "another", who)) and two_scores(net, 0, 2)
    return play


def led(net, way, places):
    """The signers at places get a false polynomial through their points, and all others the true one. It gives both values tr and the tags toward 0 that the adversary has."""
    lead = Lead(net, C, tags=way).tossed()
    free, lead.twin = [*C, 0][:F + 1 - len(places)], lead.who[4].copy()
    false = through([(i + 1, lead.points[i]) for i in places] + [(i + 1, (lead.points[i] + 1) % PRIME) for i in free])
    sent = lead.ask("ready", {i: dict(poly=false if i in places else lead.poly) for i in ALL})
    true, lead.tr = (H("turn", H("list", lead.pid, lead.roots), net.coins(lead.pid, lead.sizes), p) for p in (lead.poly, false))
    return lead, true, sent, {j: lead.who[j].tag(lead.tr, j, 0) if j in C else sent[j][0] for j in ALL[1:]}


def pack(way, tags): return total(tags) if way == "sum" else list(tags)
def commits(s, true, **msg): return bool(s.echo(**msg) and s.commit(b=0)) and s.tr != true


def false_toss(move, way):
    def play(net):
        lead, true, sent, got = led(net, way, (0,) if move == "tr" else (0, 2))
        msg = dict(short=lambda: dict(tags=[got[1], got[2], got[3]]), twice=lambda: dict(tags=[got[1], got[2], got[3], got[3]], senders=[1, 2, 3, 3]),
                   tr=lambda: dict(tags=pack(way, [sent[j][0] for j in ALL[1:]]), tr=true), back=lambda: dict(tags=pack(way, [got[1], got[2], got[3], sent[0][4]])),
                   own=lambda: dict(tags=pack(way, sent[0].values())),
                   open=lambda: dict(tags=pack(way, [got[1], got[2], got[3], net.F(OPEN, "echo", lead.tr, 4, 0)])))[move]()
        return commits(lead.who[0], true, **msg)
    return play


def read(net, ask):
    """Copies find 32 bytes by the place of the first false one. ask(x) runs one copy on x."""
    x = bytearray(32)
    for at in range(32):
        for x[at] in range(256):
            before = len(net.time)
            ask(bytes(x))
            if len(net.time) == before:
                return None
            if net.time[-1] > at:
                break
    return bytes(x)


def tag_by_bytes(way):
    def play(net):
        lead, true, _, got = led(net, way, (0, 2))
        msg = lambda x: dict(tags=x if way == "sum" else [got[1], got[2], got[3], x])
        x = read(net, lambda x: lead.who[0].copy().echo(**msg(x)))
        return commits(lead.who[0], true, **msg(x or net.rng.bytes(32)))
    return play


def many_tries(way):
    def play(net):
        lead, true, _, got = led(net, way, (0, 2))
        return any(commits(lead.who[0], true, tags=pack(way, [got[1], got[2], got[3], net.rng.bytes(32)])) for _ in range(200))
    return play


def second_sum(move, form="full"):
    """A copy from after step 5 gets another padded sum, and the strings sd that have shown."""
    def play(net):
        lead = Lead(net, C, form=form).ready()
        cms = list(lead.ask("commit", {i: dict(b=0) for i in turn(0)}).values())
        other = lead.who[0].copy()
        lead.bound(0, cms, "m")
        told, x = lead.told(0, 0, cms, "m", b"x"), total(lead.sent[j]["gates"][0] for j in ALL[1:])
        sent = net.show(other.reveal(**dict(told, digest=lead.told(0, 0, cms, "m")["digest"]) if move == "digest" else told))
        if move == "own":
            x = total(sent["gates"].values())
        if move == "bytes":
            x = read(net, lambda x: net.show(other.copy().score(b=0, sds=lead.sds, gates=x))) or x
        if move == "open":
            x = total(net.F(OPEN, "gate", H("content", lead.who[1].tr, 0, "m", cms, told["digest"]), j, 0) for j in ALL[1:])
        return net.show(other.score(b=0, sds=lead.sds, gates=x)) is not None and two_scores(net)
    return play


def second_state(cm, form):
    """A copy from before step 5 commits on other bytes, and gets the requests of its original. In the full form step 3 fixes the radius, so the score repeats and the copy goes on to answer."""
    def play(net):
        lead = Lead(net, C, form=form, cm=cm).ready()
        other = lead.who[0].copy()
        net.show(other.commit(b=0))
        lead.scored(0), lead.signed(0, 0)
        passed = [net.show(getattr(other, name)(**msg)) is not None for name, msg in lead.log[0][-4:]]
        nonces = [net.stream(s.nonce[0], 1, "nonce", 0, 0)[0] for s in (lead.who[0], other)]
        return all(passed[:2]) and two_scores(net) if form == "bound" else all(passed) and net.reads(nonces[0] - nonces[1])
    return play


def second_proof(net):
    lead = Lead(net, C).ready()
    lead.scored(0)
    one, _, call = proved(lead)
    net.show(one.prove(**call))
    return directions(net)


def signs(sizes, b, gain):
    """An honest course with no copy. A process of its own first shows whether the sizes pass."""
    def play(net):
        lead = Lead(net, C, sizes)
        if net.show(Signer(net, lead.stores[0]).begin(kid=net.kid, sizes=list(sizes), more=OPEN)) and lead.ready():
            [lead.scored(x) and lead.signed(x, 0) for x in b]
        return gain(net)
    return play


def keys(move):
    """Party 0 is corrupt. It reads the openings of a run on supplied bytes, and in a second run on the same bytes it opens to the image of a key of its own less these.
    The operators speak for a key on fresh bytes, or the coordinator speaks for four of them under keys of its own."""
    def play(net):
        group, operators = Group(net), [net.pair("sig") for _ in ALL]
        record, certificate, shown, runs = group.key([net.rng.bytes(64) for _ in ALL])

        def judge(got, signed, key, named=record, by=operators):
            kid = H("id", named)
            kid = Namer(net, [x[1] for x in operators]).count(kid=kid, words=[net.sign(by[j][0], "loaded", kid, j) for j in ALL], keys=[x[1] for x in by])
            return kid and Verifier(net, group.did, group.vks, kid).verify(record=got, certificate=signed, signature=sign(got, key, b"m"), message=b"m")
        if move == "honest":
            return judge(record, certificate, sum(r.carried for r in runs))
        if move == "image":
            return runs[2].carried.any() and (shown[2] == image(record[4], runs[2].carried)).all()
        own, (first, _, opened, _) = net.rng.integers(-4, 5, PS.n1 + PS.n2), group.key([OPEN] * 5)
        planted = group.key([OPEN] * 5, ml.pack((image(first[4], own) - sum(opened[1:])) % Q, 23))[:2]
        return judge(*planted, own, *((planted[0], operators[:1] + [net.pair("sig") for _ in ALL[1:]]) if move == "words" else ()))
    return play


def stopped(seal, gain=directions):
    def play(net):
        lead = Lead(net, C, seal=seal).ready()
        lead.scored(0)
        one, two, call = proved(lead)
        two.stop = True
        net.show([one.prove(**call), two.prove(**call)])
        return gain(net)
    return play


def false_salt(net):
    lead = Lead(net, C).ready()
    lead.scored(0)
    one, _, call = proved(lead)
    sent = net.show(one.prove(**call))
    net.show(one.answer(**call, proofs=[dict(sent, salt=net.rng.bytes(32))] * ACTIVE))
    return directions(net)


def idle_waits(false):
    """The idle signer 4 gets no echo, on the true toss or on a false one. In the second case a copy of it sends tags on the true toss."""
    def play(net):
        lead, true, sent, _ = led(net, "sum", (4,) if false else ())
        each = lead.echoes({**sent, 4: net.show(lead.twin.ready(poly=lead.poly))} if false else sent)
        lead.ask("echo", {i: each[i] for i in ALL[:4]})
        return bool(lead.scored(0) and lead.signed(0, 0) and false) or anything(net)
    return play


def line(form, shifts, name):
    """The coordinator weighs each release by what time shows of its shell, or takes all alike. It wins if it finds the line of the rest."""
    def play(net):
        out = releases(net, form, shifts, BLOCKS)
        if not out:
            return False
        (s, called, z), t, rate = out, dict(net.time), 2.0**np.array(SHIFTS) / 32
        weights = [np.ones(len(z))]
        if form == "bound":
            w = (TAIL[:16] - TAIL[1:]) * rate * (1 - rate)**(t["commit"][called, None] - 1)
            weights.append((w * SQUARE).sum(1) / w.sum(1))
        else:
            weights.append(SQUARE[(t["roots"].cumsum(1) == t["commit"][:, None]).argmax(1)[called]])
        weights.append(SQUARE[t["address"][called]] if "address" in t else weights[0])
        best = max(nearest(s, z, w) for w in weights)
        seen.append("%s, %s: %.2f after %d releases" % (name, "dropped" if net.drop else "kept", best, round(len(z), -3)))
        return best > 0.9
    return play


def place(net):
    """Where the counts in the shells 0 and 1 agree, the coordinator guesses that the second radius lies in the top fifth of its shell."""
    s, t = releases(net, "full", SHIFTS, 60000)[0], dict(net.time)["roots"]
    high = s.drawn[t[:, 0] == t[:, 1], 1] > END[1] + 0.8 * (END[2] - END[1])
    seen.append("bits of a try, %s: the guess holds in %.2f of the %d attempts whose two counts agree" % ("dropped" if net.drop else "kept", high.mean(), len(high)))
    return high.mean() > 0.8


WAYS = ("sum", "each")
TABLE = [
    ("form from the description", "the form; a difference of two directions", [form_named]),
    ("digest from the host", "the digest; two scores under one mask", [second_build]),
    ("masks of pairs", "masks of pairs; the image of the pieces that one party carries", [keys("image")]),
    ("the kid in use", "the kid in use; a forgery under a planted key", [keys("plant")]),
    ("words under listed keys", "words under listed keys; the same", [keys("words")]),
    ("a start holds no pool", "a start; differences of scores", [again("restart")]),
    ("one rate in the bound form", "one rate; the line of the rest", [line("bound", SHIFTS, "one rate")]),
    ("each chance under nine tenths", "chances under 0.9; the same", [line("full", [120] * 16, "chances")]),
    ("a number for each attempt", "a number for each attempt; a sum of scores", [signs((2, 1), (0, 1), totals)]),
    ("bits of its own for each try", "bits of a try; the place of a radius in its shell", [place]),
    ("a tag from each place", "a tag from each place; a commitment on a false toss", [false_toss("short", "each")]),
    ("senders by place", "senders by place; the same", [false_toss("twice", "each")]),
    ("the own tr", "the own tr; the same", [false_toss("tr", w) for w in WAYS]),
    ("both ends in order", "both ends in order; the same", [false_toss("back", w) for w in WAYS]),
    ("tags toward it", "tags toward the signer; the same", [false_toss("own", w) for w in WAYS]),
    ("no early exit on tags", "no early exit on tags; the same", [tag_by_bytes(w) for w in WAYS]),
    ("echo under the pair key", "tags under the pair key; the same", [false_toss("open", w) for w in WAYS]),
    ("a block that ends is never shown", "a block that ends; the share from one release", [signs((1, 1), (1,), share)]),
    ("all sixteen loops again", "sixteen loops again; the line of the rest", [line("full", SHIFTS, "loops")]),
    ("a pick by masks", "a pick by masks; the same", [line("full", SHIFTS, "pick")]),
    ("constants read by masks", "constants read by masks, in the bound form; the same", [line("bound", SHIFTS, "constants")]),
    ("the own cm stands", "the own cm, tested or put in, in the full form; the difference of two nonces on one latent", [second_state(x, "full") for x in ("test", "copy")]),
    ("the own cm stands", "the own cm, tested or put in, in the bound form; two scores under one mask", [second_state(x, "bound") for x in ("test", "copy")]),
    ("the digest of the sum is formed", "the digest of the sum; the same", [second_sum("digest", x) for x in ("bound", "full")]),
    ("gates toward it", "gates toward the signer, with five active; the same", [five(second_sum("own"))]),
    ("gate under the pair key", "gates under the pair key; the same", [second_sum("open")]),
    ("no early exit on gates", "no early exit on gates; the same", [second_sum("bytes")]),
    ("pass under the pair key", "passes under the pair key; a difference of two directions", [second_proof]),
    ("passes toward it", "passes toward the signer, with five active; the same", [five(second_proof)]),
    ("a proof leaves under its seal only", "the seal; the same", [second_proof]),
    ("a stop sends nothing", "a stop, under the bare seal; the same", [stopped("bare")]),
    ("a stop sends nothing, the byte says zeros", "a stop, under the byte of its passed tests; the same", [stopped("full")]),
    ("the salt comes first", "the salt first; the same", [false_salt]),
    ("a dropped block stays used up", "a drop; differences of scores", [again("drop")]),
]
IDLE = [
    ("a stop sends nothing", "silence at a stop, if the byte in the seal says zeros", [stopped("full", anything)]),
    ("an idle signer is ready", "the echo at an idle signer", [idle_waits(x) for x in (False, True)]),
    ("a refused echo ends the pool", "the end of a pool at a false echo, in 200 guesses", [many_tries(w) for w in WAYS]),
    ("each size from one", "sizes from one", [signs((2, 0, 1), (0, 2), anything)]),
]
HONEST = [honest(c, tags=w, seal=x) for c in ((), C) for w in WAYS for x in ("bare", "full")]
HONEST += [honest(C, form="bound", seal=x, cm=y) for x in ("bare", "full") for y in ("test", "copy")] + [five(honest(C)), keys("honest")]

controls(check, TABLE, IDLE, HONEST, world)
check("no signing run under all rules fixes a sum on shares, directions and scores, or on the nonces of one attempt: %d runs" % len(kept), not any(map(anything, kept)))
s, z, other = twins(World(), 1000)
same, apart = (nearest(s, (z - np.roll(other, x, 0)) / 2**0.5, np.ones(len(z))) for x in (0, 1))
check("differences of two nonces on one latent give the line of the rest: %.2f from %d pairs of answers, and %.2f if the two latents differ" % (same, len(z), apart), same > 0.9 > 0.5 > apart)
print(*seen, sep="\n")
sys.exit(bool(bad))
