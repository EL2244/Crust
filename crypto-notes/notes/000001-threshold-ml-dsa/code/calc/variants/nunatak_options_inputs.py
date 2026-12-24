"""Nunatak's options with no code: parties take messages and make the tests of Tables A to C in proofs/nunatak.md, section 5.

Run: python3 nunatak_options_inputs.py
Real: AES-256, the samplers of pieces, the adder, the check in GF(2^256) and GF(2^192), one-time MACs, all tags, and signing at the sizes of ML-DSA-65 for a stock verifier.
SHAKE256 stands for KMAC, key generation is ideal, and a report on a key holds the form alone, under ideal authentication. Plays on signing take the adder and its check as one ideal step.
Plays on a batch take 32 to 256 coordinates on each side and draw the values of the commitment side directly, but for one play, which runs a whole batch at full size.
Not modelled: key generation and import, the authentication of the store, caps, timeouts, bytes of frames and requests, and acts that overlap.
"""
import sys
from functools import partial as P
from math import log2

from _nunatak_options_moves import *

R, TWO = RADIX["y"], (2,) * 8
FORMS = [Form(prf=a, dealer=b, signers=c, exchange=d, **e) for a in ("kmac", "aes") for b, c in ((256, 256), (256, 192), (192, 256), (192, 192)) for d in ("turns", "once")
         for e in ({}, RADIX, dict(y=TWO, w=(2,) * 7), dict(y=X, w=(2, 1, 1, 2, 1, 1, 2, 2, 2)))]


def prepared(net, form):
    """A batch, and one on a nonce of it in each order of roles."""
    net.small()
    ps = scene(net, form)
    for roles in ((0, 1, 2), (2, 0, 1)):
        sid = batch(ps, 2, [0, 1, 0], roles=roles)
        batch(ps, 0, [0], [(sid, 1)], roles)
    return len(net.seen["kept"]) == 8 and not false(net)


def overlapping(net, form):
    net.small()
    ps, sids = scene(net, form), []
    for m in [ask(ps, 1) for _ in range(2)]:
        x = ps[0].deal(**m)
        sids.append(name(m["rq"]))
        ps[1].begin(sid=sids[-1], part=x[0]), ps[2].begin(sid=sids[-1], part=x[1])
    for _ in range(40):
        for sid in sids:
            for e in (1, 2):
                y = ps[e].send(sid=sid)
                y and ps[3 - e].take(sid=sid, body=y)
    return len(net.seen["kept"]) == 4 and not false(net)


def signs(net, form, w, whole=False):
    net.ideal = not whole
    ps, out = scene(net, form), []
    for roles in ((0, 1, 2), (1, 2, 0)):
        M, sigs = b"m%d" % roles[0], []
        give(ps[roles[2]], M, M, roles=roles)
        for i in range(6):      # each call has a consent of its own
            batch(ps, 12, roles=roles)
            sigs += relay(ps[roles[1]], ps[roles[2]], give(ps[roles[1]], (M, i), M, w, roles), M)
            if sigs:
                break
        out.append(len(sigs) == 1 and stock(sigs[0], M))
    return all(out) and not false(net)


def busy(net):
    """All options at once, with two batches and then two sessions side by side."""
    net.ideal = False
    ps, sids = scene(net, Form(3, "many", "aes", TWO, (2, 1, 1, 2, 1, 1, 2, 2, 2), 192, 192, "once")), []
    for m in [ask(ps, 24) for _ in range(2)]:
        x = ps[0].deal(**m)
        sids.append(name(m["rq"]))
        ps[1].begin(sid=sids[-1], part=x[0]), ps[2].begin(sid=sids[-1], part=x[1])
    for _ in range(60):
        for sid in [x for x in sids if x in ps[1].runs]:
            y = [ps[e].send(sid=sid) for e in (1, 2)]
            ps[2].take(sid=sid, body=y[0]), ps[1].take(sid=sid, body=y[1])
    fs = [(M, give(ps[2], M, M) and ps[2].second(**give(ps[1], M, M, 4), word=M)) for M in (b"a", b"b")]
    return len(net.seen["kept"]) == 4 and not false(net) and all(any(stock(x, M) for x in relay(ps[1], ps[2], ps[1].first(**back), M)) for M, back in fs)


whole_ = [busy, P(signs, form=Form(5, "one", "aes", TWO, (2,) * 7, 256, 192), w=1, whole=True)]
honest = ([P(prepared, form=f) for f in FORMS] + [P(overlapping, form=Form(sessions="many", prf=a)) for a in ("kmac", "aes")]
          + [P(signs, form=Form(s, k, a, signers=n), w=w) for s in (3, 5) for k in ("one", "many") for a, n in (("kmac", 256), ("aes", 192)) for w in (1, 6)]
          + [P(beside, form=Form(s, "many"), spoil=0) for s in (3, 5)] + whole_)
AES3 = Form(3, "one", "aes")
both = lambda how: [P(forged, how=how, where=w) for w in ("parts", "bodies")]
ENDS = [("only the first pass", P(many, bad=2, w=24)), ("the call ends with its release", P(many, bad=2, w=1)), ("no second output", P(many, bad=1, w=24))]
ONE, TWICE = "one approval or call on a consent", [P(used_twice, other=o) for o in (0, 1)]
table_ = [
    ("fields are listed", "A, listed fields: a false rounding was kept", [weak]),
    ("places sum to b", "A, places sum to b: two hidden bits of each sum of indices showed", [short]),
    ("own form at the dealer, form in each report", "A, the form in the request at the dealer, with the form in the reports: a false rounding was kept", [P(mixed, bad=2)]),
    ("own form at the second signer, form in each report", "A, the form in the plan at the second signer, with the form in the reports, at once: a false rounding was kept", [P(mixed, bad=1)]),
    ("form from the store at the dealer, own form at the dealer", "A, the form from the store at the dealer, with its test: hidden bits of a kept batch showed", [twice]),
    ("form from the store at the dealer, form from the store at the second signer", "A, the form from the store at the dealer and at the second signer: two hidden bits of each sum of indices showed", [named_form]),
    ("MAC before the mark", "B, the MAC before the mark: a stranger spent all nonces", [junk]),
    ("MAC on step 1", "B, the MAC on step 1: the dealer spent all nonces", [P(no_mac, what="spend")]),
    ("MAC on step 1, MAC on step 3", "B, the MACs on steps 1 and 3: a forgery", [P(no_mac, what="forge")]),
    ("MAC on step 3", "B, the MAC on step 3: a rejected attempt was signed", [P(swapped, where=3)]),
    ("spent at step 2", "B, the mark of step 2: the key", [P(two_answers, form=THREE, att=[0, 0], pick=(0, 1))]),
    ("spent at step 3", "B, the mark of step 3: the key", [P(calls, form=THREE, bad=2)]),
    ("unused at step 2", "B, five steps, the mark used: all of s2, and so the key", [P(top_bits, form=Form(5, k)) for k in ("one", "many")]),
    ("the last step closes first", "B, the close in the last step: a release after a reject was signed", [P(again, how="reject")]),
    ("tag on eta A", "B, the tag on eta_A: a signature on another w1", [P(lie, bad=1, how="eta")]),
    ("tag on eta B", "B, the tag on eta_B: a signature on another w1", [P(lie, bad=2, how="eta")]),
    ("tag A", "B, tau_A: a rejected attempt was signed", [P(lie, bad=1, how="inside")]),
    ("tag B", "B, tau_B: a rejected attempt was released", [P(lie, bad=2, how="blind")]),
    ("test at the first signer", "B, the test of step 3: a rejected attempt was released", [P(lie, bad=2, how="none")]),
    ("test at the second signer", "B, the test of the last step: a rejected attempt was signed", [P(lie, bad=1, how="always")]),
    ("Verify at the second signer", "B, Verify: a stand-in leaves for a triple that has no encoding", [P(lie, bad=1, how="mask")]),
    ("a consent not yet struck, " + ONE, "B, a consent not yet struck, with one approval or call on a consent: two signatures on one consent", TWICE)] + [
    ("a consent not yet struck, " + r, "B, this test with the rule %s: two signatures on one consent" % r, [p]) for r, p in ENDS] + [
    ("strike at the first signer", "B, the strike at the first signer, with a restart: two signatures on one consent", [P(restarted, bad=2, form=Form(s)) for s in (3, 5)]),
    ("strike at the first signer, " + ONE, "B, this strike with one approval or call on a consent, and no restart: two signatures on one consent", [in_turn]),
    ("strike at the second signer", "B, the strike at the second signer, with a restart: two signatures on one consent", [P(restarted, bad=1, form=Form(s)) for s in (3, 5)]),
    ("one table of marks", "B, one table of marks: the key", [P(two_answers, form=Form(3, "many"), att=[0, 0], pick=(0, 1))] + [P(calls, form=Form(s, "many"), bad=b, att=a) for s, b, a in ((5, 1, ON_THREE), (3, 2, list(range(60))), (5, 2, ON_THREE))]),
    ("one live attempt, not spent at step 3", "B, one live attempt, with the test of step 3 on a spent nonce: the key", [P(held_back, form=Form(3, "many"), bad=2)]),
    ("step 2 closes other attempts, not spent at step 4", "B, five steps, the close at step 2 with the test of step 4: the key", [P(held_back, form=Form(5, "many"), bad=1)]),
    ("a stop ends its own session", "B, a stop ends its own session: the other one was lost", [P(beside, form=Form(s, "many"), spoil=1) for s in (3, 5)]),
    ("the subkey reads the name", "C, the whole name in the subkey, cut to two bytes: the key", [cut_name]),
    ("label in the block", "C, the label in the block: up to 128 values Y of a hidden piece of a nonce showed in the batch", [labels]),
    ("label in the block", "C, the label in the block: the key, from the masks in six releases", [same_stream]),
    ("number in the block", "C, the number in the block: the key", [P(two_answers, form=AES3, att=[0, 1], pick=(0, 1))]),
    ("fields of the block apart", "C, number and counter apart: the key", [overlap]),
    ("signing keeps MAC", "C, signing keeps MAC: a forgery", [common_root]),
    ("powers from one", "C, powers from one: a changed message passed", both("first")),
    ("blocks cover each byte", "C, blocks cover each byte: a changed message passed", both("gap")),
    ("own labels for MAC keys", "C, labels of MAC keys: a changed body passed, with a false dealing", [known_pad]),
    ("own labels for MAC keys", "C, labels of MAC keys: a changed part passed, and a kept batch showed a sum of hidden bits", [known_part]),
    ("sender in the labels of pads", "C, the sender in the labels of pads, at once: the dealer read g", [P(added, prf=a, how="once") for a in ("kmac", "aes")]),
    ("a plane for each dealt value", "C, a plane for each dealt value: hidden bits showed", [one_plane]),
    ("a mask for each step", "C, a mask for each step: sums of hidden carries showed", [one_mask]),
    ("relation first 2", "C, the relation on a0 a1 of two places: a false value passed", [P(false_value, digits=TWO, wire=("p", 0, 1))]),
    ("relation after digit of 2", "C, the relation on the half after it: a false bit passed", [P(false_bit, digits=TWO, kind="after digit of 2", bad=b) for b in (1, 2)])] + [
    ("relation " + k, "C, the relation on %s: a false rounding was kept" % k, [P(false_value, digits=R, wire=w)]) for k, w in dict(aa=("p", 13, 14), ma=("x", 13), mb=("x", 14), mab=("x", 13, 14)).items()] + [
    ("relation " + k, "C, the relation on a half %s: a false rounding was kept" % k, [P(false_bit, digits=d, kind=k, bad=b) for b in (1, 2)]) for k, d in (("after radix", R), ("top after radix", X))] + [
    ("a seed of one element", "C, a seed of one element: a false seed was taken", [false_seed]),
    ("tags on eta in the large field", "C, tags on eta in GF(2^256), with 24 blocks kept: a signature on another w1", [P(lie, bad=1, how="gap", signers=192)]),
]
idle = [
    ("own form at the dealer", "the form in the request at the dealer alone", [P(mixed, bad=2), twice]),
    ("own form at the second signer", "the form in the plan at the second signer alone", [P(mixed, bad=1), named_form]),
    ("form in each report", "the form in the reports alone", [P(mixed, bad=b) for b in (1, 2)]),
    ("form from the store at the dealer", "the form from the store at the dealer alone", [twice, named_form]),
    ("form from the store at the second signer", "the form from the store at the second signer alone", [named_form]),
    ("unused at step 2", "the mark used, in three messages", [P(two_answers, form=THREE, att=[0], pick=(0, 0))]),
    (ONE, "one approval or call on a consent, alone", TWICE + [in_turn]),
    ("strike at the first signer", "the strike at the first signer alone, with no restart", [in_turn]),
    ("MAC on step 2", "the MAC on step 2", [P(swapped, where=2)]),
    ("no step 1 after the end", "the refusal of step 1 after the output", [late_start]),
    ("the last step closes first", "the close in the last step, after a failed tag", [P(again, how="tag")]),
    ("division at the second signer", "the test of the division", [P(lie, bad=1, how="dither")]),
    ("length in the tag", "the length in a one-time MAC", both("zeros")),
    ("lengths before pad and tag", "the test of lengths before pad and tag", both("zeros") + both("long")),
    ("length in the tag, lengths before pad and tag", "both rules on lengths", both("zeros") + both("long")),
    ("MAC keys read the run", "the run in the name of a MAC key", [P(apart, how=h) for h in ("turns", "once")]),
    ("sender in the labels of pads", "the sender in the labels of pads, in turns", [P(added, prf=a, how="turns") for a in ("kmac", "aes")]),
] + [(r, r + ", alone", [p]) for r, p in ENDS] + [("a consent not yet struck", "the test on a consent alone, in the five plays on pairs", [p for _, p in ENDS] + TWICE)] + [(r, r + ", alone", [P(held_back, form=Form(s, "many"), bad=b)]) for r, s, b in (("one live attempt", 3, 2), ("not spent at step 3", 3, 2), ("step 2 closes other attempts", 5, 1), ("not spent at step 4", 5, 1))]


def lists(k): return [()] if k == 0 else [(w,) + r for w in (1, 2) if w <= k for r in lists(k - w)]


def figures():
    """Degrees, blocks under one subkey and blocks under one-time MACs at 64 nonces and 64 attempts, over all lists of steps."""
    net, n = World(), dict(y=1280, w=1536)
    progs = {s: [Program(net, s, (d,) + r) for d in (2, 3) for r in lists(SIDE[s][0] - d)] for s in "yw"}
    degrees = lambda m: [30] + [2 * L - 2 for L in sizes(m)[:3]] + [2 * sizes(m)[3]]
    most = lambda f, pick=lambda s, p: True: sum(64 * n[s] * max(f(p) for p in progs[s] if pick(s, p)) for s in "yw")
    signer, dealer = lambda p: sum(len(o[2]) for o in p.opens), lambda p: 2 * len(p.dealt)
    for text, pick in (("specified", lambda s, p: p.digits == getattr(Form(), s)), ("radix 4, binary step last", lambda s, p: p.digits == RADIX[s]), ("all lists", lambda s, p: True)):
        print("degrees, %s: sum for a signer %d, largest for the dealer %d" % (text, sum(degrees(most(signer, pick) // 16)), max(degrees(most(dealer, pick) // 16))))
    rels = [most(lambda p: len(p.opens), lambda s, p: p.digits == d[s]) // 16 for d in (Form()._asdict(), RADIX)]
    print("seeds of 192 bits: errors in the kernel of the weights of %d or %d seeds, so the term is at least 2^%.1f" % (rels[0] // 192, rels[1] // 192, log2(rels[1] // 192) - 192))
    items = 64 * (1280 * 3 * 2 ** 23 / Q + 1280 + 2560 * 512 / 342 + 3072 * 32 / 18 + 3072 + 118) + 3 * (9 * 2816 + 2304) * 2 ** 23 / Q
    rest = max(13024 + 3 * 8400, 32 * sum(counts(most(dealer) // 16)) + 224 + 6912 + 86 * 64 + 2 * 8400)      # the pad of a part beyond dealt bits, and the draws of proofs, under key A or B
    seed = items + most(lambda p: len(p.dealt) + len(p.masks)) / 8 + rest
    print("AES: under 2^%.1f blocks under one subkey, so s^2 / 2^129 is under 2^%.1f" % (log2(seed / 16) + 0.05, 2 * log2(seed / 16) - 128.95))
    both_ = max(sum(64 * n[s] * (len(p.dealt) + 2 * len(p.opens)) / 8 for s, p in (("y", a), ("w", b))) for a in progs["y"][::7] + progs["y"][-1:] for b in progs["w"][::7] + progs["w"][-1:])
    for lam in (256, 192):
        print("one-time MACs at %d bits: under 2^%.2f blocks in a batch" % (lam, log2((both_ + 52000) / (lam / 8)) + 0.005))


fails = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


figures()
print("honest runs: %d batches in %d forms, 2 with batches side by side, %d that sign over an ideal adder, %d that sign over the whole batch" % (4 * len(FORMS), len(FORMS), len(honest) - len(FORMS) - 4, len(whole_)))
print("rows %d, plays %d, rows with no play found %d" % (len(table_), sum(len(p) for _, _, p in table_), len(idle)))
controls(check, table_, idle, honest, World)
sys.exit(bool(fails))
