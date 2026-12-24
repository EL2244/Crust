"""A toy of Rime in turns. Its parties take messages and make the tests of Tables A and B in proofs/rime-in-turns.md, but for those that _rime_turns_parties.py names. It also runs a form with bound turns and two forms with late cells, with tests, honest runs and plays of their own.

Run: python3 rime_turns_toy.py   (about four minutes)
Honest runs sign for a stock verifier. Each play must fail under all rules and work with the rule of its row dropped. Each row has three seeds.
"""
import sys

from _inputs_kit import controls
from _rime_turns_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(name, key, T, form, schedule, S, K, messages, how=None):
    net = Net(len(name))
    w = World(net, key, T, form, schedule)
    r = Relier(net, "relying party")
    r.pid = w.d.pid
    pk, (sets, weights) = r.take(data=w.data, acks=w.acks), turn_weights(sorted(w.d.work), [int(i in S) for i in range(w.d.N)])
    good = changed = sessions = 0
    for m in range(messages):
        msg, W = b"message %d" % m, sets[np.searchsorted(np.cumsum(weights), (m * 0.6180339887) % 1 * 0.999999)]
        if m == messages // 2:      # all parties restart from their seeds and the recovery data
            sent, w.p = [p.sent for p in w.p], [x.recover(w.data) for x in w.m]
            for p, n in zip(w.p, sent):
                p.sent = n
        w.allow(S, msg)
        sig, n = how(w, S, W, msg) if how else signs(w, S, W, msg, K, 60, careful=True)
        good, changed, sessions = good + stock_verify(PS, pk, CTX, msg, sig), changed + stock_verify(PS, pk, CTX, msg + b"!", sig), sessions + n
    kb = [round(w.p[i].sent / messages / 1000, 1) for i in S]
    check(f"{name}: {good} of {messages} verify, {changed} on a changed message; {sessions / messages:.2f} sessions of {K}; kB of a signer {min(kb)} to {max(kb)}",
          good == messages and not changed and not [x for x in net.refused if x[2] != "key check"])
    return good


three = lambda play, *a, **k: [lambda n: play(n, *a, **k)] * 3
forge, key, stall = "a forgery", "the lacked piece", "no session signs"
TABLE_ROWS = (
    ("cover", "each set of f lies in a block: all pieces show", three(uncovered)),
    ("some workers", "a worker set exists: " + stall, three(no_workers)), ("sizes", "T is at most N: " + stall, three(sized_badly, 6)), ("sizes", "f is under T: " + stall, three(sized_badly, 1)),
    ("row L", "the L of the row: none of 12 sessions signs", three(other_row, "L")), ("row f", "the f of the row: the same", three(other_row, "f")),
    ("distinct keys", "distinct keys, where one party runs and recovers at both places: " + forge, three(twin)),
    ("all sets", "estimates on all sets of f only: " + forge, three(from_seeds, False)), ("all sets, row N", "the same on five teams, with the N of the row: " + forge, three(from_seeds, True)),
    ("pair tag, pair ids", "tag and identifier of a pair with an empty deal: " + forge, three(swapped, False)), ("certified, acknowledged", "all N certifications and all N acknowledgements: " + forge, three(swapped, True)),
    ("trusted description, mac first", "Recover on a stored place and box tests the description, and its mac before (V1): foreign data cost a walk over all sets", three(walked, "party")), ("pid first", "a relying party tests pid before (V1): the same", three(walked, "relier")),
    ("place of repair", "a repair names a party: the lacked piece", three(repaired, 5)), ("confirmed", "the caller's word in (V19): the same", three(repaired, 3)),
    ("key check", "the key check on each worker set: an answer on a long share", three(long_share, "key")),
    ("by gid", "approvals are filed by gid: " + forge, three(two_keys, "other")), ("form", "the form from the description: " + forge, three(quorum, "form")), ("numbers", "T from the description: " + forge, three(quorum, "T")),
    ("range K", "K is at most that of the row: flags on 40 attempts", three(many, "K")),
    ("approver approves", "(A2): " + forge, three(quorum, "none")), ("worker approves", "(V14): " + forge, three(quorum, "worker")), ("own mu", "mu from the approved pair: " + forge, three(quorum, "mu")),
    ("mu in ap", "mu in ap: " + forge, three(quorum, "old")), ("sender", "the sender in the counter: " + forge, three(quorum, "mirror")), ("gate", "the gate: " + forge, three(quorum, "none")),
    ("gate", "the gate of an opener: " + forge, three(late_short, "opener")),
    ("once", "a state serves once: " + key, three(reused)), ("worker set", "W is a worker set: an answer on a long share", three(long_share, "alone")),
    ("worker set", "the same, on a list that holds one party twice: the lacked piece modulo 2", three(listed_twice)), ("size", "S has T parties: " + forge, three(quorum, "small")),
    ("members", "S holds each party once: " + forge, three(quorum, "repeat")), ("members, held", "S lies in 1 to N, and no key reads as zeros: " + forge, three(quorum, "ghost")),
    ("own cm", "(V13): an answer with no approver, on a challenge known ahead", three(chosen, "own cm")), ("own sd", "(V15) on the own seed: the same", three(chosen, "own sd")),
    ("opens", "(V15) on other seeds: an answer on a late pad", three(chosen, "pad")),
    ("Sign keeps list", "Sign reads the kept list: the same", three(chosen, "list")), ("Sign keeps W", "Sign reads the kept W: " + forge, three(other_workers)),
    ("Sign keeps sum", "Sign reads the kept sum: an answer on a late sum", three(chosen, "sum")), ("Sign keeps mu", "Sign reads the kept mu: " + forge, three(quorum, "kept mu")),
    ("Sign keeps S", "Sign reads the kept S: " + forge, three(quorum, "kept S", "tags")), ("approval keys", "tags in Sign: " + forge, three(quorum, "none", "tags")),
    ("approval keys", "tags at a remote worker: " + forge, three(quorum, "pair", "tags")), ("estimates on W", "estimates are weighed by W: a test on a long vector", three(weighed)),
    ("own flag", "a response needs its flag: an answer on a rejected attempt", three(many, "flag")),
    ("names nobody", "a failed opening names nobody, gates: an honest worker is named", three(framed, "gates")), ("names nobody", "the same with tags", three(framed, "tags")),
    ("names nobody", "the same in bound turns", three(framed, "bound")),
    ("drop keys", "a coordinator drops kept keys at a failure, gates: " + stall, three(stale, "gates")), ("drop keys", "the same with tags", three(stale, "tags")),
    ("offer once", "an approver uses up its offer: " + key, three(copied, "again")), ("approver handle", "its handle stands at its rank: " + key, three(copied, "handle")),
    ("approver new handle", "its next handle is new: " + key, three(copied, "stuck")), ("mu in lk", "mu in lk: " + forge, three(bound_short, "old")), ("ssid in lk", "ssid in lk: " + key, three(copied, "ssid")),
    ("S in lk", "S in lk: " + key, three(shifted, "lk")), ("hds in lk", "hds in lk: " + key, three(copied, "hds in lk")), ("kept S", "S is the kept one: " + key, three(copied, "kept S")),
    ("S in tk", "S in tk: " + key, three(copied, "S in tk")), ("hds in tk", "hds in tk: " + key, three(copied, "hds in tk")), ("approver tags", "tags of approvers: " + key, three(copied, "tags")),
    ("approver gates", "gates of approvers: an answer on a challenge known ahead", three(copied, "gates")), ("own handle", "a worker's handle stands at its rank: a nonce meets two challenges", three(beside, "handle")),
    ("hds in ssid", "hds in ssid: the same", three(beside, "hds")), ("S in ssid", "S in ssid: the same", three(shifted, "ssid")), ("worker tags", "tags of workers: the same", three(beside, "tags")),
    ("late f", "late cells need f = 1: none of 12 sessions signs", three(late_stuck)),
    ("late f, masks on W", "late cells need f = 1, and masks read W: " + forge, three(late_three)), ("holder keys", "a holder tests the keys: " + forge, three(late_short, "holder")), ("cell digests", "cells meet their digests: an answer on late cells", three(late_chosen, "cells")),
    ("opener in W, masks on W", "the opener lies in W, and masks read W: the lacked piece modulo 2", three(outsider_opens)),
    ("other number, masks on W", "the holder is not told its own number, and masks read W: the same", three(outsider_opens, 1)),
    ("own number, masks on W", "the number at the opener is its own, and masks read W: the same", three(told_number)),
    ("own place", "W holds the holder, first form: a set flag on a long vector", three(outsider_holds, "late at pass")), ("own place", "the same in the second form", three(outsider_holds, "late at call")),
    ("own place", "W holds the opener, second form: the same", three(opener_outside)),
    ("opener sd", "the opener's own seed, second form: a set flag with no approver, on a challenge that the coordinator picks", three(late_chosen, "early")),
    ("filter", "the filter: a set flag on a challenge outside it", three(late_chosen, "filter")), ("same challenge", "cells give the tested challenge: " + forge, three(late_chosen, "mu")),
    ("holder cm, challenge in masks", "sd opens cm, and masks read the challenge: sums on the lacked piece modulo 2", three(late_split, "cm")),
    ("sw in ssid, challenge in masks", "sw in ssid, and masks as above: the same", three(late_split, "sw")), ("own digests, challenge in masks", "own digests, and masks as above: the same", three(late_split, "digests")))
sixes = list(combinations(range(6), 5))
IDLE = (
    ("four corrupt", "f at most 4", three(short, T=6, C=range(5), S=tuple(range(6)), W=tuple(range(6)), f=5, N=6, row="6 of 6", bound=(1, 1), blocks=sixes)),
    ("no redraw", "N above f + 1 on Gaussian pieces", three(short, T=2, S=(0, 1), N=2, row="2 of 2 gauss", dist="gauss", bound=(1, 1), blocks=singles(2))),
    ("row dist", "the distribution of the row", three(short, "four", 5, (0, 1), (0, 1, 2, 3, 4), (0, 2, 3), row="four blocks gauss") + three(short, "four", 5, (0, 1), (0, 1, 2, 3, 4), (0, 2, 3), dist="gauss")),
    ("row N", "the N of the row alone", [lambda n: World(n, "estimates", 5, N=6, blocks=list(combinations(range(6), 2)), bound=(4, 1)).ok] * 3),
    ("flags first", "flags with estimates", three(short, "estimates", 5, (0, 1), (0, 1, 2, 3, 4), (0, 1, 2), schedule="masked")), ("distinct blocks", "distinct blocks", three(doubled)),
    ("pair tag", "the tag alone", three(swapped, False)), ("pair ids", "the identifier alone", three(swapped, False)), ("held", "the refusal of unheld keys alone", three(quorum, "ghost")),
    ("approver W", "a worker set in Approve", three(quorum, "wide W")), ("not in W", "an approver outside W", three(quorum, "own W")), ("gid in ap", "gid in ap", three(two_keys, "carry")),
    ("names in gate", "ssid, S and W in the gate", three(gates_twice)), ("own place", "W holds the worker at Reveal", three(outside)), ("holds W", "S holds W", three(quorum, "apart")),
    ("two with tags", "tags for two workers", three(quorum, "pair")), ("four wanted", "four responses at most", three(many, "four")),
    ("sets at Commit", "(V12) at Commit", three(bound_short, "small")), ("approver S", "the tests on S in Approve", three(copied, "approver S")), ("kept W", "the kept W", three(copied, "kept W")),
    ("W in tk", "W in tk", three(copied, "W in tk")), ("K in tk", "K in tk", three(copied, "K in tk")), ("W in lk", "W in lk", three(copied, "W in lk")),
    ("role", "the kept role", three(late_short, "role")), ("other number", "another number than its own at the holder, alone", three(outsider_opens, 1)), ("opener sd", "the opener's own seed in the first form", three(late_short, "opener")),
    ("opener in W", "the opener in W alone", three(outsider_opens)), ("own number", "the own number at the opener alone", three(told_number)), ("masks on W", "masks on W alone", three(outsider_opens) + three(outsider_opens, 1) + three(told_number)),
    ("holder cm", "the test of cm alone", three(late_split, "cm")), ("sw in ssid", "sw in ssid alone", three(late_split, "sw")), ("own digests", "own digests alone", three(late_split, "digests")),
    ("challenge in masks", "the challenge in masks alone", [lambda n, h=h: late_split(n, h) for h in ("cm", "sw", "digests")]),
    ("certified", "the certifications alone", three(swapped, True)), ("acknowledged", "the acknowledgements alone", three(swapped, True)),
    ("mac first", "the mac before (V1) alone", three(walked, "party")), ("trusted description", "the test of the description in Recover alone", three(walked, "party")))

total = sum((honest("3 of 5, one corrupt, five points, gates", "five", 3, "gates", "flags", (0, 2, 4), 3, 90), honest("5 of 5, two corrupt, four blocks, gates", "four", 5, "gates", "flags", (0, 1, 2, 3, 4), 6, 60),
             honest("5 of 7, two corrupt, Fano plane, gates", "Fano", 5, "gates", "flags", (0, 1, 2, 3, 5), 8, 60), honest("5 of 7, tags, masked", "Fano", 5, "tags", "masked", (0, 1, 2, 3, 5), 8, 20),
             honest("3 of 5, tags, two workers save a round", "five", 3, "tags", "flags", (0, 2, 4), 8, 20, paired), honest("4 of 5, three teams, bound turns", "teams", 4, "bound", "flags", (0, 1, 2, 4), 4, 20),
             honest("17 of 25, seven teams, Gaussian pieces, gates", "25", 17, "gates", "flags", tuple(range(17)), 6, 20), honest("5 of 5, estimates, gates", "estimates", 5, "gates", "flags", (0, 1, 2, 3, 4), 6, 20),
             honest("3 of 5, late cells, first form", "five", 3, "late at pass", "flags", (0, 2, 4), 6, 20, lambda w, S, W, m: late(w, S, *W, m)),
             honest("3 of 5, late cells, second form", "five", 3, "late at call", "flags", (0, 2, 4), 6, 20, lambda w, S, W, m: late(w, S, *W, m))))
print("signatures in all:", total)
controls(check, TABLE_ROWS, IDLE, [lambda n, x=x: not stale(n, x) for x in ("gates", "tags", "bound")] + [lambda n: repaired(n, 0) is False, stored, lambda n: other_row(n, "own") is False and not n.refused, lambda n: none_binds(five(n)) is False])
shown = {form: sum(bool(reused(Net(n), True, form)) for n in range(3)) for form in ("gates", "tags", "bound")}
check("a copied worker under all rules shows the lacked piece in %(gates)d, %(tags)d and %(bound)d of 3 plays with gates, with tags and in bound turns" % shown, shown == dict(gates=3, tags=3, bound=0))
period = sum(bool(copied(Net(n), "period")) for n in range(3))
check("in bound turns a copied worker beside an approver whose source has period two shows the lacked piece under all rules in %d of 3 plays" % period, period == 3)
print("rows with plays: %d, idle rows: %d; tests of the base with no play:" % (len(TABLE_ROWS), len(IDLE)), ", ".join(sorted(BASE)))
sys.exit(1 if bad else 0)
