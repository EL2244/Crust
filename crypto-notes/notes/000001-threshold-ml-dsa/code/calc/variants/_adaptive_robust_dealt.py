"""Rows on the dealt engines, for adaptive_robust_inputs.py: ROWS, IDLE and HONEST in the form of _inputs_kit.controls."""
from itertools import product

from _adaptive_robust_dealt_keys import *

both = lambda make: [make("packed"), make("pipe")]
each = lambda make, *lists: [make(*x) for x in product(*lists)]
KINDS, F, FAILS = ("packed", "pipe"), (1, 2), ("signature", "request", "refusal")
KEPT = "fresh identity keys, no key of the source"


def apart(kind):
    """Two signed answers of party 1 of different kinds go to a judge."""
    def play(net):
        L, B = dead(net, kind)
        got = [x for x in B["got"][1] if "sig" in x]
        return any(pair(L, 1, a, b) for k, a in enumerate(got) for b in got[:k] if a["kind"] != b["kind"])
    return play

HONEST = [calm("packed"), calm("packed", 2), calm("pipe"), calm("pipe", 2), caught("packed"), caught("packed", 2, 2), caught("pipe"), caught("pipe", 2, 2), recovered(1), recovered(2), complained("key"), complained("item"),
          lambda n: not two_relays(n, cut=False), objector(1, True), objector(2, True), objector(1, False), objector(2, False), *each(crossed, ("item", "key"), F), spared(1), spared(2),
          barred("fresh", 1), barred("friend", 2), barred("empty", 2), barred("itself", 1), barred("unsigned", 2),
          *each(left, ("relay1", "sums1"), F), noticed(1), noticed(2), misfit(1), misfit(2), unshielded("work"), unshielded("pad"), served("path"), served("item"), served("sum"), *each(aside, ("test", "level"), F), second,
          over(1), over(2)]

ROWS = [
    ("form in the purpose", "the form of labels in the purpose: the key", [mixed(1), mixed(2)]),
    ("a process ends with its place", "A, a process ends with its place: the key, from f reads in each of two epochs", [kept_lives(1), kept_lives(2)]),
    (KEPT, "A, fresh identity keys with no key of the source: the key, and an honest party named", [kept_names(1), kept_names(2), kept_frame(1), kept_frame(2)]),
    ("first messages", "first messages and channels are left out: an honest party named", [hellos, lives, lambda n: lives(n, "channel")]),
    ("running hash", "the running hash: an honest party named", [two_relays, lambda n: two_relays(n, 2)]),
    ("same bytes, bare body", "the same bytes for a number with bodies bare of signatures: an honest party named", both(repeat)),
    ("refuse after a failure", "refusals after a failed test: an honest party named", [lambda n: key_complaint(n, 1, True), lambda n: key_complaint(n, 2, True)]),
    ("one message for a view", "one signed message for a view: an honest party named", both(split) + [split("packed", 2), split("pipe", 2)]),
    ("an objection counts as taken", "a message that draws an objection is taken: an honest party counts as silent", [masked(1, [2]), masked(2, [2])]),
    ("unsigned words count as in the base", "unsigned words count as in the base: all honest parties count as silent", [masked(1, [1, 2, 3]), masked(2, [1, 2, 3, 4, 5])]),
    ("objections signed", "the signature of the objector: an honest dealer refuses the objection and counts as silent", [passed_on("unsigned", 1), passed_on("unsigned", 2)]),
    ("objections on links", "objections on links only: an honest dealer refuses the objection and counts as silent", [passed_on("fresh", 1), passed_on("fresh", 2)]),
    ("objections on links", "objections on links only, where another cheater answers: a liar goes free, among seven", [loose("friend", 2)] * 2),
    ("an objection names dealers only", "an objection names dealers only: an honest party outside the list refuses it and counts as silent", [unlisted(1), unlisted(2)]),
    ("an objection names a dealer", "an objection names a dealer: a liar goes free", [loose("empty", 1), loose("empty", 2)]),
    ("receiver in a reply", "the receiver in a reply: an honest coordinator named", both(replies)),
    ("number in a reply", "the number in a reply: an honest coordinator named", [replies("packed", "relays")] * 2),
    ("a number is given once", "a number is given once, also after a refusal, in a block: an honest coordinator named", [replies("pipe", "refused")] * 2),
    ("a number is given once, pace", "the same in a batch, together with pace: an honest coordinator named", [replies("packed", "refused")] * 2),
    ("batches end with the coordinator", "batches end with the coordinator: an honest coordinator named", [replies("packed", "restart")] * 2),
    ("view in a reply, name in a reply", "the view in a reply together with the name: an honest coordinator named", both(lambda k: replies(k, "two"))),
    ("signature of an answer in a batch", "a coordinator tests the signature on an answer: a liar goes free", both(lambda k: free(k, "signature")) + both(lambda k: free(k, "signature", 2))),
    ("kind of an answer in a batch", "and its kind: a liar goes free", [free("pipe", k, f) for k in ("points", "empty") for f in (1, 2)]),
    ("view of an answer in a batch", "and its view: a liar goes free", both(lambda k: free(k, "view")) + both(lambda k: free(k, "view", 2))),
    ("request of an answer in a batch", "and its request field: a liar goes free", both(lambda k: free(k, "request")) + both(lambda k: free(k, "request", 2))),
    ("earlier messages taken", "in a block the party has taken all headers, lists and replies before: a liar goes free", each(skipped, ("test", "reply"), ("signature", "refusal"), F)),
    ("a refusal is no answer", "a refusal is no answer (base): a party that refuses kills the run and goes free", each(refuses, ["packed"], ("relay1", "sums1"), F) + each(refuses, ["pipe"], ["level"], F)),
    ("pace", "pace in a batch (base): a false notice after a failed answer, and a liar goes free", each(late, ["notice"], FAILS, F)),
    ("pace, ends that fit", "pace together with the list of ends that fit (base): false ends after a failed answer, and a liar goes free", each(late, ["ends"], FAILS, F)),
    ("signature on the name, a disclosure is whole", "the signature on the name together with whole disclosures (base): a liar goes free", each(nameless, F, [True])),
    ("a disclosure is whole", "a disclosure is whole (base): a liar goes free, with no seed, or among seven with no leaf between two cheaters", each(seedless, KINDS, F) + each(shielded, ["none"], USES)),
    ("paths in a disclosure", "paths in a disclosure (base): a liar goes free, among seven", each(shielded, ["false"], USES)),
    ("signature on the name", "the signature on the name (base): honest parties count as silent", each(nameless, F, [False])),
    ("signature on a hello", "the signature on a hello (base): the same", each(greeting, F)),
    ("signature on a header", "the signature on a header (base): the same", each(header, KINDS, ["signature"], F)),
    ("hashes in a header", "the hashes of items in a header (base): the same", each(header, KINDS, ["item"], F)),
    ("signature on ends", "the signature on ends (base): the same, on a short list", each(short, KINDS, ["ends"], F)),
    ("signature on a vote", "the signature on a vote (base): the same, on a short list", each(short, KINDS, ["vote"], F)),
    ("count of votes", "the count of votes (base): the same, on a short list", each(short, KINDS, ["none"], F)),
    ("drop on an open objection", "a batch is dropped on an objection with no answer (base): the batch stays open", each(unanswered, F)),
    ("path of a shown leaf", "the path of a shown leaf (base): an honest victim does not recover and its block does not lock, among seven", [stuck("path")] * 2),
    ("item of a shown leaf", "the hash of its item (base): the same", [stuck("item")] * 2),
    ("sum of a shown leaf", "its weighted sum (base): the same", [stuck("sum")] * 2),
    ("record of the judge", "the record of the judge: an honest party named", both(lambda k: forged(k, True)) + [verdicts("record")]),
    ("message signed", "the signature on a message: an honest party named", both(forged)),
    ("one request", "two bodies on one request: an honest party named", [again(1), again(2)]),
    ("bodies differ", "the bodies differ: an honest party named", both(twice)),
    ("verdict signed", "the signature on a verdict: an honest party named", [verdicts("signed"), verdicts("signed", 2)]),
    ("verdict count", "the count of verdicts: an honest party named", [verdicts("count"), verdicts("count", 2)]),
    ("distinct verdicts", "verdicts of distinct parties: an honest party named", [verdicts("twice"), verdicts("twice", 2)]),
    ("accused in a verdict", "the accused in a verdict: an honest party named", [verdicts("accused"), verdicts("accused", 2)]),
    ("digest in a verdict, " + KEPT, "the digest in a verdict, where identity keys are kept: an honest party named", [old_verdicts] * 2),
    ("replay request", "the messages that the accused took: an honest party named", [alter("packed", other_group), alter("packed", other_group, 2)]),
    ("replay request, view of the replay", "the same with the view, in a block: an honest party named", [alter("pipe", other_group), alter("pipe", other_group, 2)]),
    ("the message differs", "a verdict needs a difference: an honest party named", both(lambda k: alter(k, no_change))),
    ("no verdict from a refusing replay", "a replay that lacks an input gives no verdict: an honest party named", both(lambda k: alter(k, no_input))),
    ("objections from the answers", "objections are read off the answers: an honest party named, on an old objection", [objects("old"), objects("old", 2)]),
    ("objections from the answers, no verdict from a refusing replay", "the same with a refusing replay: an honest party named, with the objection left out", [objects("none"), objects("none", 2)]),
    ("the replay forms memory", "the replay forms memory again: an honest party named", [own_tests("complaint"), own_tests("notice"), own_tests("complaint", 2), own_tests("notice", 2)]),
    ("seed signed", "the signature on the seed: an honest party named", both(lambda k: alter(k, false_seed))),
    ("seed under this name", "the seed of this name: an honest party named", both(lambda k: alter(k, old_seed))),
    ("hash of a batch key", "the hash of a batch key: an honest party named", [alter("packed", false_key, 1, "tags"), alter("packed", false_key, 2, "tags")]),
    ("no verdict on a key complaint", "no verdict on a complaint on a key: an honest party named", [key_complaint, lambda n: key_complaint(n, 2)]),
    ("path of a leaf", "the path of a leaf: an honest party named", [leaf_lie("path"), leaf_lie("path", 2)]),
    ("place of a leaf", "the place of a leaf: an honest party named", [leaf_lie("place"), leaf_lie("place", 2)]),
    ("root of the view", "the root that the view names: an honest party named", [leaf_lie("root"), leaf_lie("root", 2)]),
    ("own item", "the hash of the item of the accused: an honest party named", [own_item(1), own_item(2)]),
    ("sum at the accused", "the weighted sum at the accused: an honest party named", [on_victim("own"), on_victim("own", 2)]),
    ("others' item", "the hashes of the items of others: an honest party named", [on_victim("item", 2)] * 2),
    ("sum at the others", "the weighted sum at the others: an honest party named", [on_victim("sum", 2)] * 2),
    ("count of the others", "the count of the others: an honest party named", [on_victim("count"), on_victim("count", 2)]),
    ("kinds that are compared", "only headers, items and terms are compared: an honest party named", [on_victim("kind"), on_victim("kind", 2)]),
]

IDLE = [
    ("names in labels", "the pair and both lives in labels", [copied, mixed(1)]),
    ("fresh identity keys", "fresh identity keys alone", [kept_names(1), kept_frame(1)]),
    ("no key of the source", "the test on keys of the source alone", [kept_names(1), kept_frame(1)]),
    ("digest in a verdict", "the digest in a verdict alone", [old_verdicts]),
    ("rising numbers", "rising numbers", both(skip)),
    ("name in the request", "the name in the request field", both(views)),
    ("number in the request", "the number in the request field", both(views) + both(skip)),
    ("same bytes", "the same bytes alone", both(repeat)),
    ("bare body", "bare bodies alone, in a batch", both(repeat)),
    ("an objection names others", "the bar on an objection to oneself", [loose("itself", 1), loose("itself", 2)]),
    ("name in a reply", "the name in a reply", both(lambda k: replies(k, "two" if k == "pipe" else "calm")) + [replies("packed", "two")]),
    ("view in a reply", "the view in a reply alone", both(lambda k: replies(k, "two"))),
    ("kinds of replies", "kinds of replies apart", both(replies)),
    ("ends that fit", "the list of ends that fit alone, in a batch", each(late, ["ends"], (None, "signature"), F)),
    ("one view", "one view for two bodies", both(views)),
    ("one kind", "one kind, at a judge", both(apart)),
    ("words of lack", "a signed word of lack", [masked(1, [2]), masked(2, [2])]),
    ("task of the replay", "the digest in the task of a replay", both(lambda k: alter(k, other_task))),
    ("view of the replay", "the view in a replay of a dealt engine", both(lambda k: alter(k, other_group)) + [objects("none")]),
    ("replay request", "the running hash in a replay of a block alone", [alter("pipe", other_group), alter("pipe", other_level), alter("pipe", other_level, 2)]),
    ("kind of a disclosure", "the kind of a disclosure", both(lambda k: alter(k, other_kind))),
    ("no verdict on a use", "no verdict on a use", [on_use]),
]
