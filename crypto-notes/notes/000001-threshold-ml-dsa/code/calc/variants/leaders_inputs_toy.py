"""Nunatak with leaders, the form of Part A of proofs/nunatak-wider.md and the form with one dealer, as parties that take messages and make the tests of their tables of inputs
(Tables A to C of proofs/leaders-joined.md, Tables 1 to 3 of proofs/nunatak-wider.md).

Run:  python3 leaders_inputs_toy.py

Seeds, names, marks, pads, tags, Echoes and lists of bare points are real. Pair keys, squares and cubes, adders, link, folds and the check of the engine are ideal, and bits are held as residues.
Honest runs sign at full size for OpenSSL's verifier. Plays run at four coefficients modulo q, apart from two rows that say so. There "the key" means that the rank of the view fixes a sum on the key,
and "a false release" that an honest signer released on false values or on values that no pass of the stock signer gives.
"""
import sys

from _inputs_kit import controls
from _leaders_dealer import APART, apart, one_dealer, replayed
from _leaders_plays import *
from _leaders_proof import summed

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def both(f, *a, **k): return [lambda n, form=form: f(n, form, *a, **k) for form in ("joined", "first") * 2]
def only(f, *a, **k): return [lambda n: f(n, *a, **k)] * 2


print("1. Honest courses at full size, with reuse: attempts, and signatures that OpenSSL accepted")
total = 0
for text, a, k in (("joined, 2 of 3", ("joined", 3, 1, (), (1, 2), 40), {}), ("joined, 3 of 5, lasting keys, stages, turns", ("joined", 5, 2, (1, 2), (1, 3, 4), 40), dict(lasting=True, stages=(2, 2, 2), turns=2)),
                   ("joined, 3 of 6, an outsider signs", ("joined", 6, 2, (1, 2), (1, 2, 6), 40), {}), ("joined, 5 of 9", ("joined", 9, 4, (), (1, 3, 5, 7, 9), 24), dict(lasting=True, sets=[(1, 3, 5, 7, 9)])),
                   ("form of Part A, 3 of 5", ("first", 5, 2, (1, 2), (1, 2, 3), 40), {}), ("form of Part A, 3 of 6, a spare signer", ("first", 6, 2, (1, 2), (1, 5, 6), 40), {}),
                   ("form of Part A, five of seven after a set run", ("first", 7, 2, (1, 2), (2, 3, 4, 6, 7), 40, True), {})):
    tried, done = honest(World(0, (), FULL), *a, **k)
    total += done
    check("%s: %d, %d" % (text, tried, done), done > 0)
done = sum(one_dealer(World(i, (), FULL), "honest") for i in range(5))
check("one dealer, 3 or 4 of 4: 40, %d" % done, done > 0)
print("   in all %d signatures" % (total + done))

print("2. Plays")
J, F, D = "joined", "first", one_dealer
table = (
    ("all report", "A: reports of all holders: a key that only one honest holder stores is published", only(published, "alone")),
    ("reported profile", "A: profile and list of a report: a key at a smaller f is published", only(published, "small")),
    ("reported origin", "A: origin of a report: a key on a dealt set-up is published", only(published, "dealt")),
    ("public key", "A: the key hashes to tr: another key is published", only(published, "other")),
    ("admitted", "B: an admitted set-up: the key, beside strangers", only(strangers, J)),
    ("salt", "B, 1: the own salt: the key, by a replay after a restart", both(twice, "replay")),
    ("S admitted", "B: an admitted S: a false release, on a short or repeating list", only(listed, J, (1, 3)) + only(listed, J, (1, 1, 2, 3))),
    ("leaders", "B, 1: f distinct leaders: the key", both(leaders, (1, 1)) + both(leaders, (1,))),
    ("held", "B, 1: a signer holds a reused nonce: the key, after a restart", both(twice, "restart")),
    ("same S", "B, 1: the same S: the key", both(twice, "sets")),
    ("same g", "B, 1: the same g: a false release", both(released, "g")),
    ("addresses", "B: wires by their addresses: the key", only(twice, J, "wires")),
    ("approvers", "B: distinct approvers outside S: a signature on one honest approval", only(unasked, J, "same")),
    ("widths", "B, 1: widths from the record: s2, by least squares", both(unmasked, "widths")),
    ("nine sums", "B, 1: nine sums for the link: a false release", both(released, "arc")),
    ("masks read the name", "B, 1: masks for one name: s2, by least squares", both(unmasked, "same")),
    ("own verdict", "B, 1: the own verdict: a false release", both(false_batch, "split")),
    ("a pass keeps marks", "B, 1: a pass keeps marks: the key", both(twice, "late")),
    ("approval", "C: an approval: a signature that nobody approved", both(unasked, "none")),
    ("approval names the key", "C: for this key: the same", only(unasked, J, "key")),
    ("approval names the context", "C: for this context: the same", both(unasked, "context")),
    ("an approver holds the approval", "C: an approver holds it: a signature on one honest approval", only(unasked, J, "blind")),
    ("approvers vouch", "C: MACs of approvers: the same", only(unasked, J, "mute")),
    ("approval names in order", "C: sender and receiver in order: the same", only(unasked, J, "mirror")),
    ("once", "C: each step once: the key", both(twice, "messages")),
    ("S from memory", "C: S from memory: a false release", both(listed, (1, 3), True)),
    ("form", "C: the form of a reply: a false release, on an empty sum", both(released, "empty")),
    ("tag on w1", "C: the tag on w1: a false release", both(released, "w1")),
    ("T1", "C: (T1): a false release", both(released, None, 30)),
    ("T2", "C: (T2): a false release", both(released, None, 40)),
    ("T2 on all stages", "C: (T2) on all stages: a false release", only(released, J, None, 80, stages=(1, 1))),
    ("T3", "C: (T3): a false release", both(released, None, 120)),
    ("tag on psi", "C: the tag on (psi, psi'): a false release", both(released, "force")),
    ("spend", "C: step 3 marks the nonce: the key", both(twice, "spent")),
    ("close others, free at step 3", "C: step 1 closes others, with the mark at step 3: the key", both(twice, "both")),
    ("free at step 1, free at step 3", "C: the mark at steps 1 and 3: the key", both(twice, "late")),
    ("Verify", "C: Verify at the coordinator: a triple that has no encoding goes out", both(invalid)),
    ("pads", "pads: the key, on two messages", both(lambda *a: any(split(*a) for _ in range(3)), "key")),
    ("message in pads", "the message in pads: w1 opens on two messages", both(split, "top")),
    ("message in pads", "the same, at full size: all of s1, from releases on two messages", both(blended)),
    ("name in pads", "the name in pads: sums on a tag key", only(tagged, "tag")),
    ("attempt in pads", "the attempt in pads: the same", only(tagged, "attempts")),
    ("receiver in pads", "the receiver in pads: the same", only(tagged, "tag")),
    ("own term", "the own term stays: the same", only(tagged, "tag")),
    ("one element", "a tag as one element: the key", only(tagged, "key")),
    ("whole request", "1: the name hashes the whole request: the key, with a spare signer", only(unseen, "request")),
    ("preparers", "1: 2f + 1 preparers: a false release", only(false_batch, F, "few")),
    ("S size", "1: T signers: a false release", only(listed, F, (1, 3))),
    ("S rises", "1: S rises: a false release", only(listed, F, (1, 1, 2, 3))),
    ("same leaders", "1: the same leaders: a false release", only(released, F, "leaders")),
    ("own entry", "1, 2: own entries: a false release, rho or t", only(false_batch, F, "own") + only(false_key, "own", "rho") + only(false_key, "own", "t")),
    ("echo", "1, 2: the MACs of an Echo: a false rho or t", only(false_key, "split", "rho") + only(false_key, "split", "t")),
    ("echo all", "1, 2: from all others: a false t", only(false_key, "cheaters", "t")),
    ("echo names", "1, 2: both names in order: a false release or t", only(false_batch, F, "reflect") + only(false_key, "reflect", "t")),
    ("echo digest", "1, 2: the digest: a false rho or t", only(false_key, "split", "rho") + only(false_key, "split", "t")),
    ("coin", "1: coins from the own digest: the key at this size", only(unseen, "coins")),
    ("after an Echo", "1: bare points after an Echo: the key at this size", only(unseen, "views")),
    ("list once, own stage", "1: each list once, with its own stage: the key", only(repeated)),
    ("degree", "1, 2: degree f: a false release, rho or t", only(false_batch, F, "degree") + only(false_key, "degree", "rho") + only(false_key, "degree", "t")),
    ("zero", "1, 2: the value of a list: a false release, or a false key after a resharing", only(false_batch, F, "zero") + only(reshare, "off")),
    ("vouchers", "1: f + 1 MACs at a spare signer: a false release", only(false_batch, F, "none")),
    ("distinct vouchers", "1: of distinct preparers: the same", only(false_batch, F, "again")),
    ("vouch after the verdict", "1: given after the verdict: the same", only(false_batch, F, "early")),
    ("keys in echo", "2: set keys in the first Echo: unequal keys are stored", only(unequal)),
    ("key steps once", "2: each step of a run once: the same", only(unequal, "swap")),
    ("key steps in order", "2: the steps of a run in order: the same", only(unequal, "skip")),
    ("key steps in order, echo stage", "2: the order, with the stage of an Echo: a false key is stored after a resharing", only(reshare, "skip")),
    ("members' keys", "2: pair keys of a set run from the record: the key, beside strangers", only(strangers, F)),
    ("committee", "2: an approved committee: the key", only(reshare, "strangers")),
    ("enterers' keys", "2: keys of enterers from the record: the key, at one sum in each of four runs", only(ghosts)),
    ("f of a resharing", "2: f from the record: the key", only(reshare, "degree")),
    ("enterers", "2: 2f + 1 enterers: a false key is stored", only(reshare, "few")),
    ("enterers echo", "2: enterers join the Echoes: the same", only(reshare, "shift")),
    ("t in the name", "2: rho and t in the name: a false t is stored", only(reshare, "t")),
    ("old kid in the name", "2: the old kid in the name: a shifted key is stored", only(mixed)),
    ("origin of a resharing", "2: the origin of a resharing: a key from a hostile committee is published", only(reshare, "hostile")),
    ("old parties in the name", "2: all old parties in the name: a key from a hostile list is published", only(inner, "direct")),
    ("no report of a set run", "2: no report of a set run: the same", only(inner)),
    ("no resharing from a set run", "2: no resharing from a set run: the same", only(inner, True)),
    ("dealer S", "3: T signers, rising: a false release", only(D, "short") + only(D, "repeat")),
    ("pair pads", "3: pads from pair keys: a sum on the key in key generation, to two signers", only(D, "view of signers")),
    ("pair pads", "3: the same, at full size: all of s1, to two signers, from releases on two messages", only(apart)),
    ("group pads", "3: pads from the group key: the key, to the dealer", only(D, "view of the dealer")),
    ("group tag", "3: the group tag: a false release", only(D, "shift") + only(D, "seed")),
    ("group pads on tags", "3: its pads: the same", only(D, "scale")),
    ("message in the dealer's form", "3: the message in all pads: a false release, beside the dealer, or at one of two honest signers beside two cheaters", only(D, "messages") + only(D, "mixed")),
    ("attempt in group labels", "3: the attempt in labels under the group key: a false release", only(replayed)),
    ("dealer tag", "3: the dealer's tag: a false release", only(D, "cheaters") + only(D, "seed of cheaters")),
    ("eta against its seed", "3: eta against its seed: a false release", only(D, "other eta")),
    ("proof of signers", "3: the signers' proof: a false sum passes", only(summed, "plain")),
    ("coin in turn", "3: a coin after its level: the same", only(summed, "early")),
    ("pair after the coin", "3: the last pair after the last coin: the same", only(summed, "ahead")),
    ("tag on the pair", "3: the tag on the last pair: the same", only(summed, "shift")),
    ("a key for each sum", "3: a key for each sum of the pair: the same", only(summed, "both")),
    ("own digest", "3: the own digest: a false release", only(D, "late bits")),
    ("syndromes", "3: syndromes: shares off the degree are stored", only(D, "off degree")),
    ("difference", "3: the difference: a shifted key is stored", only(D, "other value")),
    ("dealer MAC", "3: the dealer's MAC: a false t is stored", only(D, "padded t")),
    ("both parts", "3: both forms of the dealer's parts: a false rho or t is stored", only(D, "false rho") + only(D, "false t")),
)
others = only(led, (3, 1)) + only(led, (2, 3)) + only(led, (1, 2))
idle = (
    ("free at join", "the mark at the request", both(twice, "spent")), ("free at step 1", "the mark at step 1 alone", both(twice, "late")), ("free at step 3", "the mark at step 3 alone", both(twice, "late") + both(twice, "both")),
    ("close others", "the close in step 1 alone", both(twice, "both")), ("nonce once", "one attempt for a nonce", both(twice, "pair")), ("same key", "the same key and set-up", only(twice, J, "key")),
    ("leaders prepare", "leaders among the preparers", both(aside, "out") + only(aside, J, "outsider")),
    ("held at helpers", "the memory of targets that do not sign", only(twice, J, "helpers")), ("drop at fail", "the drop at fail", both(twice, "failed")), ("replies in pads", "replies in pads", both(split, "replies")),
    ("same leaders", "the same leaders on the joined form", others), ("same leaders, owners", "the same, with the owners in addresses", others),
    ("list once", "each list once alone", only(repeated) + only(repeated, False)), ("own stage", "the own stage of a list alone", only(repeated) + only(repeated, False)),
    ("echo stage", "the stage of an Echo alone", only(stale) + only(reshare, "skip")), ("key steps in order", "the order alone, on a skipped test of degree", only(reshare, "skip")), ("members, preparers", "the sizes of a set run and of its batches, beside T", only(small_set)),
    ("group echo", "the Echo on a group key", only(D, "two keys")),
)
runs = [lambda n: honest(n, J, 5, 2, (1, 2), (1, 3, 4), 8, turns=2, lasting=True, stages=(1, 1))[1], lambda n: honest(n, J, 6, 2, (1, 2), (1, 2, 6), 8)[1], lambda n: honest(n, F, 6, 2, (1, 2), (1, 5, 6), 8)[1],
        lambda n: honest(n, F, 7, 2, (1, 2), (2, 3, 4, 6, 7), 8, True)[1], lambda n: reshare(n, "honest"), lambda n: published(n, "honest"), lambda n: D(n, "honest"), lambda n: reshare(n, "known"), lambda n: summed(n, "honest")]
controls(check, table, idle, runs, World)
for text, counts in (("the message in pads", BLENT), ("pads from pair keys, with one dealer", APART)):
    print("   s1 without %s: %s" % (text, ", ".join("%d releases in %d attempts" % x for x in counts)))
print("   %d rows with %d plays, and %d idle rows with %d" % (len(table), sum(len(r[2]) for r in table), len(idle), sum(len(r[2]) for r in idle)))
sys.exit(1 if bad else 0)
