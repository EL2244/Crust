"""Certificates with fewer bytes: holders and judges take the messages of a batch and make its tests, with the one-time signatures of section 3 of proofs/certificates.md, and plays drop rules.
From the load on, the coordinator makes most tests, tests the messages of the load, and forms challenge and public test. Ten rows drop a rule of the base form.

Run: python3 certificates_cheaper_inputs.py   (a few minutes)
Real: keys over F_q[Z]/(Z^6 - 10), dealings with roots, tests of degree and of layouts, shows under covers, the check with a fold and cross terms, the lock, both rows of the load, MAC tests,
Winternitz trees, disputes and judges. Ideal: links, ML-DSA signatures, set-up, the engine's random sharings, covers, coins and circuit, bindings, the public test and the verifier.
Small: rows have 4, 20, 24 and 12 values, so twenty sums fix the key, and one fold of four chunks brings each product to one entry. Signed digests have 32 bits. The test of degree and the
public test read one value modulo q. All signers are helpers, and a test that fails before the lock ends the batch with no opening.
"""
import sys

from _cert_cheap_late import late_falls, true_claim
from _cert_cheap_plays import *

G_ROWS = [
    ("count of helpers", "count of helpers: the key with one fewer", [fewer_helpers]),
    ("count of helpers, count at the judge", "the same with the count at the judge: an honest signer is named with one more", [more_helpers]),
    ("own tree", "own tree in the lists: an honest signer is named", [foreign_tree(True)]),
    ("tree from the seed", "tree from the seed: an honest signer is named", [tree_from_kappa]),
    ("own masks", "masks of its own for each claim: row 4 of a failing attempt leaves", [found_key(True)]),
    ("constant key on row 2", "a constant key on the tag shares of row 2: the key", [unequal_slots(False)]),
    ("degree of keys, fit of the masked key", "degree f of keys with the fit of the masked key, two corrupt helpers among six: the key", [key_off_degree(6, 2)]),
    ("sharings of the check in the test of degree", "sharings of the check in the test of degree: late falls pass a false correction (a model with no messages)", [late_falls]),
    ("sixth value", "all six values in step 4: the key", [unequal_layouts("sixth")]),
    ("each set", "each set in step 4: the key", [unequal_layouts("set")]),
    ("key of row 2 in step 4", "the key on tag shares of row 2 in step 4: the key", [unequal_slots(True)]),
    ("cover on other slots", "covers random on other slots: the key", [bare_slots]),
    ("cover by part", "covers by part: the key", [whole_set]),
    ("first coin after the replies, echo before the first coin", "the first coin only after the replies, with the echo on them: an honest signer is named", [false_correction("gamma")]),
    ("hand-off in the check", "hand-off in the check: an honest coordinator is named", [false_hand_off]),
    ("masks of all signers", "masks of all signers: the key, and row 4 of a failing attempt leaves", [known_mask, found_key(False)]),
    ("masks on pads", "masks on the pads of a claim: the key", [bare_pads]),
    ("second coin after the replies, echo before the second coin", "the second coin only after the replies, with the echo on them: an honest signer is named", [false_correction("zeta")]),
    ("own list", "own list: an honest signer is named", [false_correction("own")]),
    ("fit of the masked key", "fit of the masked key: an honest signer is named", [false_correction("K")]),
    ("fit of the masked mask", "fit of the masked mask: an honest signer is named", [false_correction("Y")]),
    ("fit of the masked pad", "fit of the masked pad: an honest signer is named", [false_correction("W")]),
    ("equation", "the equation: an honest signer is named", [false_correction("none")]),
    ("count of coefficients", "count of coefficients of the second row: an honest coordinator is named", [second_mask("long")]),
    ("slots of the second row", "slots of the second row: an honest coordinator is named", [second_mask("true")]),
    ("second row at a helper", "second row at a helper: an honest coordinator is named", [second_mask("best")]),
    ("place of an attempt", "place of an attempt: the key", [one_place]),
    ("leaf of a round", "a leaf for each round: an honest signer is named", [two_signatures(False)]),
    ("stored bytes, formed randomizer", "stored bytes with the formed randomizer: an honest signer is named", [two_signatures(True)]),
    ("randomizer", "the randomizer, with shares told: an honest signer is named", [collision]),
    ("tree from dg", "name and root from dg: an honest signer is named", [foreign_tree(False)]),
    ("signature on dg", "signature on dg: an honest signer is named", [opened_seed]),
    ("steps of the own form", "no step of another form: the key", [foreign_step]),
    ("form at a party", "form at a party: a key opens on a false sum, and nobody is named", [task_form]),
    ("form at the judge", "form at the judge: an honest signer is named", [other_form]),
    ("hashes of the second points", "hashes of the second points: an honest signer is named", [false_points]),
    ("second weights from the signed coin", "weights of the second row from the signed coin: an honest signer is named", [told_weights]),
    ("slot at the judge", "slot at the judge: an honest signer is named", [other_slot]),
]
G_IDLE = [
    ("count at the judge", "the count at the judge alone", [more_helpers]),
    ("first coin after the replies", "the wait of the first coin for the replies alone", [false_correction("gamma")]),
    ("echo before the first coin", "the echo before the first coin alone", [false_correction("gamma"), false_correction("gamma", "views")]),
    ("second coin after the replies", "the wait of the second coin for the replies alone", [false_correction("zeta")]),
    ("echo before the second coin", "the echo before the second coin alone", [false_correction("zeta"), false_correction("zeta", "views")]),
    ("degree of keys", "the degree of keys alone", [key_off_degree(6, 2)]),
    ("degree of keys, fit of the masked key", "the degree of keys with the fit of the masked key, at one corrupt helper among five", [key_off_degree(5, 1)]),
    ("stored bytes", "stored bytes alone", [two_signatures(True)]),
    ("formed randomizer", "the formed randomizer alone", [two_signatures(True)]),
    ("member of S", "the sender in S", [foreign_tree(True, 2), foreign_tree(False, 2)]),
    ("leaf and height at a reader", "leaf and height at a reader", [other_leaf]),
]
BASE_ROWS = [
    ("no ask after the lock", "no ask after the signature on dg: the key, and a forged message names an honest signer", [late_ask]),
    ("a complaint is judged", "a complaint by the judge's rule at the coordinator: the load ends on a certificate that names nobody", [junk_complaint]),
    ("a certificate is judged", "a signer's certificate by the judge's rule at the coordinator: the batch ends on a certificate that names nobody", [true_load, true_sum]),
    ("signatures on the load", "signatures on the load at the coordinator: an honest signer refuses to go on, and nobody is named", [false_load("signature")]),
    ("signed shares and rows", "signed shares and rows at the coordinator: the load ends on a certificate that names nobody", [second_mask("true", spoil=x) for x in (("delta", "sig"), ("piece", "sig"), ("piece", "chi"))]),
    ("own coin at the coordinator", "the own coin at the coordinator: the load ends on a certificate that names nobody", [other_coin(("row", "row2"))]),
    ("slots of the first row", "slots of the first row: an honest coordinator is named", [false_load("share", LEAD)]),
    ("own coin at a holder", "the own coin at a helper: an honest helper is named", [other_coin(("row2",), 1, (5, LEAD))]),
    ("challenge at the coordinator", "the own challenge at the coordinator: it is named, or an honest signer refuses its sums", [other_challenge(5), other_challenge(1)]),
    ("public test at the coordinator", "the public test at the coordinator: a cheater ends each attempt and owes nothing", [false_rejection]),
]


def bump(x): return (x[0] + 1) % Q, x[1]
def lying(a): return {("round", {1: 1, 2: 2, 3: 2, 4: 3}[a]): lambda b: b | dict(rows=b["rows"] | {a: bump(b["rows"][a])})}


def honest(N, f, k, form, NH, B, S):
    def run(n):
        l = Lead(n.setup(N, f, k, form, NH), B, S=S).prepare().loads()
        out = [(a, l.attempt(a, b"m")) for a in range(B)]
        return any(o for _, o in out) and all(n.verify(l.id, a, b"m", o["c"], o["z"]) if o else not n.passes(l.id, a, b"m") for a, o in out)
    return run


def liar(want, S=(1, 5), **kw): return play(lambda n: named(n, lambda: [(l := lead(n, S=S, **kw).prepare().loads()), [l.attempt(a, b"m") for a in range(6)]]) == want)


HONEST = [honest(5, 1, 2, FORM, 5, 12, (1, 5)), honest(6, 1, 1, FORM, 5, 6, (2, 4)), honest(7, 2, 2, FORM, 7, 6, (1, 2, 7)), honest(6, 1, 2, FORM[:2], 6, 8, (1, 6))]
LIES = [liar(5, bad=(5,), lies={5: lying(a)}) for a in ROWS] + [second_mask(x, 5) for x in ("true", "best")] + [false_load("share", 5), other_coin((), 5)] + [liar(LEAD, lie={("sum", a): bump}) for a in ROWS] + [liar(LEAD, lie=dict(dsum=lambda x: (x + 1) % Q))] + [liar(5, S=(1, 2), bad=(5,), lies={5: dict(complain=1)})]

if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])
    check("10 is no square and no cube modulo q", pow(10, (Q - 1) // 2, Q) != 1 and pow(10, (Q - 1) // 3, Q) != 1)
    check("each lie names its author: %d" % len(LIES), all(p(World(i)) for i, p in enumerate(LIES)))
    check("a true claim passes in the model of late falls", true_claim(World(0)))
    controls(check, G_ROWS + BASE_ROWS, G_IDLE, HONEST, World)
    print("rows: %d on the load with %d plays, %d on the base form with %d plays, %d idle" % (*[x for t in (G_ROWS, BASE_ROWS) for x in (len(t), sum(len(r[2]) for r in t))], len(G_IDLE)))
    print("all pass" if not bad else "FAILED")
    sys.exit(bool(bad))
