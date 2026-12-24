"""A toy of the hardened pooled pick: signers that take messages, copies, old bytes and falls.

Run: python3 pick_hard_toy.py   (about nine minutes on two cores)

Shares, MACs, forms, covers, pads, gates and hashes are real, at the prime of 72 bits. The engine and the batch proof are ideal parts behind a cut session. N = T but for a second set among five parties, K = 4, and draws are in
floating point. Part 1 signs for a stock ML-DSA-65 verifier. The other parts run a ring of eight coefficients, where a judge reads by linear algebra what the messages and the held stores show."""
import collections
import sys
from multiprocessing import get_context

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _inputs_kit import Net, controls
from _pick_hard_schedules import *

ok = []
CONTROLS = ("gates", "pool coins", "content in pad", "view in pads", "veils name pool", "one request", "marks", "own commitment", "answer coins")
MISSED = ("parent in node", "own nonce")      # rules with a play in part 2 that the schedules need not find


def check(name, holds):
    ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)


def job(x): return schedule(Net(1000 + x[0], x[3]), *x[:3])


def verify(pk, msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except InvalidSignature:
        return False


print("1. Honest runs on ML-DSA-65: signers, form | nonces, answers, signatures that the stock verifier accepts; on another message")
nonces = passes = 0
for seed, (T, form, lever, wide) in enumerate(((3, "bound", 0, 0), (3, "late", 0, 0), (3, "bound", 1, 0), (3, "late", 1, 1), (5, "late", 1, 1))):
    w = World(Net(seed), T, (), form, bool(lever), bool(wide), full=True, counts=(24, 24, 10)); br, r = w.pool(); out = []
    for n in range(24):
        msg = b"m %d" % n; w.approve(msg); out.append((msg, w.sign(br, n, msg, *nums(w, br))))
    sigs = [(m, s) for m, s in out if s]; good, bad = sum(verify(w.core.pk, m, s) for m, s in sigs), sum(verify(w.core.pk, m + b"x", s) for m, s in sigs)
    nonces, passes = nonces + 24 * (not lever), passes + (not lever) * sum(s is not None for _, s in out)
    check("%d, %s%s%s | 24, %d, %d; %d" % (T, form, ", no round for the verdict" * lever, ", wide" * wide, sum(s is not None for _, s in out), good, bad), len(r) == T and good == len(sigs) >= 8 and bad == 0)
check("%d passes in %d nonces lie within three standard errors of K/R = 4/7" % (passes, nonces), abs(passes / nonces - 4 / 7) < 3 * (12 / 49 / nonces) ** 0.5)

print("2. Plays, by rule rows: how many work with the rule dropped, and under all rules")


def run(seed, **k):
    def play(net):
        for _ in range(12):      # until a schedule has two ready pools and a release
            out, n = schedule(net, seed, **k)
            if out or n["ready pools"] == 2 and n["releases"]:
                break
        return bool(out)
    return play


NONCE = [("commit coins, own commitment", "86, 88: two seeds under one pad", [two_commits(True)]),
         ("commit coins, padded seeds", "86, 89: two states on one latent show", [two_commits(False)]),
         ("veils", "87: the cells of the image of a standing signer show", [cells_show("own")]),
         ("veils before cut", "87: veils after the cut leave the sum of the bare cells", [cells_show("sum")]),
         ("veils name nonce", "87: one veil for two nonces shows the difference of two images", [cells_show("difference")]),
         ("veils name pool", "87: one veil for two pools shows the same", [two_veils(False)]),
         ("own nonce", "19: a second pool takes the identifier of the first, and veils repeat", [two_veils(True)]),
         ("nonce in coins, names in commit", "86 and the names in the hash of Commit: one seed serves two nonces", [same_seed]),
         ("list in content", "88: seeds open on two lists, with other challenges", [two_lists]),
         ("withdrawal", "65: an answer after the caller has withdrawn", [withdrawn("steady")]),
         ("own commitment", "88: a content closes on a foreign commitment", [foreign_commitment]),
         ("sum in content", "88: a copy binds another sum, and two replies give its share", [same_view("sum")] * 2),
         ("message in content", "53: the same with another message", [same_view("message")] * 2),
         ("content in pad", "89: seeds open on two contents", [two_contents]), ("padded seeds", "89: the same, with seeds in the clear", [two_contents]),
         ("padded seeds", "89: with seeds in the clear and no fall, a later start on old bytes picks the message", [replay_picks] * 2),
         ("own seed, own commitment", "88, 90: step 8 runs before a content has closed", [early_rule(True)]),
         ("own seed, seeds open", "54, 90: the same, on any seeds", [early_rule(False)]),
         ("sum from content", "91: a sum named after the seeds picks the challenge", [late_choice("sum")]),
         ("answer coins", "92: two copies show a difference of seeds", [two_answers(True)]),
         ("bit in last check", "60, 93: a refused response opens", [refused(True, False), refused(True, False), refused(False, True)]),
         ("last bit", "93: the last test shows the bit before the answer", [early_bit]),
         ("long seeds", "94: a search over seeds of 12 bits opens a refused response", [short_seeds]),
         ("view in pads", "45: a copy on another report shows a difference of seeds", [two_answers(False)]),
         ("view in masks", "63: one mask serves two nonces, and the difference of two responses of the good signer is computed", [one_mask] * 2),
         ("view in pads, view in masks", "45, 63: a copy answers a second challenge, and its share is computed", [second_answer] * 3),
         ("view in masks, view in coins", "63, 92: the same, on one seed and lock", [second_answer] * 3),
         ("marks", "52, 56: two checks under one phi give the key of the MACs, and a verdict opens on a false nonce", [one_phi("search")] * 2),
         ("numbers in content", "53: two values under one pad", [other_numbers]),
         ("fresh nonce", "47: a second Commit on a live nonce shows sums on hidden values", [again_live] * 2),
         ("fresh nonce, front wiped", "47 and the wipe at the end of a nonce: two signatures on one nonce give the key", [again] * 2),
         ("nonce in content, names in reveal pad", "53, 89: seeds of two nonces open on one list, before either nonce is bound at both standing signers", [two_nonces] * 2),
         ("approval", "48: an answer with no approval", [no_approval]),
         ("seeds open", "54: a seed named late picks the challenge", [late_choice("seed")])]
IDLE = [("commit coins", "86 alone", [two_commits(True), two_commits(False)]), ("nonce in coins", "86, the nonce", [same_seed]), ("names in commit", "the names in the hash of Commit", [two_pools, same_seed]),
        ("trunk in content, pool in content", "53 and 88, trunk, identifier and last view", [run(1), run(2)]), ("nonce in content", "53, the nonce", [two_nonces, run(3)]),
        ("names in reveal pad", "89, identifier and nonce", [two_nonces, run(4)]), ("front wiped", "the wipe of the front", [again] * 2),
        ("g in link, g in string, task in string, task in node", "77, 78 and 82, group and task", [run(5), run(6), run(7, sets=True)]),
        ("own seed", "90 alone, which rows 54 and 88 imply", [early_rule(True), early_rule(False)]), ("view in coins", "92, the view", [two_answers(False), run(8)]),
        ("names in answer coins", "92, trunk and nonce", [run(9), run(10)]),
        ("vectors", "95", [false_vector]), ("pads name nonce, pads name pool, pads name round", "45, identifier, nonce and round, which the view holds", [run(11), run(12)]),
        ("not last", "58, a report of P - 1", [odd_report("first", P - 1)]), ("not zero", "58, a report of zero", [odd_report("check", 0)]),
        ("verdict", "62, as the lever says", [refused(False, False), refused(False, True)])]
controls(check, POOL + NONCE, POOL_IDLE + IDLE, [closed_by_fall(x) for x in ("answer", "bit", "exact", "digit", "second")] + [pledge_of_another] * 3)
check("the play on the share gives none with the view out of 45, 63 or 92 alone", not any(second_answer(Net(s, (r,))) for r in ("view in pads", "view in masks", "view in coins") for s in range(3)))
check("the play on the key gives none with row 47 alone dropped", not any(again(Net(s, ("fresh nonce",))) for s in range(2)))
check("the idle play on one list works once 19 and the parent in 82 are dropped too, and not without it", [old_strings("two")(Net(0, d + ("parent in node", "own nonce"))) for d in (("one list",), ())] == [True, False])
check("the idle play on 30 works once the zero sums of 39 are dropped too, and not without it", [false_input("digest")(Net(0, d + ("zero",))) for d in (("own digest",), ())] == [True, False])
check("without 30 a pool gets ready on a foreign digest and true latents, and nothing shows", [foreign_digest(Net(0, d)) for d in (("own digest",), ())] == [(True, {}), (False, {})])

print("3. Outside the claim, under all rules")
check("the one standing signer is copied, and a repeated round gives the key of the MACs", all(one_phi("alone")(Net(s)) for s in range(3)))
check("a copy repeats a round, nothing shows, and it shows once the good signer falls", all(one_phi("later")(Net(s)) for s in range(3)))
check("a copy keeps an approval that the caller withdraws at the original, and the message is signed", all(withdrawn("copy")(Net(s)) for s in range(3)))

print("4. Random schedules over two pools of four signers | count; with something that shows: all, values or the key of the MACs, seeds, order alone")
with get_context("fork").Pool(2) as workers:
    for text, count, steady, sets, drop in [("all rules, a steady signer", 120, True, False, ()), ("all rules, two sets among five parties", 30, True, True, ()), ("all rules, no steady signer", 12, False, False, ())] + [
            ("a steady signer, no rule '%s'" % r, 24 if r in CONTROLS[5:] else 12, True, False, (r,)) for r in CONTROLS + MISSED]:
        c, n = collections.Counter(), collections.Counter()
        for out, got in workers.map(job, [(s, steady, sets, drop) for s in range(count)], 1):
            n.update(got); c.update(all=bool(out), values=bool(set(out) - ORDER - SEEDS), seeds=bool(set(out) & SEEDS), order=bool(out) and set(out) <= ORDER)
        line = "%s | %d; %d, %d, %d, %d" % (text, count, c["all"], c["values"], c["seeds"], c["order"])
        if drop and drop[0] in MISSED:
            print("     " + line)
        else:
            check(line, (c["all"] == 0 and n["releases"] > count / 5) if steady and not drop else c["all"] > 0)
        if steady and not drop:
            print("     " + ", ".join("%s %d" % x for x in sorted(n.items())))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
