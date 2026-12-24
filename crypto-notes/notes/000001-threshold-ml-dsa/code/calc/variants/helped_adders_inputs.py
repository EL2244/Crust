"""Helped Gyre on binary adders: parties take messages and make their tests. Table 2 of proofs/gyre-helped-adders.md reads the plays on the tools and the second key.

Run: python3 helped_adders_inputs.py   (about five minutes)
Real: both lock keys (the first in one form) and their test of form, dealings, extraction, pads, adders on wires over GF(32), Sums, tags, echoes, coins, check (a), the claim on the image, the rows of the link,
naming, take, three rounds, both locks, reuse and restarts. Ideal: links, the key and its products, the joint parts of the masks with check (c), the folds of check (b) up to their last list, and the tree,
which tests the equation in the exponent on the bits that the honest points hold. Locks have 23 and 20 bits, the link has two rows, and the cap on attempts is six.
Honest runs at full size sign for OpenSSL's verifier. Plays run in a ring of degree 8 with the same modulus and rounding, among five to seven helpers, on matrices that only the toy admits.
"""
import sys
from functools import partial as P
from math import exp, lgamma, log, log2

from _adders_signing import *

bad, count = [], dict(signed=0, released=0, attempts=0)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(net, M, h, form, ring=SMALL, batches=2, corrupt=(), period=1024):
    """Batches for two sets, a restart between them, and with reuse a chain of entries. Each release must verify."""
    net.ring, net.period, free = ring, period, []
    ok = Keygen(net, M, h, form, bad=corrupt).ok
    ok &= User(net, net.com).accept(reports={j: {y: net.nodes[j].rec[y] for y in net.com} for j in range(h + 1)}) is not None
    for i in range(batches):
        b = Batch(net, CAP if ring is FULL else 3, donors=dict(enumerate(free)))
        free, half = [], b.task["n"] // 2
        for a in b.hand(range(h + 1), range(half)) + b.hand(range(M - h - 1, M), range(half, b.task["n"])):
            out = None if form == "reuse" and ring is SMALL and a.name["group"] == 0 and a.ask("close") else a.sign(b"message %d" % i)
            ok &= out is not False
            if form == "reuse" and out is None and all(x and "vouch" in x for x in a.last.values()) and a.frees():
                free.append((b.rid, a.name["group"]))
            if ring is FULL:
                count.update(signed=count["signed"] + bool(out), released=count["released"] + (out is not None), attempts=count["attempts"] + 1)
        count["entered"] = count.get("entered", 0) + len(b.task["donors"])
        if form == "plain":
            [net.restart(j) for j in range(M)]
    return ok and {r for _, _, r in net.refused} <= {"test"}


KEY, FALSE, FORGE, OPEN, LOCK = "the key", "a false value passes", "a forgery", "the masks open on a false view", "the first lock key of an honest holder"
TABLE = [(r, r + ": " + t, [p]) for r, t, p in (
    ("threshold", "a committee with T = h is taken", P(committee, how="T")), ("has row", "a committee with no column is taken", P(committee, how="row")), ("design", "a committee of the base is taken", P(committee, how="design")),
    ("key stream use", "a part of both lock keys", same_bytes), ("key told pad", "a second key", key_clear), ("key blinds", "a sum on the second keys", P(form_test, how="blind")),
    ("echo form", "three helpers open under three coins", split_form), ("form of K", KEY, misfit_key), ("form coin own", "points that do not fit are stored", P(form_test, how="coin")), ("form coin fit", "the same, after a search on the coin", picked_form_coin),
    ("form lists enter", "the same", P(form_test, how="each")), ("form own", "the same", P(form_test, how="zeros")), ("form fit", "the same", P(form_test, how="plain")),
    ("one key", LOCK + ", after a slip of the host", crossed), ("report form", "a user takes a key of the other form", P(committee, how="user")),
    ("row formed", "a sum on c s1", P(named, how="row")), ("columns formed", KEY, P(named, how="columns")), ("dithers formed", "all masks and dithers", P(named, how="dithers")),
    ("new task, own nonce", KEY, replay), ("list in rid", KEY, P(unlike, how="list")), ("donors distinct", KEY, P(reuse, how="distinct")), ("donor free", KEY, P(reuse, how="unfree")), ("donor moves", KEY, P(reuse, how="moves")),
    ("told pad", KEY, told_clear), ("stream name", KEY, P(second_batch, how="stream")), ("stream use", "bits of mask pieces", same_stream), ("draw name", "the masks of a later attempt", P(second_batch, how="draw")),
    ("fresh mask", "bits of new pieces", P(new_pieces, how="old")), ("spare once", "sums of new pieces", P(new_pieces, how="same")), ("spare dither", "the top places of spare outputs", spare),
    ("own inputs", "a pass shows a bit of a mask piece", P(probe, how="list")), ("lists enter", "the same", P(probe, how="one")), ("told mac", "the same", P(probe, how="told")), ("echo first", "the same", P(probe, how="told")),
    ("sum pad", KEY, no_pad), ("pad name", KEY, P(second_batch, how="pad")), ("pad place", "differences in the nonce", one_pad), ("sum mask", KEY, one_mask), ("and pad", "the factors of each AND", bare_ands), ("whole mask", FORGE, traces),
    ("tag pad", KEY, P(tag_sums, how="bare")), ("tag mask", KEY, P(tag_sums, how="mask")), ("binary tag pad", "sums on a second key", bare_second), ("D pad", "all pieces 8 m + u", bare_D),
    ("echo second", FALSE, late_blind), ("coin own", FALSE, known_coin), ("coin fit", FALSE + ", after a search on the coin", picked_coin), ("replies enter", FALSE, split_and), ("check a", "points that do not fit pass", P(false, how="misfit")), ("echo third", "three helpers open under three coins", split_coin), ("blinds", "a sum on dealt values", no_blind),
    *[(r, FALSE, P(false, how=x)) for r, x in (("link xi", "xi"), ("link xi2", "xi2"), ("link D", "D"), ("equations for a", "a"), ("weight label", "both"), ("exponent", "fitted"), ("e range", "long"), ("rows zero", "xi"),
                                                ("open own", "zeros"), ("open fit", "mended"), ("and claims", "and"), ("g claim", "g"), ("image", "image"), ("image of masks", "a0"), ("image of masks", "u0"), ("list bits", "whole"), ("echo fourth, folds, echo last", "each"))],
    *[(r, FALSE, P(false, how=x, at="last")) for r, x in (("last own", "zeros"), ("last fit", "mended"), ("echo last", "each"))],
    ("passed", "the masks of an unchecked batch open", unchecked), ("unspent", KEY, P(twice, how="spent")), ("size of S", "all masks and dithers", P(small_set, S=(0, 1))), ("distinct S", "the same", P(small_set, S=(0, 1, 1))),
    ("S in label", LOCK, renamed), ("nonces in label", "a signer takes on MACs that do not cover its nonce", split_nonce), ("label in stream", "differences of pieces", P(rows_alike, how="label")), ("group in stream", "the same", P(rows_alike, how="group")), ("own stream", "the pieces of an honest signer", own_row), ("all macs", KEY, P(twice, how="macs")), ("live, points move", KEY, P(twice, how="again")),
    ("strike first", "a second try at the MACs counts", tries), ("own mark", "a label that it has not marked is taken", foreign), ("void", "an attempt with a known joint mask serves", void),
    ("approval", FORGE, unasked), ("once", KEY, P(twice, how="round")), ("sign pads", KEY, P(two_honest, how="bare")), ("places in pads", "a bare difference of points", one_place),
    ("chain message", "w1 opens on unlike messages", P(two_honest, how="message")), ("chain reply", "psi opens on unlike replies", P(two_honest, how="reply")), ("c formed", FORGE, P(steered, how="told")),
    ("test", "the masks of a refused attempt open", P(lied, how="edge")), ("first lock", OPEN, P(lied, how="psi")), ("second lock", FORGE, P(steered, how="")), ("seed labels", FORGE, P(steered, how="labels")),
    ("places in G", "U modulo 8 on a false view", P(lied, how="U")), ("one lock each", LOCK, doubled), ("order of locks", LOCK, P(doubled, how="order")), ("tags of S, no lock outside S", OPEN, outside), ("refusal ends, after psi", KEY, skipped),
    *[(r, KEY, P(reuse, how=x)) for r, x in (("unsent", "sent"), ("all vouches", "few"), ("group in vouch", "group"), ("vouch label", "label"), ("new mark", "stays"))])]
IDLE = [(r, r, list(p)) for r, *p in (
    ("form in name", P(committee, how="split")), ("new task", replay, P(replay, nonces=False)), ("own nonce", replay, P(replay, task=False)), ("refusal ends", skipped), ("after psi", skipped), ("cap", over_cap), ("signer list", odd_list), ("no donors", P(reuse, how="plain")), ("count in rid", P(unlike, how="count")),
    ("donors in rid", P(unlike, how="donors")), ("places rise", P(altered, how="places")), ("own e", P(altered, how="e")), ("echo fourth", P(false, how="each")), ("folds", P(false, how="each")),
    ("S listed", unlisted), ("live", P(twice, how="again")), *[(r, outside, doubled, P(doubled, how="order")) for r in ("tags of S", "no lock outside S")],
    ("points move", P(twice, how="again"), P(twice, how="spent")), ("low part first", P(reuse, how="whole")), ("low test", P(reuse, how="refused")), ("same low", P(lied, how="low")))]
HONEST = [P(honest, M=M, h=h, form=f, **k) for M, h, f, k in ((3, 1, "plain", {}), (5, 2, "plain", dict(period=32)), (5, 2, "reuse", dict(batches=3, corrupt=(0, 1))), (7, 2, "reuse", {}), (7, 3, "plain", dict(corrupt=(1, 3, 5))),
                                                              (13, 4, "plain", dict(ring=FULL, batches=3)), (13, 4, "reuse", dict(ring=FULL, batches=3, corrupt=(0, 1, 2, 3))), (13, 6, "plain", dict(ring=FULL, batches=2)))]

tail = lambda n, k: log2(sum(exp(lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1) + j * log(8191 / 2 ** 23) + (n - j) * log(1 - 8191 / 2 ** 23)) for j in range(k + 1, min(n, k + 400) + 1)))
check("a dealer runs out of spare masks with chance at most 2^%.1f" % (worst := max(tail(n, -(-n // 512) + 40) for n in range(512, 1 << 17, 512))), worst < -78)
controls(check, TABLE, IDLE, HONEST, World)
check("at full size: %(attempts)d attempts, %(released)d released, %(signed)d accepted by OpenSSL; nonces entered again in all runs: %(entered)d" % count, count["signed"] == count["released"] > 0)
print("rows with a play: %d; idle rows: %d" % (len(TABLE), len(IDLE)))
sys.exit(bool(bad))
