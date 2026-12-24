"""Serac's variants on seeds: a false D that is fitted to a right guess, played up to the lock (items 2 and 9 in section 5 of proofs/serac-variants.md, rows B17, B18, C9 and C13 of proofs/serac-variants-joined.md).

Run:  python3 serac_variants_lock.py   (about a minute)

Parties and moves are those of serac_variants_inputs.py. Deposits, tags, Open, Answer, wraps, locks and responses are real, with four residues modulo P in place of six.
Batches and key generation are one ideal part, which also gives the cheaters their points. Plays wait for a low part in the window on true values.
The right guess is read from the true values modulo P, with the rounding of the hidden piece.
moulin_variants_toy.py guesses only the small integer <c, u>, or its difference on two nonces, and gives the chance of this guess and the share of runs that the rounding spoils.
Row B18 takes the weights of a deposit from the record of the pool. It is dropped in two ways: the helper weighs over the panel of the batch, from its own record, or over a panel that the request names.
For each move the script counts the runs in which the wraps open on a false D, those in which the verdict on this D is 1, and those in which the response shows.
"""
import sys

import _serac_seeds_plays_b as on_batches
import _serac_seeds_plays_c as on_messages
from _serac_seeds_plays_c import *

RUNS, bad, deposits = 60, [], Batches.deposits


def by_batch(s, p, pool, batch, panel):
    return deposits(s, p, pool, batch, p.panel(batch["S"], batch["prep"]) if batch and "weights of the pool" in s.net.drop and not s.corrupt else panel)


def to_the_lock(w, al, used, **ask):
    got, answered = [], w.answered
    w.answered = lambda *a, **k: got.append(answered(*a, **k))
    wraps = fitted(w, al, used, **ask)
    B = w.att[al]
    return wraps, passes(w, al, B["kit"], B["told"] - B["D"]), w.response(al, got[0]) is not None


def one_panel(net):
    """Pool, nonce and attempt have the same preparers, and the request for a deposit names another panel."""
    w = World(net, S=(1, 2, 3), **(TWO | MAIN | dict(V="3", bad=(2, 5))))
    other, kit, n = (1, 2, 3, 4, 6), w.get("kit"), w.batch("non", 1)[0]
    rows = {4: must(w.J[4].deposit(pool=kit[0], batch=n[0], panel=other)), 5: must(w.J[5].deposit(pool=kit[0], batch=n[0]))}
    w.dep.pop((kit[0], n[0], "non", 1), 0)
    w.add(kit[0], n[0], rows)
    al, = first(w, nonce=n)
    upto_mask(w, al, kit)
    return to_the_lock(w, al, {4: (other, n)})


Batches.deposits, on_batches.fitted, on_messages.fitted = by_batch, to_the_lock, to_the_lock


def count(move, drop):
    runs = [move(Net(seed, drop)) or (False, False, False) for seed in range(RUNS)]
    return sum(x[0] for x in runs), sum(x[0] and x[1] for x in runs), sum(x[2] for x in runs), all(x[2] == (x[0] and x[1]) for x in runs)


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text, flush=True)
    bad.extend([] if holds else [text])


PANELS = {"pair preparers": "the test of the helper (B17)", "kit preparers": "the test of the signer (C9)", "weights of the pool": "the weights from the record of the pool (B18)"}
for text, move, drop in (("two panels, with B17 and C9 dropped and weights over the panel of the batch", play(two_panels, 1), PANELS), ("Open with the batch from the request, with C13 dropped", play(other_batch), ["batch from the record"]),
                         ("one set of preparers, with weights over a panel from the request", play(one_panel), ["panel from the record"])):
    (wraps, ones, shown, exact), kept = count(move, drop), count(move, ())
    check("%s: of %d runs the wraps open in %d, the verdict on the false D is 1 in %d of these, and the response shows in %d; under all rules %d, %d and %d" % (text, RUNS, wraps, ones, shown, *kept[:3]),
          exact and wraps > RUNS / 2 and 0 < shown < wraps and not any(kept[:3]))
for rule, text in PANELS.items():
    got = count(play(two_panels, 1), set(PANELS) - {rule})
    check("two panels as in the first line, with one of its three rules kept, %s: the wraps open in %d of %d runs, and the response shows in %d" % (text, got[0], RUNS, got[2]), got[0] == got[2] == 0)
sys.exit(1 if bad else 0)
